import Statutes.Source

/-! # Legacy civil, insolvency, co-operative, rent, agricultural-market, defence-works and war-insurance statutes

Formalization of exact statutory appeal competency gates, procedural clocks, insolvency
floors and priority ceilings, co-operative shareholding/reserve/dividend rules, rent-control
fair-rent formulas and eviction bars, agricultural market committee compositions and fees,
co-operative farming acreage/retention/distribution quotas, works-of-defence concentric
restriction zones and compensation bounds, nationalised life-insurance surplus and
compensation formulas, and wartime insurance/compensation statutes across ten federal
statutes, every rule verified directly against the official primary-source PDF in
`src-data/pdfs/`:

1. **Law Reforms Ordinance, 1972 (XII of 1972)** — s. 3(1)–(3) Intra-Court Appeal competency
   gates (`≥ 2` Judges bench; original civil decrees/final orders; Article 199(1) orders
   excluding Art. 199(1)(b)(i) detention orders and excluding cases where the applicable law
   provided at least one appeal, revision, or review against the original order; absolute bar
   on interlocutory or non-disposing orders), s. 3(4) pending-appeal savings, s. 4 transitional
   limitation exclusion from `max(14 Apr 1972, orderDate)` to commencement of Act VIII of 1972,
   s. 5 transitional criminal-procedure saving around 21 Dec 1975, and Schedule CrPC
   amendments (item 144 / s. 417(3)–(4) 60-day special-leave bar; item 179 / s. 544A
   compensation ceiling and default imprisonment caps of 6 months / 30 days).
   *Primary-source finding:* s. 3 of the Ordinance does **not** state the 20-day Intra-Court
   Appeal limitation period (which arises externally under Article 151 of the First Schedule to
   the Limitation Act, 1908); s. 4 expressly presupposes an external limitation period. All
   non-CrPC Schedule entries were omitted by Ord. XXVII of 1981.
2. **Insolvency (Karachi Division) Act, 1909 (III of 1909)** — s. 12(1)–(2) creditor petition
   (Rs. 500 liquidated debt floor after deducting estimated security value; 3-month
   act-of-insolvency window), s. 14(1)–(2) debtor petition (Rs. 500 / arrest / attachment +
   prior-annulment leave gate), s. 24(2) 30-day schedule clock, ss. 28(2)/29(5)/39 composition
   dual majority (majority in number AND 3/4 in value) and 4-annas-in-the-rupee (1/4) floor,
   s. 49(1)(b)–(c)/(6) debt priorities (4 months' wages capped at Rs. 300/clerk and
   Rs. 100/servant-or-labourer; 1 month's rent; 6% surplus interest), ss. 55–56 avoidance
   windows (2-year voluntary transfers; 3-month fraudulent preferences), ss. 62(1)/64 disclaimer
   clocks (12 months / 1 month / 28 days), ss. 69(2)–(3)/122 dividend clocks (1 year, 6 months,
   15-year lapse), s. 101 20-day appeal clock (official assignee / s. 6 officer), ss. 102–103
   penalties (Rs. 50 credit threshold, 6 months or fine or both; 2 years imprisonment only),
   and s. 106(1) Rs. 3,000 summary-administration ceiling.
3. **Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)** — s. 6 shareholding caps
   (`≤ 1/5` capital AND `≤ Rs. 3,000`, or `≤ Rs. 10,000` for housing societies), s. 7(1)–(2)
   vs. s. 48 anomaly (registration raised to 30 persons > 18 years by Sind Act VI of 1977;
   post-1943 banking societies ≥ Rs. 20,000 paid-up capital; s. 48 winding-up floor, where
   minimum 10 major members is a registration condition, remains `< 10` major members!), ss. 12/13/15 meeting & amalgamation clocks (3 months AGM; 1 month SGM on 1/5
   requisition; 3/4 majority, 15 clear days' notice, 3 months' creditor notice, 1-month
   objection bar), ss. 18/18A/19(2) single vote, 6-month / 3-instalment loan-default
   disqualification, and 1-year share-holding floor, ss. 28–29 past/deceased liability
   (2 years / 1 year), ss. 38/39(2)/40(b)/42 dividend cap (`≤ 10%`), tiered reserve floor
   (`≥ 1/4` Resource/Producers' vs. `≥ 1/10` other), 10-year moratorium for unlimited Resource
   societies with shares, and `≤ 20%` charity cap, ss. 54/56/64/70 arbitration/appeal/notice
   clocks (6 months, 1 month, 2 months, 2 months), and ss. 60(a)/61/61A/62(2) offences
   (explicitly noting ICT-only Act XXVIII of 2020 penalties and s. 49A 5-year record retention).
4. **Karachi Rent Restriction Act, 1953 (VIII of 1953)** — s. 2(2)(c) & s. 2(4) fair-rent and
   permitted-increase ceilings (25% residential, 10%/50% non-residential at Rs. 50 floor,
   7.5%/8% improvement caps, post-1947 6%/8% net return + 1.5% repairs), s. 4 4-month
   fair-rent bar, s. 6 1.5% tenant repair cap, s. 8 4-clear-weeks tax pass-through notice,
   ss. 9(4)/13/23 Pagri/easement 6-month penalties and Controller sanction, s. 10(2)/(3)/(6)
   default grace periods (15/30 days), 4-month non-occupancy and vacate cap, 15-day occupation /
   2-month re-letting / 3-month restoration clocks, and before-5th-day monthly deposit, and
   s. 15(1) 30-day appeal to District Judge. (Repealed outside Cantonment areas by W.P. Ord.
   38 of 1962 w.e.f. 1 July 1963 per p. 3 fn. 1.)
5. **Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)**
   — s. 3 30-day objection floor, s. 6 Rs. 1,000 licence fee cap (co-ops exempt), 3-year
   moral-turpitude rehabilitation, 30-day grace + tiered late fees (Rs. 1,000 / 2,000 / 3,000),
   15-day show cause, 4/9-month breach caps, 1-month appeal, ss. 8/11/13/14/16/20 exact 10- and
   17-member Market Committee compositions, 2-year tenure, 2-consecutive-term cap + 2-term
   cooling-off, grower Chair/Vice-Chair gates, 2/3 no-confidence with 6-month cooling-off &
   30-day competency window, 3/4 immovable-property resolution, 3-signatory contracts, s. 21
   market-fee exemptions (rate ceilings delegated to rules), ss. 24/27/30/33 clocks (1 month,
   2-month notice / 6-month suit bar, 90-day interim authority, 7-day encroachment removal),
   and ss. 37/39(1)(f) fine ceilings (flagging the Ordinance's drafting typos in s. 6(4),
   s. 37(2) `"section 19(3)"`, and s. 40(1) `"not inferior"`).
6. **Co-operative Farming Act, 1976 (LII of 1976)** — ss. 4(1)/5/28(1) registration floors
   (≥ 20 members; ≥ 500 acres Baluchistan/Punjab/Sind vs. ≥ 300 acres NWFP; contiguous farm;
   15-day registration; 60-day winding-up cure), ss. 8–10 meetings & 7–11 member Managing
   Committee (2-year term, max 2 consecutive terms, 1/5 SGM / 1/3 removal requisition; quorum
   not fixed in Act), s. 11(1) personal-use land retention caps (0/2/4 acres Baluchistan vs.
   0/1/2 acres other Provinces), s. 14 3-year withdrawal lock-in, ss. 24–25 exact farm produce
   income (`≥ 5%` Reserve + `≥ 5%` Development, balance `40%` members / `60%` workers) and
   non-farm profit (`1/3` Dev/loans, `2/3` members) distributions, ss. 27/32/35/37/50/53
   federation counts, 1–3 arbitrators, 1-month appeal, amalgamation clocks, and 3-month suit
   notice.
7. **Works of Defence Act, 1903 (VII of 1903)** — s. 7(a)–(c) & s. 39(4) concentric 2,000 /
   1,000 / 500-yard restriction zones (plus s. 39(4) outer expansion), ss. 4/6 entry notice
   (7 days) and 6-month ordinary/emergency demolition clocks, ss. 9–10 notice clocks (18 months
   / 3-year extension; 15-day appearance floor; 3-year rents statement), ss. 18(1)/31(2) Court
   reference clocks (6 weeks if present; min of 6 weeks from notice and 6 months from award if
   absent; protest gate), s. 25 compensation bounds, ss. 28/34 6% p.a. interest (mandatory
   after 15-day non-payment), s. 36 1-month / Rs. 50 + Rs. 5/day penalty, and s. 41 1-month
   suit notice.
8. **Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)** — *Primary-source
   findings:* Art. 12(1) fixes no numeric Director count or tenure (rules under Art. 48(2)(h));
   Art. 39(3) delegates Tribunal reference limitation to rules; Art. 44 names Magistrate First
   Class forum only and the Order contains no numeric offence ceilings. Formalizes Arts. 10/19(2)
   employee clocks (10-day opt-out; 3 months' severance), Arts. 18(3)/22(1)/34(1)/50 clocks
   (6 months composite/repatriation, 15-year clawback, 1-year difficulties sunset), Arts. 29/31
   biennial actuarial valuation and flagship 97.5% / 2.5% surplus split, and Art. 39 + Schedule
   Parts I–III compensation formulas (20× shareholder allocation with 5% deemed floor, 31 Dec
   1970 life-fund deficit reduction, 6-year / 3-year minimum investigation-period floors, 2×
   mutual surplus, and 20× foreign-insurer allocation).
9. **War Risks Insurance Ordinance, 1971 (XXXII of 1971)** — *Primary-source finding:* rupee
   compulsory-insurance thresholds (ss. 8–10) and liability/deductible percentages (s. 4(2)) are
   delegated to Gazette notifications / Schemes. Formalizes s. 2(c)–(d) factory (≥ 20 workers
   over 12 months, 2-mile radius), ss. 4(2)(b)/5(b)(ii) `max` deductible and `min` valuation
   caps, ss. 8–10 compulsory-insurance gates (goods in transit vs. thresholded goods, factories,
   company buildings), s. 13 20% surcharge + `(bankRate + 1)%` interest, and ss. 18(2)/18(3)/
   19(2)/21 penalties (noting s. 18(3) is strictly disjunctive: ≤ 2 years OR ≤ Rs. 1,000,
   without "or with both"!).
10. **War Injuries (Compensation Insurance) Act, 1943 (XXIII of 1943)** — s. 2(e)/(g) & First
    Schedule 9-tier disability percentage table (`100` down to `10`) and deemed permanent total
    disablement at 100%, ss. 4(1)/5(1)–(2) anti-double-recovery and compensation formulas
    (Rs. 720 adult death / Rs. 200 minor death / Rs. 1,008 adult PTD / Rs. 7 half-monthly
    deductions; 100% multiple-injury cap; Rs. 300 → Rs. 200 wage cap), ss. 6(e)/9(1)/12(2)
    coverage and exemptions (25-workman plantation; Rs. 1,500 quarterly wages exemption; < 1
    month contractor exemption), ss. 7(5)(f)–(g)/11(4) final assessment bases (advance-payment
    equivalents/periods or 12–15 month pre-termination window), Rs. 8 minimum periodic payment,
    4 annas / Rs. 100 (`1/400`) first-payment ceiling (crossover at Rs. 3,200), quarterly
    frequency cap, Rs. 15 lakh Fund target capping later periodic payment rates, 6-month account
    publication, and ss. 7(5)(a)/9(2)/10(3)/12(3)/13/15 fine ceilings and `≤ 2×` uninsured
    recovery cap.

Conventions. Every timeliness predicate enforces chronological order (`trigger ≤ action`) and
is inclusive of its last unit; clocks stay in the statute's own unit without calendar
conversion. Statutory appeal clocks model the base period stated in the statute; Limitation Act,
1908 overlays (ss. 4, 5, 12, 29(2)) are external unless expressly quoted. Fractional thresholds
require a positive denominator (`0 < total`) and exact integer cross-multiplication. Every
formalized rule sits immediately below its verbatim `StatutoryText`. Every public theorem is
kernel-checked with zero axioms. -/

namespace Statutes.LegacyCivilAndAgri

private def lroPdf : String :=
  "pdfs/administrator2f014178e3b389ac0e5fb767f5bd3102-7a37ee75fa03.pdf"

private def ikPdf : String :=
  "pdfs/administrator5533a440e4ce6839220c9d1092c1349e-0f7340fcb0d2.pdf"

private def sindCoopPdf : String :=
  "pdfs/administrator1b4c53dfc0bf429279a3024f6c8c5f2e-281c377ed191.pdf"

private def krraPdf : String :=
  "pdfs/administrator43948dd87dbd8f689bcb2d1583247464-d30dd5e21eec.pdf"

private def ictAgriPdf : String :=
  "pdfs/administrator9747c97d369ef5dabaeefa0c98fe9ac4-c2ef431f435e.pdf"

private def cfPdf : String :=
  "pdfs/administratorf9c9cd95c3ebe5cc50e7b7f7a0f09a4d-875526e2bd54.pdf"

private def wodaPdf : String :=
  "pdfs/administratorf3245fc19ff721a7c8cc4d1f6624e136-7865c378c8f6.pdf"

private def linPdf : String :=
  "pdfs/administrator9a1f20230591e2e1e66b3bedab928224-ddda8f0eaadd.pdf"

private def wrioPdf : String :=
  "pdfs/administrator8aa88806fdf39d5ad5dc8a53f37df5da-9cdc265a6fbd.pdf"

private def wiciaPdf : String :=
  "pdfs/administrator653b4d4792ce7297b461fd2de3d7de84-6effc096d697.pdf"

/-! ## 0. Shared zero-axiom Boolean, clock, fraction, and sentence-band primitives

Modelling infrastructure only; every statutory rule below is anchored to its own verbatim
`StatutoryText`. -/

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

private theorem z_mul_lt_mul_left {a b k : Nat} (hk : 0 < k) (h : a < b) : k * a < k * b := by
  have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k h
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) h1

private theorem z_le_of_mul_le_mul_left {a b k : Nat} (hk : 0 < k) (h : k * a ≤ k * b) :
    a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exact absurd h (Nat.not_le_of_gt (z_mul_lt_mul_left hk (Nat.lt_of_not_ge hab)))

private theorem z_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a ih =>
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero a)
    | succ b =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h)

/-- An action at `action` after a statutory trigger at `trigger` is timely under an inclusive
clock of `limit` units iff `trigger ≤ action ≤ trigger + limit`. -/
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

/-- **Timeliness monotonicity:** acting earlier (while still on or after `trigger`) preserves
timeliness. -/
theorem withinWindow_earlier {t a₁ a₂ limit : Nat} (ht : t ≤ a₁) (hle : a₁ ≤ a₂)
    (h : withinWindow t a₂ limit = true) : withinWindow t a₁ limit = true :=
  z_and_intro (decide_eq_true ht)
    (decide_eq_true (Nat.le_trans hle (of_decide_eq_true (z_and_right h))))

/-- **Wider-window monotonicity:** a longer limit preserves timeliness. -/
theorem withinWindow_wider {t a lim₁ lim₂ : Nat} (hle : lim₁ ≤ lim₂)
    (h : withinWindow t a lim₁ = true) : withinWindow t a lim₂ = true :=
  z_and_intro (z_and_left h)
    (decide_eq_true (Nat.le_trans (of_decide_eq_true (z_and_right h))
      (Nat.add_le_add_left hle t)))

/-- A mandatory waiting period of `waitUnits` after `notice` has elapsed by `action` iff
`notice + waitUnits ≤ action`. -/
def afterWaitingPeriod (notice action waitUnits : Nat) : Bool :=
  decide (notice + waitUnits ≤ action)

/-- **Waiting-period boundary:** `notice + waitUnits` satisfies the waiting period; one unit
earlier does not (for `waitUnits > 0`). -/
theorem afterWaitingPeriod_boundary (n w : Nat) (hw : 0 < w) :
    afterWaitingPeriod n (n + w) w = true ∧
    afterWaitingPeriod n (n + w - 1) w = false := by
  have h1 : 1 ≤ n + w := Nat.le_trans hw (Nat.le_add_left w n)
  have hlt : n + w - 1 < n + w := by
    have heq : n + w - 1 + 1 = n + w := Statutes.z_sub_add_cancel h1
    rw [← heq]
    exact Nat.lt_succ_self (n + w - 1)
  exact ⟨decide_eq_true (Nat.le_refl (n + w)),
         decide_eq_false (Nat.not_le_of_gt hlt)⟩

/-- Fractional floor `num / den` of `total` met by `present`:
`0 < total ∧ present ≤ total ∧ num * total ≤ den * present`. -/
def fractionMet (num den total present : Nat) : Bool :=
  decide (0 < total) && decide (present ≤ total) && decide (num * total ≤ den * present)

/-- **Zero-total guard:** no fractional floor is met on an empty population. -/
theorem fractionMet_zero_total (num den present : Nat) :
    fractionMet num den 0 present = false := rfl

/-- **Over-count guard:** `present` exceeding `total` is always rejected. -/
theorem fractionMet_exceeds_total {num den total present : Nat} (hgt : total < present) :
    fractionMet num den total present = false := by
  show (decide (0 < total) && decide (present ≤ total) && decide (num * total ≤ den * present)) = false
  rw [decide_eq_false (Nat.not_le_of_gt hgt), z_and_false_right]
  rfl

/-- Fractional ceiling `part / whole ≤ num / den` with positive denominator guard
`0 < whole ∧ part * den ≤ num * whole`. -/
def fractionCapped (num den whole part : Nat) : Bool :=
  decide (0 < whole) && decide (part * den ≤ num * whole)

/-- **Zero-whole guard:** a fractional ceiling is rejected when the base is zero. -/
theorem fractionCapped_zero_whole (num den part : Nat) :
    fractionCapped num den 0 part = false := rfl

/-- Strict majority of `total`: `0 < total ∧ votes ≤ total ∧ total < 2 * votes`. -/
def strictMajority (total votes : Nat) : Bool :=
  decide (0 < total) && decide (votes ≤ total) && decide (total < 2 * votes)

/-- **Zero-total guard:** no strict majority exists in an empty body. -/
theorem strictMajority_zero_total (votes : Nat) : strictMajority 0 votes = false := rfl

/-- How a penal provision combines imprisonment and fine.
* `eitherOrBoth` — `"imprisonment …, or with fine …, or with both"`.
* `eitherNotBoth` — `"imprisonment …, or with fine …"` WITHOUT `"or with both"`.
* `imprisonmentAndFine` — `"imprisonment … and with fine"`.
* `imprisonmentOnly` — imprisonment alone.
* `fineOnly` — fine alone. -/
inductive PenaltyMode where
  | eitherOrBoth
  | eitherNotBoth
  | imprisonmentAndFine
  | imprisonmentOnly
  | fineOnly
  deriving DecidableEq, Repr

/-- Statutory sentence band (imprisonment in whole months, fines in whole rupees).
`maxFineRs = none` means the statute states no fine ceiling. -/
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

/-- Whether `(months, fineRs)` is lawful under `b` (0 denotes an unimposed limb). -/
def sentenceLawful (b : SentenceBand) (months fineRs : Nat) : Bool :=
  match b.mode with
  | .eitherOrBoth =>
      (decide (0 < months) || decide (0 < fineRs)) &&
      (decide (months = 0) || termWithin b months) &&
      (decide (fineRs = 0) || fineWithin b fineRs)
  | .eitherNotBoth =>
      (decide (0 < months) && decide (fineRs = 0) && termWithin b months) ||
      (decide (months = 0) && decide (0 < fineRs) && fineWithin b fineRs)
  | .imprisonmentAndFine =>
      decide (0 < months) && decide (0 < fineRs) && termWithin b months && fineWithin b fineRs
  | .imprisonmentOnly =>
      decide (0 < months) && decide (fineRs = 0) && termWithin b months
  | .fineOnly =>
      decide (months = 0) && decide (0 < fineRs) && fineWithin b fineRs

/-- **`(0, 0)` is never a lawful sentence** under any penalty mode. -/
theorem sentenceLawful_zero_rejected (b : SentenceBand) :
    sentenceLawful b 0 0 = false := by
  cases b with
  | mk minM maxM minF maxF mode => cases mode <;> rfl

/-- **Universal imprisonment ceiling:** no lawful sentence exceeds `b.maxMonths`. -/
theorem sentenceLawful_months_le_max {b : SentenceBand} {m f : Nat}
    (h : sentenceLawful b m f = true) : m ≤ b.maxMonths := by
  cases b with
  | mk minM maxM minF maxF mode =>
    cases mode with
    | eitherOrBoth =>
      have hterm := z_and_right (z_and_left h)
      cases z_or_elim hterm with
      | inl hm0 =>
        have hm : m = 0 := of_decide_eq_true hm0
        rw [hm]; exact Nat.zero_le maxM
      | inr ht => exact of_decide_eq_true (z_and_right ht)
    | eitherNotBoth =>
      cases z_or_elim h with
      | inl hleft => exact of_decide_eq_true (z_and_right (z_and_right hleft))
      | inr hright =>
        have hm : m = 0 := of_decide_eq_true (z_and_left (z_and_left hright))
        rw [hm]; exact Nat.zero_le maxM
    | imprisonmentAndFine =>
      exact of_decide_eq_true (z_and_right (z_and_right (z_and_left h)))
    | imprisonmentOnly =>
      exact of_decide_eq_true (z_and_right (z_and_right h))
    | fineOnly =>
      have hm : m = 0 := of_decide_eq_true (z_and_left (z_and_left h))
      rw [hm]; exact Nat.zero_le maxM

/-- **Universal fine ceiling:** whenever `b.maxFineRs = some cap`, no lawful sentence exceeds
`cap`. -/
theorem sentenceLawful_fine_le_max {b : SentenceBand} {cap m f : Nat}
    (hcap : b.maxFineRs = some cap) (h : sentenceLawful b m f = true) : f ≤ cap := by
  cases b with
  | mk minM maxM minF maxF mode =>
    dsimp only at hcap
    rw [hcap] at h
    cases mode with
    | eitherOrBoth =>
      have hfine := z_and_right h
      cases z_or_elim hfine with
      | inl hf0 =>
        have hf : f = 0 := of_decide_eq_true hf0
        rw [hf]; exact Nat.zero_le cap
      | inr hfin => exact of_decide_eq_true (z_and_right hfin)
    | eitherNotBoth =>
      cases z_or_elim h with
      | inl hleft =>
        have hf : f = 0 := of_decide_eq_true (z_and_right (z_and_left hleft))
        rw [hf]; exact Nat.zero_le cap
      | inr hright => exact of_decide_eq_true (z_and_right (z_and_right hright))
    | imprisonmentAndFine =>
      exact of_decide_eq_true (z_and_right (z_and_right h))
    | imprisonmentOnly =>
      have hf : f = 0 := of_decide_eq_true (z_and_right (z_and_left h))
      rw [hf]; exact Nat.zero_le cap
    | fineOnly =>
      exact of_decide_eq_true (z_and_right (z_and_right h))

/-- Continuing-offence fine ceiling: base fine `≤ baseMax` plus per-day continuing fine
`≤ perDayMax * continuingDays`, with total fine at most `baseMax + perDayMax * continuingDays`. -/
def continuingFineLawful (baseMax perDayMax baseFine contFine continuingDays : Nat) : Bool :=
  decide (0 < baseFine) && decide (baseFine ≤ baseMax) &&
  decide (contFine ≤ perDayMax * continuingDays)

/-- **Continuing-fine total bound:** base plus continuing fine never exceeds
`baseMax + perDayMax * continuingDays`. -/
theorem continuingFineLawful_total_le {baseMax perDayMax baseFine contFine days : Nat}
    (h : continuingFineLawful baseMax perDayMax baseFine contFine days = true) :
    baseFine + contFine ≤ baseMax + perDayMax * days :=
  Nat.add_le_add
    (of_decide_eq_true (z_and_right (z_and_left h)))
    (of_decide_eq_true (z_and_right h))

/-! ## 1. Law Reforms Ordinance, 1972 (XII of 1972)

*Primary-source finding:* Section 3 of the Law Reforms Ordinance, 1972 establishes the
Intra-Court Appeal to a Bench of two or more Judges of a High Court and states its exact
competency exclusions, but does **not** contain the 20-day limitation period (which comes
externally from Article 151 of the First Schedule to the Limitation Act, 1908). Section 4
expressly presupposes that external period of limitation when computing its transitional
exclusion. All non-CrPC Schedule entries were omitted by the Federal Laws (Revision and
Declaration) Ordinance, 1981 (XXVII of 1981), s. 3 and II Sch. (PDF p. 4 fn. 1). -/

def lro3Text : StatutoryText :=
  { act := "Law Reforms Ordinance, 1972 (XII of 1972)"
    citation := "Section 3(1)–(3)"
    pdfFile := lroPdf
    pdfPage := 3
    verbatim := "3. Appeal to High Court in certain cases. -(1) An appeal shall lie to a Bench of two or more Judges of a High Court from a decree passed or final order made by a single Judge of that Court in the exercise of its original civil jurisdiction. (2) An appeal shall also lie to a Bench of two or more Judges of a High Court from an order made by a single Judge of that Court under clause (1) of Article 199 of the Constitution of the Islamic Republic of Pakistan not being an order made under sub-paragraph (i) of paragraph (b) of that clause: Provided that the appeal referred to in this sub-section shall not be available or competent if the application brought before the High Court under Article 199 arises out of any proceedings in which the law applicable provided for at least one appeal or one revision or one review to any court, tribunal or authority against the original order. (3) No appeal shall lie under sub-section (1) or sub-section (2) from an interlocutory order or an order which does not dispose of the entire case before the Court." }

/-- Classification of the single-Judge High Court decision sought to be appealed under s. 3. -/
inductive LroSingleJudgeOrderKind where
  | originalCivilDecree
  | originalCivilFinalOrder
  | art199OtherOrder
  | art199_1_b_i_DetentionOrder
  | otherJurisdiction
  deriving DecidableEq, Repr

/-- s. 3(1)–(2): minimum Bench size for an Intra-Court Appeal is two Judges. -/
def lroMinBenchJudges : Nat := 2

def lroBenchValid (judges : Nat) : Bool :=
  decide (lroMinBenchJudges ≤ judges)

/-- s. 3(1)–(3): whether an Intra-Court Appeal is competent.
`priorRemedyExists` is `true` when the Article 199 application arises out of proceedings in
which the applicable law provided for at least one appeal, revision, or review against the
original order; per the text of s. 3(2), that proviso qualifies s. 3(2) only and does not
restrict original civil jurisdiction appeals under s. 3(1). -/
def lroIcaCompetent (kind : LroSingleJudgeOrderKind)
    (isInterlocutory disposesEntireCase priorRemedyExists : Bool)
    (benchJudges : Nat) : Bool :=
  lroBenchValid benchJudges &&
  (!isInterlocutory) &&
  disposesEntireCase &&
  match kind with
  | .originalCivilDecree => true
  | .originalCivilFinalOrder => true
  | .art199OtherOrder => !priorRemedyExists
  | .art199_1_b_i_DetentionOrder => false
  | .otherJurisdiction => false

/-- **s. 3(1)–(2) bench gate:** a single-Judge Bench (`judges < 2`) can never hear an ICA. -/
theorem lro_ica_rejects_single_judge (kind : LroSingleJudgeOrderKind)
    (interloc disposes prior : Bool) {j : Nat} (hj : j < 2) :
    lroIcaCompetent kind interloc disposes prior j = false := by
  unfold lroIcaCompetent lroBenchValid lroMinBenchJudges
  rw [decide_eq_false (Nat.not_le_of_gt hj)]
  rfl

/-- **s. 3(3) finality bar:** an interlocutory order or an order not disposing of the entire
case before the Court is never appealable under s. 3(1) or s. 3(2). -/
theorem lro_ica_bars_interlocutory_or_partial (kind : LroSingleJudgeOrderKind)
    (prior : Bool) (j : Nat) :
    (∀ d, lroIcaCompetent kind true d prior j = false) ∧
    (∀ i, lroIcaCompetent kind i false prior j = false) := by
  refine ⟨fun d => ?_, fun i => ?_⟩
  · unfold lroIcaCompetent
    cases lroBenchValid j <;> rfl
  · unfold lroIcaCompetent
    cases lroBenchValid j <;> cases i <;> rfl

/-- **s. 3(2) detention carve-out:** an order under Art. 199(1)(b)(i) (production of a
detained person) is never appealable under s. 3(2). -/
theorem lro_ica_bars_art199_1_b_i (interloc disposes prior : Bool) (j : Nat) :
    lroIcaCompetent .art199_1_b_i_DetentionOrder interloc disposes prior j = false := by
  unfold lroIcaCompetent
  cases lroBenchValid j <;> cases interloc <;> cases disposes <;> rfl

/-- **s. 3(2) proviso:** an Article 199 ICA is barred whenever the underlying proceedings had
at least one appeal, revision, or review against the original order. -/
theorem lro_ica_art199_proviso_bar (interloc disposes : Bool) (j : Nat) :
    lroIcaCompetent .art199OtherOrder interloc disposes true j = false := by
  unfold lroIcaCompetent
  cases lroBenchValid j <;> cases interloc <;> cases disposes <;> rfl

/-- **s. 3(1) vs. s. 3(2) asymmetry:** the s. 3(2) prior-remedy proviso does not affect an
appeal from an original-civil decree or final order under s. 3(1). -/
theorem lro_ica_original_civil_unaffected_by_proviso (interloc disposes : Bool) (j : Nat) :
    lroIcaCompetent .originalCivilDecree interloc disposes true j =
      lroIcaCompetent .originalCivilDecree interloc disposes false j ∧
    lroIcaCompetent .originalCivilFinalOrder interloc disposes true j =
      lroIcaCompetent .originalCivilFinalOrder interloc disposes false j :=
  ⟨rfl, rfl⟩

/-- Exact boundary check across all s. 3(1)–(3) gates. -/
theorem lro_ica_boundaries :
    lroIcaCompetent .originalCivilDecree false true true 2 = true ∧
    lroIcaCompetent .originalCivilFinalOrder false true true 3 = true ∧
    lroIcaCompetent .originalCivilDecree false true false 1 = false ∧
    lroIcaCompetent .art199OtherOrder false true false 2 = true ∧
    lroIcaCompetent .art199OtherOrder false true true 2 = false ∧
    lroIcaCompetent .art199_1_b_i_DetentionOrder false true false 2 = false ∧
    lroIcaCompetent .art199OtherOrder true true false 2 = false ∧
    lroIcaCompetent .art199OtherOrder false false false 2 = false := by
  decide +kernel

def lro3_4Text : StatutoryText :=
  { act := "Law Reforms Ordinance, 1972 (XII of 1972)"
    citation := "Section 3(4)"
    pdfFile := lroPdf
    pdfPage := 3
    verbatim := "(4) Nothing contained in this Ordinance shall be construed as affecting- (a) any appeal under the provisions of the Letters Patent applicable to a High Court or under section 102 of the Code of Civil Procedure, 1908 (V of 1908), which was pending immediately before the commencement of this Ordinance; or (b) any appeal or petition for leave to appeal from a decree, judgment or order of a single Judge of a High Court made to the Supreme Court before the commencement of the Law Reforms (Amendment) Ordinance, 1972.." }

/-- s. 3(4): pre-commencement pending Letters Patent / s. 102 CPC appeals and prior Supreme
Court appeals/leave petitions from a single Judge are unaffected by the Ordinance. -/
def lroS3_4ProceedingSaved
    (pendingLettersPatentOrS102BeforeOrd madeToSupremeCourtBeforeAmendOrd : Bool) : Bool :=
  pendingLettersPatentOrS102BeforeOrd || madeToSupremeCourtBeforeAmendOrd

theorem lro_s3_4_savings_boundaries :
    lroS3_4ProceedingSaved true false = true ∧
    lroS3_4ProceedingSaved false true = true ∧
    lroS3_4ProceedingSaved false false = false := by
  decide +kernel

def lro4Text : StatutoryText :=
  { act := "Law Reforms Ordinance, 1972 (XII of 1972)"
    citation := "Section 4"
    pdfFile := lroPdf
    pdfPage := 3
    verbatim := "4. Computation of period of limitation. In computing the period of limitation for filing an appeal under the provisions of section 3, the period commencing the fourteenth of April, 1972, or the date of the decree or order against which the appeal is to be filed, whichever shall be later, and the date of the commencement of the Law Reforms (Amend-ment) Act, 1972, shall be excluded." }

/-- s. 4: start day of the transitional excluded period is `startDay := max apr14_1972 orderDay`,
and the excluded span runs to `amendActCommenceDay` under the half-open day-difference endpoint
convention `[startDay, amendActCommenceDay)` (`amendActCommenceDay - startDay`, counting one
terminal date rather than both; truncated to `0` if `amendActCommenceDay ≤ startDay`, whereas an
inclusive count of both endpoints when `startDay ≤ amendActCommenceDay` would add `1`). -/
def lroS4ExcludedSpan (apr14_1972 orderDay amendActCommenceDay : Nat) : Nat :=
  amendActCommenceDay - max apr14_1972 orderDay

/-- **s. 4 "whichever shall be later" rule:** an order before 14 April 1972 excludes from
14 April 1972; an order on or after 14 April 1972 excludes from the order date. -/
theorem lro_s4_start_characterization (apr14 ord endDay : Nat) :
    (ord ≤ apr14 → lroS4ExcludedSpan apr14 ord endDay = endDay - apr14) ∧
    (apr14 ≤ ord → lroS4ExcludedSpan apr14 ord endDay = endDay - ord) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · unfold lroS4ExcludedSpan
    rw [Nat.max_def]
    by_cases hle : apr14 ≤ ord
    · have heq : apr14 = ord := Nat.le_antisymm hle h
      rw [if_pos hle, heq]
    · rw [if_neg hle]
  · unfold lroS4ExcludedSpan
    rw [Nat.max_def, if_pos h]

def lro5Text : StatutoryText :=
  { act := "Law Reforms Ordinance, 1972 (XII of 1972)"
    citation := "Section 5"
    pdfFile := lroPdf
    pdfPage := 3
    verbatim := "5. Saving. Notwithstanding anything contained in this Ordinance,- (a) the trial of a warrant case which was pending before a Magistrate immediately before the twenty-first day of December, 1975, and in which charge had been framed; or . (b) any inquiry into a case triable by the Court of Session or High Court in which charge was framed, or in which the accused was committed for trial by the Court of Session or the High Court before the twenty-first day of December, 1975; shall be proceeded with and completed as-if the provisions of the Schedule to this Ordinance relating to amendments in the Code of Criminal Procedure, 1898 (Act V of 1898.), had not come into force: Provided that any such case decided by a Magistrate, or any case in which the accused was committed for trial by the Court of Session or the High Court and decided by it, on or after the said twenty-first day of December, 1975; but before the commencement of the Law Reforms (Amendment) Ordinance, 1976, by following the procedure provided in the said Code as amended by this Ordinance, shall be deemed to have been validly decided." }

/-- s. 5 proviso: validation window `[dec21_1975, amendOrd1976)` for decisions following the
amended CrPC procedure. -/
def lroS5ValidatedDecision (dec21_1975 amendOrd1976 decisionDay : Nat)
    (followedAmendedProcedure : Bool) : Bool :=
  followedAmendedProcedure &&
  decide (dec21_1975 ≤ decisionDay) &&
  decide (decisionDay < amendOrd1976)

/-- **s. 5 proviso bounds:** decisions before 21 Dec 1975 or on/after the 1976 Amendment
Ordinance are outside the validation proviso. -/
theorem lro_s5_proviso_boundaries (d75 d76 : Nat) (h : d75 < d76) :
    lroS5ValidatedDecision d75 d76 d75 true = true ∧
    lroS5ValidatedDecision d75 d76 d76 true = false ∧
    lroS5ValidatedDecision d75 d76 d75 false = false := by
  refine ⟨?_, ?_, rfl⟩
  · unfold lroS5ValidatedDecision
    rw [decide_eq_true (Nat.le_refl d75), decide_eq_true h]
    rfl
  · unfold lroS5ValidatedDecision
    rw [decide_eq_false (Nat.lt_irrefl d76), z_and_false_right]

def lroSchCrpc417Text : StatutoryText :=
  { act := "Law Reforms Ordinance, 1972 (XII of 1972)"
    citation := "Schedule, Item 144 (substituting s. 417 CrPC 1898)"
    pdfFile := lroPdf
    pdfPage := 30
    verbatim := "(3) No application under sub-section (2) for the grant of special leave to appeal from an order of acquittal shall be entertained by the High Court after the expiry of sixty days from the date of that order. (4) If, in any case, the application under sub-section (2) for the grant of special leave to appeal from an order of acquittal is refused, no appeal from that order of acquittal shall lie under sub-section (1)." }

/-- Schedule Item 144 (s. 417(3) CrPC): complainant's special-leave application against an
acquittal must be filed within 60 days from the date of the acquittal order. -/
def lroCrpc417SpecialLeaveDays : Nat := 60

def lroCrpc417SpecialLeaveTimely (orderDay appDay : Nat) : Bool :=
  withinWindow orderDay appDay lroCrpc417SpecialLeaveDays

/-- Schedule Item 144 (s. 417(4) CrPC): once complainant's special-leave application is
refused, no Provincial Government appeal under s. 417(1) lies against that acquittal. -/
def lroCrpc417GovtAppealPermitted (complainantLeaveRefused : Bool) : Bool :=
  !complainantLeaveRefused

theorem lro_crpc417_boundaries (d : Nat) :
    lroCrpc417SpecialLeaveTimely d (d + 60) = true ∧
    lroCrpc417SpecialLeaveTimely d (d + 61) = false ∧
    lroCrpc417GovtAppealPermitted true = false ∧
    lroCrpc417GovtAppealPermitted false = true :=
  ⟨(withinWindow_boundary d 60).1, (withinWindow_boundary d 60).2, rfl, rfl⟩

def lroSchCrpc544AText : StatutoryText :=
  { act := "Law Reforms Ordinance, 1972 (XII of 1972)"
    citation := "Schedule, Item 179 (inserting s. 544A CrPC 1898)"
    pdfFile := lroPdf
    pdfPage := 37
    verbatim := "order the person convicted to pay compensation to the heirs of the person whose death has been caused, or to the person hurt or injured, or to the owner of the property damaged, lost or destroyed, as the case may be, of an amount not exceeding the amount of the fine which the Court is empowered to impose for such offence. | in default of payment, the person ordered to pay such compensation shall suffer imprisonment for a period not exceeding six months, or if it be a Court of the Magistrate of the third class, for a period not exceeding thirty days." }

/-- Schedule Item 179 (s. 544A(1)–(2) CrPC): compensation cannot exceed the Court's fine
power, and default imprisonment cannot exceed 6 months (or 30 days for a 3rd-class
Magistrate). -/
def lroCrpc544ACompensationValid (courtMaxFineRs compRs : Nat) : Bool :=
  decide (compRs ≤ courtMaxFineRs)

def lroCrpc544ADefaultImprisonmentValid (isThirdClassMagistrate : Bool)
    (defaultDays defaultMonths : Nat) : Bool :=
  if isThirdClassMagistrate then decide (defaultDays ≤ 30)
  else decide (defaultMonths ≤ 6)

theorem lro_crpc544A_boundaries :
    lroCrpc544ACompensationValid 50000 50000 = true ∧
    lroCrpc544ACompensationValid 50000 50001 = false ∧
    lroCrpc544ADefaultImprisonmentValid true 30 0 = true ∧
    lroCrpc544ADefaultImprisonmentValid true 31 0 = false ∧
    lroCrpc544ADefaultImprisonmentValid false 0 6 = true ∧
    lroCrpc544ADefaultImprisonmentValid false 0 7 = false := by
  decide +kernel

/-! ## 2. Insolvency (Karachi Division) Act, 1909 (III of 1909)

Territorial scope: High Court of Sind within the limits of the Karachi Division
(ss. 2(bbb), 3, PDF pp. 8–9). Base federal PDF text is formalized; footnotes note historical
Karachi-specific Bombay Act 20 of 1933 / Bom. Act 3 of 1935 amendments on ss. 61, 68, 82–84,
and 122. -/

def ik12Text : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Section 12(1)–(2)"
    pdfFile := ikPdf
    pdfPage := 12
    verbatim := "12. Conditions on which creditor may petition.-(1) A creditor shall not be entitled to present an insolvency petition against a debtor unless- (a) the debt owing by the debtor to the creditor, or, if two or more creditors join in the petition, the aggregate amount of debts owing to such creditors, amounts to five hundred rupees, and (b) the debt is a liquidated sum payable either immediately or at some certain future time, and (c) the act of insolvency on which the petition is grounded has occurred within three months before the presentation of the petition. (2) If the petitioning creditor is a secured creditor, he shall in his petition either state that he is willing to relinquish his security for the benefit of the creditors in the event of the debtor being adjudged insolvent or give an estimate of the value of the security. In the latter case he may be admitted as a petitioning creditor to the extent of the balance of the debt due to him after deducting the value so estimated in the same way as if he were an unsecured creditor." }

/-- s. 12(1)(a): Rs. 500 minimum aggregate debt for a creditor's insolvency petition. -/
def ikCreditorDebtFloorRs : Nat := 500

/-- s. 12(1)(c): 3-month window from act of insolvency to petition presentation. -/
def ikActOfInsolvencyMonths : Nat := 3

/-- s. 12(2): effective debt counted for a creditor (full debt if unsecured or relinquishing
security; balance `debtRs - estimatedSecurityRs` otherwise). -/
def ikEffectiveCreditorDebtRs (debtRs estimatedSecurityRs : Nat)
    (isSecured relinquishesSecurity : Bool) : Nat :=
  if isSecured && !relinquishesSecurity then debtRs - estimatedSecurityRs else debtRs

/-- s. 12(1)–(2): creditor petition entitlement. -/
def ikCreditorMayPetition (debtRs estimatedSecurityRs : Nat)
    (isSecured relinquishesSecurity isLiquidatedCertain : Bool)
    (actMonth petitionMonth : Nat) : Bool :=
  decide (ikCreditorDebtFloorRs ≤
    ikEffectiveCreditorDebtRs debtRs estimatedSecurityRs isSecured relinquishesSecurity) &&
  isLiquidatedCertain &&
  withinWindow actMonth petitionMonth ikActOfInsolvencyMonths

/-- **s. 12(1)(a) & (2):** a secured creditor who does not relinquish security and whose
unsecured balance is below Rs. 500 cannot petition, even if the gross debt exceeds Rs. 500. -/
theorem ik_s12_secured_balance_gate {debt sec actM petM : Nat} (hlt : debt - sec < 500) :
    ikCreditorMayPetition debt sec true false true actM petM = false := by
  change (decide (500 ≤ debt - sec) && true && withinWindow actM petM 3) = false
  rw [decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

/-- **s. 12(1)(c) chronological lower bound:** a petition filed before the act of insolvency
alleged is never entitled under s. 12(1)(c). -/
theorem ik_s12_before_act_rejected (debt sec : Nat) (isSec rel liq : Bool)
    {actM petM : Nat} (hlt : petM < actM) :
    ikCreditorMayPetition debt sec isSec rel liq actM petM = false := by
  unfold ikCreditorMayPetition ikActOfInsolvencyMonths
  rw [withinWindow_before_trigger hlt, z_and_false_right]

/-- **s. 12(1)(c) chronological & window bounds:** an act of insolvency occurring after the
petition or more than 3 months before it never supports a creditor's petition. -/
theorem ik_s12_boundaries (m : Nat) :
    ikCreditorMayPetition 500 0 false false true m (m + 3) = true ∧
    ikCreditorMayPetition 499 0 false false true m (m + 3) = false ∧
    ikCreditorMayPetition 500 0 false false true m (m + 4) = false ∧
    ikCreditorMayPetition 800 300 true false true m m = true ∧
    ikCreditorMayPetition 800 301 true false true m m = false ∧
    ikCreditorMayPetition 800 800 true true true m m = true := by
  have hb := withinWindow_boundary m 3
  refine ⟨?_, rfl, ?_, ?_, rfl, ?_⟩
  · unfold ikCreditorMayPetition ikEffectiveCreditorDebtRs ikCreditorDebtFloorRs ikActOfInsolvencyMonths
    rw [hb.1]; rfl
  · unfold ikCreditorMayPetition ikEffectiveCreditorDebtRs ikCreditorDebtFloorRs ikActOfInsolvencyMonths
    rw [hb.2]; rfl
  · unfold ikCreditorMayPetition ikEffectiveCreditorDebtRs ikCreditorDebtFloorRs ikActOfInsolvencyMonths
    have h0 : withinWindow m m 3 = true :=
      z_and_intro (decide_eq_true (Nat.le_refl m)) (decide_eq_true (z_le_add_right m 3))
    rw [h0]; rfl
  · unfold ikCreditorMayPetition ikEffectiveCreditorDebtRs ikCreditorDebtFloorRs ikActOfInsolvencyMonths
    have h0 : withinWindow m m 3 = true :=
      z_and_intro (decide_eq_true (Nat.le_refl m)) (decide_eq_true (z_le_add_right m 3))
    rw [h0]; rfl

def ik14Text : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Section 14(1)–(2)"
    pdfFile := ikPdf
    pdfPage := 13
    verbatim := "14. Conditions on which debtor may petition.-(1) A debtor shall not be entitled to present an insolvency petition unless- (a) his debts amount to five hundred rupees, or (b) he has been arrested and imprisoned in execution of the decree of any Court for the payment of money, or (c) an order of attachment in execution of such a decree has been made and is subsisting against his property. | (2) A debtor in respect of whom an order of adjudication, whether made under this Act or under the Provincial Insolvency Act, 1920 (V of 1920), has been annulled owing to his failure to apply or to prosecute an application for his discharge shall not be entitled to present an insolvency petition" }

/-- s. 14(1)–(2): debtor's petition eligibility (Rs. 500 debt OR arrest/imprisonment under
money decree OR subsisting attachment under money decree, AND Court leave if a prior
adjudication was annulled for failure to apply for or prosecute discharge). -/
def ikDebtorMayPetition (debtsRs : Nat)
    (arrestedImprisoned subsistingAttachment priorAnnulledForDischargeFailure courtLeave : Bool) :
    Bool :=
  (decide (500 ≤ debtsRs) || arrestedImprisoned || subsistingAttachment) &&
  (!priorAnnulledForDischargeFailure || courtLeave)

theorem ik_s14_boundaries :
    ikDebtorMayPetition 500 false false false false = true ∧
    ikDebtorMayPetition 499 false false false false = false ∧
    ikDebtorMayPetition 0 true false false false = true ∧
    ikDebtorMayPetition 0 false true false false = true ∧
    ikDebtorMayPetition 1000 false false true false = false ∧
    ikDebtorMayPetition 1000 false false true true = true := by
  decide +kernel

def ik24Text : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Section 24(2)"
    pdfFile := ikPdf
    pdfPage := 16
    verbatim := "(2) The schedule shall be so submitted within the following times, namely:- (a) if the order is made on the petition of the debtor, within thirty days from the date of the order, (b) if the order is made on the petition of a creditor, within thirty days from the date of service of the order." }

/-- s. 24(2): insolvent's schedule due within 30 days (from order date on debtor's petition,
or from service date on creditor's petition). -/
def ikScheduleDays : Nat := 30

def ikScheduleTimely (triggerDay submissionDay : Nat) : Bool :=
  withinWindow triggerDay submissionDay ikScheduleDays

theorem ik_s24_boundary (t : Nat) :
    ikScheduleTimely t (t + 30) = true ∧ ikScheduleTimely t (t + 31) = false :=
  withinWindow_boundary t 30

def ik28_29Text : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Sections 28(2) and 29(5)"
    pdfFile := ikPdf
    pdfPage := 18
    verbatim := "if on the consideration of such proposal the majority in number and three-fourths in value of all the creditors whose debts are proved resolve to accept the proposal, the same shall be deemed to be duly accepted by the creditors. | the Court shall refuse to approve the proposal unless it provides reasonable security for payment of not less than four annas in the rupee on all the unsecured debts provable against the debtor’s estate." }

def ik39Text : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Section 39(1)(c) and (2)(a)"
    pdfFile := ikPdf
    pdfPage := 22
    verbatim := "(c) suspend the discharge until a dividend of not less than four annas in the rupee has been paid to the creditors; or | (a) that the insolvent’s assets are not of a value equal to four annas in the rupee on the amount of his unsecured liabilities" }

/-- s. 28(2): creditor acceptance of a composition/scheme requires BOTH a strict majority in
number AND at least three-fourths in value of all proved creditors. -/
def ikCompositionAccepted (totalCreditors yesCreditors totalValueRs yesValueRs : Nat) : Bool :=
  strictMajority totalCreditors yesCreditors &&
  fractionMet 3 4 totalValueRs yesValueRs

/-- ss. 29(5), 39(1)(c), 39(2)(a): "four annas in the rupee" (4 of 16 annas = 1/4) floor on
unsecured provable debts, encoded directly as `4 * unsecuredDebtsRs ≤ 16 * paymentOrAssetsRs`
(equivalent to `unsecuredDebtsRs ≤ 4 * paymentOrAssetsRs`, so vacuously `true` when
`unsecuredDebtsRs = 0`). -/
def ikFourAnnasInRupeeMet (unsecuredDebtsRs paymentOrAssetsRs : Nat) : Bool :=
  decide (4 * unsecuredDebtsRs ≤ 16 * paymentOrAssetsRs)

/-- **Four-annas-in-the-rupee exact reduction:** 4 annas out of a 16-anna rupee is identically
one-fourth (`unsecured ≤ 4 * payment`). -/
theorem ik_four_annas_iff_quarter (unsecured payment : Nat) :
    (4 * unsecured ≤ 16 * payment) ↔ (unsecured ≤ 4 * payment) := by
  constructor
  · intro h
    have h1 : 4 * unsecured ≤ 4 * (4 * payment) := by
      rw [← Statutes.z_mul_assoc]; exact h
    exact z_le_of_mul_le_mul_left (by decide +kernel : 0 < 4) h1
  · intro h
    have h1 : 4 * unsecured ≤ 4 * (4 * payment) := Nat.mul_le_mul_left 4 h
    rw [← Statutes.z_mul_assoc] at h1
    exact h1

theorem ik_s28_s29_boundaries :
    ikCompositionAccepted 4 3 1000 750 = true ∧
    ikCompositionAccepted 4 2 1000 750 = false ∧
    ikCompositionAccepted 4 3 1000 749 = false ∧
    ikCompositionAccepted 0 0 1000 1000 = false ∧
    ikFourAnnasInRupeeMet 1000 250 = true ∧
    ikFourAnnasInRupeeMet 1000 249 = false := by
  decide +kernel

def ik49Text : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Section 49(1)(b), (c) and (6)"
    pdfFile := ikPdf
    pdfPage := 26
    verbatim := "(b) all salary or wages of any clerk, servant or labourer in respect of services rendered to the insolvent during four months before the date of the presentation of the petition, not exceeding three hundred rupees for each such clerk, and one hundred rupees for each such servant or labourer; and (c) rent due to a landlord from the insolvent: provided the amount payable under this clause shall not exceed one month’s rent. | (6) Where there is any surplus after payment of the foregoing debts, it shall be applied in payment of interest from the date on which the debtor is adjudged an insolvent at the rate of six per centum per annum on all debts proved in the insolvency." }

inductive IkEmployeeKind where
  | clerk
  | servantOrLabourer
  deriving DecidableEq, Repr

/-- s. 49(1)(b): priority wage ceiling (Rs. 300 for a clerk, Rs. 100 for a servant/labourer)
over services rendered during the 4 months before petition presentation. -/
def ikPriorityWageWindowMonths : Nat := 4

def ikPriorityWageCapRs : IkEmployeeKind → Nat
  | .clerk => 300
  | .servantOrLabourer => 100

def ikPriorityWageAllowed (kind : IkEmployeeKind)
    (serviceMonth petitionMonth claimedRs : Nat) : Bool :=
  withinWindow serviceMonth petitionMonth ikPriorityWageWindowMonths &&
  decide (claimedRs ≤ ikPriorityWageCapRs kind)

/-- s. 49(1)(c): landlord rent priority capped at one month's rent. -/
def ikPriorityRentAllowed (oneMonthRentRs claimedRs : Nat) : Bool :=
  decide (claimedRs ≤ oneMonthRentRs)

/-- s. 49(6): statutory surplus interest rate is 6% per annum. -/
def ikSurplusInterestPct : Nat := 6

/-- **s. 49(1)(b) wage-cap ratio:** a clerk's statutory priority ceiling is exactly three times
that of a servant or labourer. -/
theorem ik_s49_clerk_is_three_times_servant :
    ikPriorityWageCapRs .clerk = 3 * ikPriorityWageCapRs .servantOrLabourer ∧
    ikSurplusInterestPct = 6 := by
  decide +kernel

theorem ik_s49_boundaries (m : Nat) :
    ikPriorityWageAllowed .clerk m (m + 4) 300 = true ∧
    ikPriorityWageAllowed .clerk m (m + 4) 301 = false ∧
    ikPriorityWageAllowed .clerk m (m + 5) 300 = false ∧
    ikPriorityWageAllowed .servantOrLabourer m (m + 4) 100 = true ∧
    ikPriorityWageAllowed .servantOrLabourer m (m + 4) 101 = false ∧
    ikPriorityRentAllowed 2500 2500 = true ∧
    ikPriorityRentAllowed 2500 2501 = false := by
  have hb := withinWindow_boundary m 4
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · unfold ikPriorityWageAllowed ikPriorityWageWindowMonths ikPriorityWageCapRs
    rw [hb.1]; rfl
  · unfold ikPriorityWageAllowed ikPriorityWageWindowMonths ikPriorityWageCapRs
    rw [hb.1]; rfl
  · unfold ikPriorityWageAllowed ikPriorityWageWindowMonths ikPriorityWageCapRs
    rw [hb.2]; rfl
  · unfold ikPriorityWageAllowed ikPriorityWageWindowMonths ikPriorityWageCapRs
    rw [hb.1]; rfl
  · unfold ikPriorityWageAllowed ikPriorityWageWindowMonths ikPriorityWageCapRs
    rw [hb.1]; rfl

def ik55_56Text : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Sections 55 and 56(1)–(2)"
    pdfFile := ikPdf
    pdfPage := 28
    verbatim := "55. Avoidance of voluntary transfer. Any transfer of property, not being a transfer made before and in consideration of marriage, or made in favour of a purchaser or incumbrancer in good faith and for valuable consideration, shall, if the transferor is adjudged insolvent within two years after the date of the transfer, be void against the official assignee. 56. Avoidance of preference in certain cases. (1) Every transfer of property, every payment made, every obligation incurred, and every judicial proceeding taken or suffered by any person unable to pay his debts as they become due from his own money in favour of any creditor, with a view of giving that creditor a preference over the other creditors, shall, if such person is adjudged insolvent on a petition presented within three months after the date thereof, be deemed fraudulent and void as against the official assignee. (2) This section shall not affect the rights of any person making title in good faith and for valuable consideration through or under a creditor of the insolvent." }

/-- s. 55: voluntary-transfer avoidance window is 2 years after transfer, exempting marriage
settlements and bona fide transfers for valuable consideration. -/
def ikVoluntaryTransferVoidable (isMarriageSettlement isBonaFideForValue : Bool)
    (transferYear adjudicationYear : Nat) : Bool :=
  (!isMarriageSettlement) &&
  (!isBonaFideForValue) &&
  withinWindow transferYear adjudicationYear 2

/-- s. 56(1)–(2): fraudulent-preference avoidance window is 3 months from transaction to
petition presentation (saving bona fide sub-purchasers for value under s. 56(2)). -/
def ikFraudulentPreferenceVoidable
    (unableToPay viewOfPreference adjudgedInsolvent bonaFideSubPurchaser : Bool)
    (txMonth petitionMonth : Nat) : Bool :=
  unableToPay && viewOfPreference && adjudgedInsolvent &&
  (!bonaFideSubPurchaser) &&
  withinWindow txMonth petitionMonth 3

theorem ik_s55_s56_boundaries (y m : Nat) :
    ikVoluntaryTransferVoidable false false y (y + 2) = true ∧
    ikVoluntaryTransferVoidable false false y (y + 3) = false ∧
    ikVoluntaryTransferVoidable true false y (y + 1) = false ∧
    ikVoluntaryTransferVoidable false true y (y + 1) = false ∧
    ikFraudulentPreferenceVoidable true true true false m (m + 3) = true ∧
    ikFraudulentPreferenceVoidable true true true false m (m + 4) = false ∧
    ikFraudulentPreferenceVoidable true true true true m (m + 1) = false := by
  have h2 := withinWindow_boundary y 2
  have h3 := withinWindow_boundary m 3
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · unfold ikVoluntaryTransferVoidable; exact h2.1
  · unfold ikVoluntaryTransferVoidable; exact h2.2
  · unfold ikFraudulentPreferenceVoidable; exact h3.1
  · unfold ikFraudulentPreferenceVoidable; exact h3.2
  · rfl

def ik62MainText : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Section 62(1)"
    pdfFile := ikPdf
    pdfPage := 29
    verbatim := "62. Disclaimer of onerous property.-(1) | by writing signed by him, at any time within twelve months after the insolvent has been adjudged insolvent, disclaim the property:" }

def ik62_64Text : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Sections 62(1) proviso and 64"
    pdfFile := ikPdf
    pdfPage := 30
    verbatim := "Provided that, where any such property has not come to the knowledge of the official assignee within one month after such adjudication as aforesaid, he may disclaim the property at any time within twelve months after he has first become aware thereof. | the official assignee has for a period of twenty eight days after the receipt of the application, or such extended period as may be allowed by the Court, declined or neglected to give notice that he disclaims the property" }

/-- s. 62(1) & proviso: 12-month disclaimer clock from adjudication whenever the property came
to the official assignee's knowledge within 1 month after adjudication (including prior
knowledge before adjudication, `knowledgeMonth ≤ adjudMonth + 1`); if it first came to his
knowledge strictly more than 1 month after adjudication (`adjudMonth + 1 < knowledgeMonth`),
12 months from `knowledgeMonth`. -/
def ikDisclaimerTimely (adjudMonth knowledgeMonth disclaimerMonth : Nat) : Bool :=
  if adjudMonth + 1 < knowledgeMonth then
    withinWindow knowledgeMonth disclaimerMonth 12
  else
    withinWindow adjudMonth disclaimerMonth 12

/-- s. 64: 28-day clock (plus any Court extension) after receipt of written demand to disclaim;
expired iff `demandDay ≤ noticeDay` and `noticeDay` falls strictly past
`demandDay + 28 + courtExtensionDays` (a date preceding the demand is never expired). -/
def ikDisclaimerDemandExpired (demandDay noticeDay courtExtensionDays : Nat) : Bool :=
  decide (demandDay ≤ noticeDay) &&
  !withinWindow demandDay noticeDay (28 + courtExtensionDays)

theorem ik_s62_s64_boundaries :
    ikDisclaimerTimely 10 8 21 = true ∧
    ikDisclaimerTimely 10 8 22 = true ∧
    ikDisclaimerTimely 10 8 23 = false ∧
    ikDisclaimerTimely 10 11 22 = true ∧
    ikDisclaimerTimely 10 11 23 = false ∧
    ikDisclaimerTimely 10 12 24 = true ∧
    ikDisclaimerTimely 10 13 25 = true ∧
    ikDisclaimerTimely 10 13 26 = false ∧
    ikDisclaimerDemandExpired 5 3 0 = false ∧
    ikDisclaimerDemandExpired 5 33 0 = false ∧
    ikDisclaimerDemandExpired 5 34 0 = true ∧
    ikDisclaimerDemandExpired 5 43 10 = false ∧
    ikDisclaimerDemandExpired 5 44 10 = true := by
  decide +kernel

def ik69Text : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Section 69(2)–(3)"
    pdfFile := ikPdf
    pdfPage := 32
    verbatim := "(2) The first dividend (if any) shall be declared and be distributed within one year after the adjudication, unless the official assignee satisfies the Court that there is sufficient reason for postponing the declaration to a later date. (3) Subsequent dividends shall, in the absence of sufficient reason to the contrary, be declared and be payable at intervals of not more than six months." }

def ik122Text : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Section 122"
    pdfFile := ikPdf
    pdfPage := 44
    verbatim := "122. Lapse and credit to Government of unclaimed dividends. Where the official assignee has under his control any dividend which has remained unclaimed for fifteen years from the date of declaration or such less period as may be prescribed, he shall pay the same to the account and credit of the Provincial Government, unless the Court otherwise directs." }

/-- s. 69(2)–(3) & s. 122: first dividend within 12 months (1 year) unless postponed for
sufficient reason shown to the Court; subsequent dividends at ≤ 6-month intervals; unclaimed
dividends lapse to the Provincial Government after the default 15-year statutory period
(subject to `"such less period as may be prescribed"` by rules and `"unless the Court otherwise
directs"`). -/
def ikFirstDividendMonths : Nat := 12
def ikSubsequentDividendMonths : Nat := 6
def ikUnclaimedDividendLapseYears : Nat := 15

def ikDividendLapsed (declYear checkYear : Nat) : Bool :=
  afterWaitingPeriod declYear checkYear ikUnclaimedDividendLapseYears

theorem ik_s69_s122_clocks (y : Nat) :
    ikFirstDividendMonths = 2 * ikSubsequentDividendMonths ∧
    ikDividendLapsed y (y + 15) = true ∧
    ikDividendLapsed y (y + 14) = false :=
  ⟨rfl, (afterWaitingPeriod_boundary y 15 (by decide +kernel)).1,
   (afterWaitingPeriod_boundary y 15 (by decide +kernel)).2⟩

def ik8_2Text : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Section 8(2)"
    pdfFile := ikPdf
    pdfPage := 10
    verbatim := "(2) Orders in insolvency matters shall at the instance of any person aggrieved, be subject to appeal as follows, namely:- (a) an appeal from an order made by an officer of the Court empowered under section 6 shall lie to the Judge assigned under section 4 for the transaction and disposal of matters in insolvency and no further appeal shall lie except by leave of such Judge; (b) save as otherwise provided in clause (a), an appeal from an order made by a Judge in the exercise of the jurisdiction conferred by this Act shall" }

/-- s. 8(2)(a): further appeal beyond the assigned insolvency Judge from a s. 6 officer's order
requires leave of that Judge. -/
def ikS6OfficerFurtherAppealAllowed (assignedJudgeGrantedLeave : Bool) : Bool :=
  assignedJudgeGrantedLeave

def ik101_102Text : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Sections 101 and 102"
    pdfFile := ikPdf
    pdfPage := 38
    verbatim := "101. Limitation of appeals. The period of limitation for an appeal from any act or decision of the official assignee, or from an order made by an officer of the Court empowered under section 6, shall be twenty days from the date of such act, decision or order, as the case may be. | 102. Undischarged insolvent obtaining credit. An undischarged insolvent obtaining credit to the extent of fifty rupees or upwards from any person without informing such person that he is an undischarged insolvent shall, on conviction by a Magistrate, be punishable with imprisonment for a term which may extend to six months, or with fine, or with both." }

/-- s. 101: 20-day limitation period for appeals from the official assignee or a s. 6 officer. -/
def ikOfficerAppealDays : Nat := 20

def ikOfficerAppealTimely (orderDay appealDay : Nat) : Bool :=
  withinWindow orderDay appealDay ikOfficerAppealDays

/-- s. 102: Rs. 50 credit floor for an undischarged insolvent's non-disclosure offence, and
6-month imprisonment / uncapped fine / both sentence band. -/
def ikUndischargedCreditFloorRs : Nat := 50

def ikS102OffenceCommitted (isUndischarged informedLender : Bool) (creditRs : Nat) : Bool :=
  isUndischarged && (!informedLender) && decide (ikUndischargedCreditFloorRs ≤ creditRs)

def ikS102Band : SentenceBand :=
  { minMonths := 0, maxMonths := 6, minFineRs := 0, maxFineRs := none, mode := .eitherOrBoth }

def ik103Text : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Section 103"
    pdfFile := ikPdf
    pdfPage := 39
    verbatim := "shall on conviction be punishable with imprisonment for a term which may extend to two years." }

/-- s. 103: fraudulent-insolvent offences carry imprisonment up to 24 months (2 years) only. -/
def ikS103Band : SentenceBand :=
  { minMonths := 0, maxMonths := 24, minFineRs := 0, maxFineRs := some 0, mode := .imprisonmentOnly }

theorem ik_s101_s102_s103_boundaries (d : Nat) :
    ikOfficerAppealTimely d (d + 20) = true ∧
    ikOfficerAppealTimely d (d + 21) = false ∧
    ikS102OffenceCommitted true false 50 = true ∧
    ikS102OffenceCommitted true false 49 = false ∧
    ikS102OffenceCommitted true true 500 = false ∧
    sentenceLawful ikS102Band 6 0 = true ∧
    sentenceLawful ikS102Band 7 0 = false ∧
    sentenceLawful ikS103Band 24 0 = true ∧
    sentenceLawful ikS103Band 25 0 = false ∧
    sentenceLawful ikS103Band 12 100 = false ∧
    ikS6OfficerFurtherAppealAllowed false = false ∧
    ikS6OfficerFurtherAppealAllowed true = true :=
  ⟨(withinWindow_boundary d 20).1, (withinWindow_boundary d 20).2,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def ik106Text : StatutoryText :=
  { act := "Insolvency (Karachi Division) Act, 1909 (III of 1909)"
    citation := "Section 106(1)"
    pdfFile := ikPdf
    pdfPage := 40
    verbatim := "106. Summary administration in small cases.-(1) Where the Court is satisfied by affidavit or otherwise, or the official assignee reports to the Court, that the property of an insolvent is not likely to exceed in value three thousand rupees or such other less amount as may be prescribed, the Court may make an order that the insolvent’s estate be administered in a summary manner, and thereupon the provisions of this Act shall be subject to the following modifications, namely:- (a) no appeal shall lie from any order of the Court, except by leave of the Court; | Provided that nothing in this section shall permit the modification of the provisions of this Act relating to the discharge of the insolvent." }

/-- s. 106(1): Rs. 3,000 maximum estate value for summary administration (or a lower prescribed
cap `prescribedCapRs`). -/
def ikSummaryMaxValueRs : Nat := 3000

def ikSummaryEligible (estimatedValueRs : Nat) (prescribedCapRs : Option Nat) : Bool :=
  match prescribedCapRs with
  | none => decide (estimatedValueRs ≤ ikSummaryMaxValueRs)
  | some cap => decide (estimatedValueRs ≤ min ikSummaryMaxValueRs cap)

/-- s. 106(1)(a): in summary administration, appeals lie only by leave of the Court. -/
def ikSummaryAppealAllowed (hasCourtLeave : Bool) : Bool := hasCourtLeave

theorem ik_s106_boundaries :
    ikSummaryEligible 3000 none = true ∧
    ikSummaryEligible 3001 none = false ∧
    ikSummaryEligible 2000 (some 2000) = true ∧
    ikSummaryEligible 2001 (some 2000) = false ∧
    ikSummaryEligible 3001 (some 5000) = false ∧
    ikSummaryAppealAllowed false = false ∧
    ikSummaryAppealAllowed true = true := by
  decide +kernel

/-! ## 3. Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)

Territorial scope & hybrid amendments: Originally Bombay Act VII of 1925; s. 2 of the PDF
prints `"extends to the whole of the Province of Sind"`, extended across West Pakistan by
W.P. Ord. VII of 1965 (PDF p. 6 fn. 5). Footnotes record both Sind amendments (notably Sind
Act VI of 1977 raising s. 7(1) / s. 9(2)(a) from 10 to **30** members while leaving s. 48 at
**10**) and Federal Act XXVIII of 2020 (marked `(only for ICT)` on ss. 3(a), 17A(2)–(6),
34A, 49A, 60(e), 61, and 61A). -/

def sc6_7Text : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Sections 6 and 7(1)–(2)"
    pdfFile := sindCoopPdf
    pdfPage := 9
    verbatim := "6. Restrictions on interest of member of society with limited liability and a share capital. Where the liability of the members of a society is limited by shares, no member other than a society shall__ (a) hold more than such portion of the share capital of the society, subject to a maximum of one-fifth, as may be prescribed by the rules; or (b) have or claim any interest in the shares of the society exceeding three thousand rupees: provided that if the society is a housing society a member may have or claim an interest in the shares of the society not exceeding Rs. 10,000. 7 Conditions of Registration.___(1) No society, other than a society of which a member is a | society, shall be registered under this Act, which does not consist of at least thirty persons above the age of eighteen years | banking society or which uses as part of its name under which it proposes to carry on business the word ‘bank’ or ‘banking’ shall be registered under this Act unless its paid-up share capital amounts to rupees 20,000 or more;" }

/-- s. 6: shareholding cap for an individual (non-society) member of a society limited by
shares: at most `1/5` of total share capital AND interest `≤ Rs. 3,000` (or `≤ Rs. 10,000` for
a housing society). Registered-society members are exempt. -/
def scMaxShareInterestRs (isHousingSociety : Bool) : Nat :=
  if isHousingSociety then 10000 else 3000

def scShareholdingLawful (isSocietyMember isHousingSociety : Bool)
    (totalShares memberShares memberInterestRs : Nat) : Bool :=
  if isSocietyMember then true
  else
    fractionCapped 1 5 totalShares memberShares &&
    decide (memberInterestRs ≤ scMaxShareInterestRs isHousingSociety)

/-- **s. 6 housing-society relaxation:** any non-housing shareholding compliant with s. 6 is
also compliant for a housing society. -/
theorem sc_s6_non_housing_implies_housing {total mShares mRs : Nat}
    (h : scShareholdingLawful false false total mShares mRs = true) :
    scShareholdingLawful false true total mShares mRs = true := by
  unfold scShareholdingLawful scMaxShareInterestRs at h ⊢
  exact z_and_intro (z_and_left h)
    (decide_eq_true (Nat.le_trans (of_decide_eq_true (z_and_right h)) (by decide +kernel)))

/-- s. 7(1)–(2): minimum 30 members strictly above 18 years (as amended by Sind Act VI of
1977) when no member is a society; Rs. 20,000 paid-up share capital floor for a banking society
(expressly scoped in s. 7(2) to societies formed after the commencement of the Sind
Co-operative Societies (Amendment) Act, 1943 — Sind Act XVI of 1943). -/
def scMinMembersToRegister : Nat := 30
def scMinMemberAgeExclusive : Nat := 18
def scBankingMinPaidUpCapitalRs : Nat := 20000

def scRegistrationNumbersMet (hasSocietyMember isBankingSociety : Bool)
    (majorMemberCount paidUpCapitalRs : Nat) : Bool :=
  (hasSocietyMember || decide (scMinMembersToRegister ≤ majorMemberCount)) &&
  (!isBankingSociety || decide (scBankingMinPaidUpCapitalRs ≤ paidUpCapitalRs))

def sc48_49AText : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Sections 48 and 49A (ICT)"
    pdfFile := sindCoopPdf
    pdfPage := 24
    verbatim := "48. Society may be wound up if membership is reduced. Where it is a condition of the registration of a society that it shall consist of at least then members who are majors, the Registrar may by order in writing direct the society to be wound up, if at any time it is proved to his satisfaction that the membership has been reduced to less than ten such members. | 49A. Records of the society whose registration has been cancelled. ___ (1) The Registrar shall, for a period not less than five years, keep all the records of a society along with proceeding of liquidation completed whose registration has been cancelled. (2) The Secretary of the society whose registration has been cancelled shall also keep the records of the society for a period not less than five years and the society shall not dispose of its record after five years without the approval of the Registrar." }

/-- s. 48: winding-up trigger remains `< 10` major members (the PDF also prints the typo
`"then"` for `"ten"`), creating an unamended statutory gap `[10, 29]` below s. 7(1)'s 30.
By its express opening clause, s. 48 applies only `"Where it is a condition of the registration
of a society that it shall consist of at least ten members who are majors"` — societies of which
a member is a society (exempt from the individual-member floor under s. 7(1)) are therefore
exempt from s. 48. -/
def scWindingUpMemberFloor : Nat := 10

def scWindingUpTriggeredByReduction (majorMemberCount : Nat) : Bool :=
  decide (majorMemberCount < scWindingUpMemberFloor)

/-- s. 49A (ICT-only via Act XXVIII of 2020): 5-year minimum record retention after
cancellation; Secretary also needs Registrar's approval even after 5 years. -/
def scCancelledRecordDisposalLawful (yearsKept : Nat) (isSecretary hasRegistrarApproval : Bool) :
    Bool :=
  decide (5 ≤ yearsKept) && (!isSecretary || hasRegistrarApproval)

/-- **Statutory drafting gap between s. 7(1) and s. 48:** every member count in `10..29` fails
s. 7(1)'s 30-member registration floor yet does not trigger s. 48's `< 10` winding-up floor. -/
theorem sc_s7_s48_gap {n : Nat} (hlo : 10 ≤ n) (hhi : n < 30) :
    scRegistrationNumbersMet false false n 0 = false ∧
    scWindingUpTriggeredByReduction n = false := by
  refine ⟨?_, ?_⟩
  · unfold scRegistrationNumbersMet scMinMembersToRegister
    rw [decide_eq_false (Nat.not_le_of_gt hhi)]
    rfl
  · unfold scWindingUpTriggeredByReduction scWindingUpMemberFloor
    exact decide_eq_false (Nat.not_lt_of_ge hlo)

theorem sc_s6_s7_s49A_boundaries :
    scShareholdingLawful false false 100 20 3000 = true ∧
    scShareholdingLawful false false 100 21 3000 = false ∧
    scShareholdingLawful false false 100 20 3001 = false ∧
    scShareholdingLawful false true 100 20 10000 = true ∧
    scShareholdingLawful false true 100 20 10001 = false ∧
    scShareholdingLawful false false 0 0 0 = false ∧
    scShareholdingLawful true false 0 999 999999 = true ∧
    scRegistrationNumbersMet false true 30 20000 = true ∧
    scRegistrationNumbersMet false true 30 19999 = false ∧
    scCancelledRecordDisposalLawful 5 true true = true ∧
    scCancelledRecordDisposalLawful 5 true false = false ∧
    scCancelledRecordDisposalLawful 4 false true = false := by
  decide +kernel

def sc12_13_15Text : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Sections 12, 13 and 15(1)–(2)"
    pdfFile := sindCoopPdf
    pdfPage := 11
    verbatim := "12. Annual general meeting. Every society shall within a period of three months after the date fixed for making up its accounts for the year under the rules for the time being in force call a general meeting of its members. 13. Special general meetings. A special general meeting may be called at any time by a majority of the committee and shall be called within one month___ (1) on the requisition in writing of one-fifth of the members of the society, or (2) at the instance of the Registrar. | 15. Amalgamation or transfer of societies. (1) Any two or more societies may, with the approval of the Registrar by a resolution passed by a three-fourths majority of the members present at a special general meeting of each such society held for the purpose, amalgamate as a single society; Provided that each member has had clear fifteen days, written notice of the resolution and the date of the meeting. | Provided that when any such amalgamation or transfer of assets and liabilities involves the transfer of its liabilities by any society to any other society, it will not be made without giving three months’ notice to the creditors of both or all such societies: Provided further that if a creditor or creditors of any of the societies concerned objects or object to such amalgamation or transfer of assets and liabilities and gives or give written notice to that effect to the society or societies concerned one month before the date fixed for such amalgamation or transfer, the amalgamation or transfer shall not be made until the dues of such creditor or creditors have been satisfied." }

/-- s. 12: AGM called within 3 months after accounts date. -/
def scAgmTimely (accountsMonth agmMonth : Nat) : Bool :=
  withinWindow accountsMonth agmMonth 3

/-- s. 13: SGM mandatory within 1 month upon written requisition of ≥ 1/5 of members. -/
def scSgmRequisitionValid (totalMembers signatories : Nat) : Bool :=
  fractionMet 1 5 totalMembers signatories

def scSgmTimely (reqMonth meetingMonth : Nat) : Bool :=
  withinWindow reqMonth meetingMonth 1

/-- s. 15(1)–(2): amalgamation/transfer requires Registrar approval, ≥ 3/4 of members present,
≥ 15 clear days' written notice to members, and (when liabilities transfer) ≥ 3 months'
creditor notice with satisfaction of any creditor objecting ≥ 1 month before the fixed date. -/
def scAmalgamationLawful (registrarApproved transfersLiabilities
    timelyCreditorObjection creditorDuesPaid : Bool)
    (presentMembers yesVotes memberNoticeDays creditorNoticeMonths : Nat) : Bool :=
  registrarApproved &&
  fractionMet 3 4 presentMembers yesVotes &&
  decide (15 ≤ memberNoticeDays) &&
  (!transfersLiabilities ||
    (decide (3 ≤ creditorNoticeMonths) && (!timelyCreditorObjection || creditorDuesPaid)))

theorem sc_s12_s13_s15_boundaries (m : Nat) :
    scAgmTimely m (m + 3) = true ∧ scAgmTimely m (m + 4) = false ∧
    scSgmRequisitionValid 25 5 = true ∧ scSgmRequisitionValid 25 4 = false ∧
    scSgmTimely m (m + 1) = true ∧ scSgmTimely m (m + 2) = false ∧
    scAmalgamationLawful true true true true 20 15 15 3 = true ∧
    scAmalgamationLawful true true true false 20 15 15 3 = false ∧
    scAmalgamationLawful true true false false 20 14 15 3 = false ∧
    scAmalgamationLawful true true false false 20 15 14 3 = false ∧
    scAmalgamationLawful true true false false 20 15 15 2 = false :=
  ⟨(withinWindow_boundary m 3).1, (withinWindow_boundary m 3).2,
   rfl, rfl, (withinWindow_boundary m 1).1, (withinWindow_boundary m 1).2,
   rfl, rfl, rfl, rfl, rfl⟩

def sc18_18AText : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Sections 18(1) and 18A(a)"
    pdfFile := sindCoopPdf
    pdfPage := 13
    verbatim := "18. Votes of members. (1) No member of any society shall have more than one vote in its affairs, provided that in the case of an equality of votes the chairman shall have a casting vote. | 18A. Disqualification for being, and for voting at an election of Director, Manager or other officer of the society. A member of the Society to which the provisions of this section have been applied by the Provincial Government by notification in the Official Gazette shall be disqualified for being, and for voting at an election of, a Director, Manager or other officer of the Society____ (a) if he has taken a loan from the Society which has been outstanding for six months or more after it has become payable and has not been re-paid up to the day immediately preceding the date of the election, or" }

def sc18Ab_19Text : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Sections 18A(b) and 19(2)"
    pdfFile := sindCoopPdf
    pdfPage := 14
    verbatim := "(b) if he has taken a loan from the Society which is re-payable by instalments and the amount of three or more instalments has been outstanding for six months or more form the date on which the amount of the last instalment became payable and has not been re-paid up to the day immediately preceding the date of the election. | (2) A member shall not transfer any share held by him or his interest in the capital or property of any of any society or any part thereof unless. (a) he has held such share or interest for not less than one year; and (b) the transfer or charge is made to the society or to a member of the society or to a person whose application for membership has been accepted by the society." }

/-- s. 18(1): strictly one vote per member; chairman gets one casting vote only on equality. -/
def scMemberVotes (isChairman isEqualityOfVotes : Bool) : Nat :=
  if isChairman && isEqualityOfVotes then 2 else 1

/-- **s. 18(1) single vote & equality tie-break:** every non-chairman member has exactly
1 vote (regardless of equality), the chairman has 1 vote absent a tie and 2 votes (ordinary +
casting) on a tie, and adding 1 casting vote to any tied tally `n` strictly exceeds `n`
(`n < n + 1`). -/
theorem sc_s18_one_vote_and_casting_tiebreak (eq : Bool) (n : Nat) :
    scMemberVotes false eq = 1 ∧
    scMemberVotes true false = 1 ∧
    scMemberVotes true true = 2 ∧
    n < n + 1 :=
  ⟨rfl, rfl, rfl, Nat.lt_succ_self n⟩

/-- s. 18A: election disqualification (when notified for the society) on a loan unpaid for
≥ 6 months OR ≥ 3 instalments unpaid for ≥ 6 months up to the day before election. -/
def scElectionDisqualified (s18AApplied repaidBeforeElection : Bool)
    (loanOverdueMonths overdueInstalments lastInstalmentOverdueMonths : Nat) : Bool :=
  s18AApplied && (!repaidBeforeElection) &&
  (decide (6 ≤ loanOverdueMonths) ||
   (decide (3 ≤ overdueInstalments) && decide (6 ≤ lastInstalmentOverdueMonths)))

/-- s. 19(2): minimum 1-year holding period plus eligible transferee for share transfer. -/
def scShareTransferPermitted (yearsHeld : Nat) (eligibleTransferee : Bool) : Bool :=
  decide (1 ≤ yearsHeld) && eligibleTransferee

def sc28_29Text : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Sections 28 and 29"
    pdfFile := sindCoopPdf
    pdfPage := 17
    verbatim := "28. Liability of past member. The liability of a past member for the debts of a society as they existed at the time when he ceased to be a member, shall continue for a period of two years from the date of his ceasing to be a member. 29. Liability of the estates of deceased members. The estate of a deceased member shall be liable for a period of one year from the date of his decease for the debts of a society as they existed at the time of his death." }

/-- ss. 28–29: past member liability persists for 2 years; deceased member's estate for 1 year. -/
def scPastMemberLiable (ceaseYear claimYear : Nat) : Bool :=
  withinWindow ceaseYear claimYear 2

def scDeceasedEstateLiable (deathYear claimYear : Nat) : Bool :=
  withinWindow deathYear claimYear 1

theorem sc_s18A_s19_s28_s29_boundaries (y : Nat) :
    scElectionDisqualified true false 6 0 0 = true ∧
    scElectionDisqualified true false 5 0 0 = false ∧
    scElectionDisqualified true false 0 3 6 = true ∧
    scElectionDisqualified true false 0 2 6 = false ∧
    scElectionDisqualified true true 12 5 12 = false ∧
    scShareTransferPermitted 1 true = true ∧
    scShareTransferPermitted 0 true = false ∧
    scPastMemberLiable y (y + 2) = true ∧
    scPastMemberLiable y (y + 3) = false ∧
    scDeceasedEstateLiable y (y + 1) = true ∧
    scDeceasedEstateLiable y (y + 2) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   (withinWindow_boundary y 2).1, (withinWindow_boundary y 2).2,
   (withinWindow_boundary y 1).1, (withinWindow_boundary y 1).2⟩

def sc38_39_40Text : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Sections 38, 39(2) and 40(b)"
    pdfFile := sindCoopPdf
    pdfPage := 21
    verbatim := "38. Restrictions on dividend. No society shall pay a dividend to its members at a rate exceeding 10 percent. 39. Reserve fund. (1) Every society which does or can derive a profit from its transactions shall maintain a reserve fund. (2) In the case of a Resource or Producers’ society at least 1/4th of the net profits of the society each year shall be carried to the reserve fund and in the case of any other society at least 1/10th of the net profits of the society each year shall be carried to the reserve fund | (b) in the case of a Resource society on a basis of unlimited liability in which the members hold shares, no such distribution of profits shall be made until 10 years from the date of registration of the society have elapsed." }

def sc42PreambleText : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Section 42 preamble"
    pdfFile := sindCoopPdf
    pdfPage := 21
    verbatim := "42. Contribution to charitable purpose. With the approval of the Registrar and after the payments prescribed by sub-section (2) of section 39 have been made to the reserve fund, any society may___" }

def sc42Text : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Section 42"
    pdfFile := sindCoopPdf
    pdfPage := 22
    verbatim := "set aside a sum not exceeding 20 percent of its net profits, and utilize from time to time the whole of such sum in contributing to any public or co-operative purpose, or to a charitable purpose as defined in section 2 of the Charitable Endowments Act, 1890." }

inductive ScSocietyClass where
  | resource
  | producers
  | consumers
  | housing
  | general
  deriving DecidableEq, Repr

/-- s. 38: maximum dividend rate is 10%. -/
def scMaxDividendPct : Nat := 10

def scDividendRateLawful (ratePct : Nat) : Bool :=
  decide (ratePct ≤ scMaxDividendPct)

/-- s. 39(2): minimum reserve-fund denominator is 4 (`1/4`) for Resource/Producers' societies
and 10 (`1/10`) for Consumers', Housing, and General societies. -/
def scReserveDen : ScSocietyClass → Nat
  | .resource => 4
  | .producers => 4
  | .consumers => 10
  | .housing => 10
  | .general => 10

def scReserveAllocationSufficient (cls : ScSocietyClass) (netProfits reserveAmt : Nat) : Bool :=
  fractionMet 1 (scReserveDen cls) netProfits reserveAmt

/-- s. 40(b): an unlimited-liability Resource society with shares cannot distribute profits
until 10 years from registration have elapsed. -/
def scUnlimitedResourceShareDistAllowed (regYear distYear : Nat) : Bool :=
  afterWaitingPeriod regYear distYear 10

/-- s. 42: with Registrar's approval and after s. 39(2) reserve allocation, charity / public /
co-operative contribution is capped at 20% (`1/5`) of net profits. -/
def scCharityLawful (cls : ScSocietyClass) (registrarApproved : Bool)
    (netProfits reserveAmt charityAmt : Nat) : Bool :=
  registrarApproved &&
  scReserveAllocationSufficient cls netProfits reserveAmt &&
  fractionCapped 1 5 netProfits charityAmt

/-- **s. 39(2) hierarchy:** meeting the Resource/Producers' `1/4` reserve floor automatically
meets the `1/10` floor of any other society class. -/
theorem sc_s39_quarter_implies_tenth {netProfits reserveAmt : Nat}
    (h : scReserveAllocationSufficient .resource netProfits reserveAmt = true)
    (cls : ScSocietyClass) :
    scReserveAllocationSufficient cls netProfits reserveAmt = true := by
  have hpos : 0 < netProfits := of_decide_eq_true (z_and_left (z_and_left h))
  have hle : reserveAmt ≤ netProfits := of_decide_eq_true (z_and_right (z_and_left h))
  have h4 : 1 * netProfits ≤ 4 * reserveAmt := of_decide_eq_true (z_and_right h)
  have h10 : 1 * netProfits ≤ 10 * reserveAmt :=
    Nat.le_trans h4 (Nat.mul_le_mul_right reserveAmt (by decide +kernel))
  cases cls with
  | resource => exact h
  | producers => exact h
  | consumers =>
    exact z_and_intro (z_and_intro (decide_eq_true hpos) (decide_eq_true hle)) (decide_eq_true h10)
  | housing =>
    exact z_and_intro (z_and_intro (decide_eq_true hpos) (decide_eq_true hle)) (decide_eq_true h10)
  | general =>
    exact z_and_intro (z_and_intro (decide_eq_true hpos) (decide_eq_true hle)) (decide_eq_true h10)

/-- **ss. 39(2) & 42 exact feasibility:** for any positive profit unit `p > 0` with net
profits `20 * p`, allocating `5 * p` (the 1/4 reserve floor) and `4 * p` (the 20% = 1/5 charity
cap) satisfies both `scReserveAllocationSufficient .resource` and `scCharityLawful .resource
true`, while `5 * p + 4 * p + 11 * p = 20 * p` leaves `11 * p` (`55%`) of net profits. -/
theorem sc_s39_s42_combined_fraction {p : Nat} (hp : 0 < p) :
    5 * p + 4 * p + 11 * p = 20 * p ∧
    scReserveAllocationSufficient .resource (20 * p) (5 * p) = true ∧
    scCharityLawful .resource true (20 * p) (5 * p) (4 * p) = true := by
  have hsum : 5 * p + 4 * p + 11 * p = 20 * p := by
    rw [← Statutes.z_add_mul, ← Statutes.z_add_mul]
  have hpos : 0 < 20 * p := by
    have h1 : 20 * 0 < 20 * p := z_mul_lt_mul_left (by decide +kernel : 0 < 20) hp
    simpa only [Nat.mul_zero] using h1
  have h5le20 : 5 * p ≤ 20 * p := Nat.mul_le_mul_right p (by decide +kernel)
  have h1eq : 1 * (20 * p) ≤ 4 * (5 * p) := by
    rw [Nat.one_mul, ← Statutes.z_mul_assoc]
    exact Nat.le_refl (20 * p)
  have hres : scReserveAllocationSufficient .resource (20 * p) (5 * p) = true :=
    z_and_intro (z_and_intro (decide_eq_true hpos) (decide_eq_true h5le20)) (decide_eq_true h1eq)
  have hcap : (4 * p) * 5 ≤ 1 * (20 * p) := by
    rw [Nat.one_mul, Nat.mul_comm (4 * p) 5, ← Statutes.z_mul_assoc]
    exact Nat.le_refl (20 * p)
  have hchar : scCharityLawful .resource true (20 * p) (5 * p) (4 * p) = true := by
    unfold scCharityLawful fractionCapped
    exact z_and_intro (z_and_intro rfl hres)
      (z_and_intro (decide_eq_true hpos) (decide_eq_true hcap))
  exact ⟨hsum, hres, hchar⟩

theorem sc_s38_s42_boundaries (y : Nat) :
    scDividendRateLawful 10 = true ∧ scDividendRateLawful 11 = false ∧
    scReserveAllocationSufficient .resource 100 25 = true ∧
    scReserveAllocationSufficient .resource 100 24 = false ∧
    scReserveAllocationSufficient .housing 100 10 = true ∧
    scReserveAllocationSufficient .housing 100 9 = false ∧
    scUnlimitedResourceShareDistAllowed y (y + 10) = true ∧
    scUnlimitedResourceShareDistAllowed y (y + 9) = false ∧
    scCharityLawful .resource true 100 25 20 = true ∧
    scCharityLawful .resource true 100 25 21 = false ∧
    scCharityLawful .resource false 100 25 10 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   (afterWaitingPeriod_boundary y 10 (by decide +kernel)).1,
   (afterWaitingPeriod_boundary y 10 (by decide +kernel)).2,
   rfl, rfl, rfl⟩

def sc54Text : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Section 54 proviso"
    pdfFile := sindCoopPdf
    pdfPage := 28
    verbatim := "If no such suit is instituted within six months of the Registrar’s order suspending proceedings the Registrar shall take action as laid down in paragraph I of this section." }

def sc56Text : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Section 56"
    pdfFile := sindCoopPdf
    pdfPage := 30
    verbatim := "56. Appeal against award of arbitrator.___ Any party aggrieved by any decision of the | or an order passed under section 55 by the Registrar’s nominee or arbitrators may within one month of the date of the award or order appeal to the Registrar" }

def sc64Text : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Section 64"
    pdfFile := sindCoopPdf
    pdfPage := 38
    verbatim := "64. Appeals.- An appeal against an order or decision of or sanctioned by the Registrar under section 10, 16, 45, 47, 50, 50A, 54 or sub-section (3) of section 54A may be made by any party aggrieved or affected by the order or decision to the Provincial Government within two months of the date of the communication of the order." }

def sc70Text : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Section 70"
    pdfFile := sindCoopPdf
    pdfPage := 40
    verbatim := "70. Notice necessary in suits.__ No suit shall be instituted against a society or any of its officers in respect of any act touching the business of the society until the expiration of two months next after notice in writing has been delivered to the Registrar, or left at his office" }

/-- ss. 54 proviso, 56, 64, 70: 6-month suspended-arbitration suit clock, 1-month appeal to
Registrar, 2-month appeal to Provincial Government, and 2-month pre-suit notice. -/
def scSuspendedSuitTimely (suspendMonth suitMonth : Nat) : Bool :=
  withinWindow suspendMonth suitMonth 6

def scAppealToRegistrarTimely (awardMonth appealMonth : Nat) : Bool :=
  withinWindow awardMonth appealMonth 1

def scAppealToGovtTimely (commMonth appealMonth : Nat) : Bool :=
  withinWindow commMonth appealMonth 2

def scSuitNoticeElapsed (noticeMonth suitMonth : Nat) : Bool :=
  afterWaitingPeriod noticeMonth suitMonth 2

theorem sc_arbitration_appeal_notice_clocks (m : Nat) :
    scSuspendedSuitTimely m (m + 6) = true ∧ scSuspendedSuitTimely m (m + 7) = false ∧
    scAppealToRegistrarTimely m (m + 1) = true ∧ scAppealToRegistrarTimely m (m + 2) = false ∧
    scAppealToGovtTimely m (m + 2) = true ∧ scAppealToGovtTimely m (m + 3) = false ∧
    scSuitNoticeElapsed m (m + 2) = true ∧ scSuitNoticeElapsed m (m + 1) = false :=
  ⟨(withinWindow_boundary m 6).1, (withinWindow_boundary m 6).2,
   (withinWindow_boundary m 1).1, (withinWindow_boundary m 1).2,
   (withinWindow_boundary m 2).1, (withinWindow_boundary m 2).2,
   (afterWaitingPeriod_boundary m 2 (by decide +kernel)).1,
   (afterWaitingPeriod_boundary m 2 (by decide +kernel)).2⟩

def sc60_61_61AText : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Sections 60(a), 61 and 61A (ICT-only amendments via Act XXVIII of 2020)"
    pdfFile := sindCoopPdf
    pdfPage := 37
    verbatim := "a society with a working capital of Rs. 50,000 or more or an officer or member thereof fails without any reasonable excuse | 61. Penalty for Offences not otherwise provided for.- Every society, officer or member of a society or other person guilty of an offence under this Act for which no penalty is expressly provided herein shall be liable to a fine not exceeding one million rupees. | 61A. Penalty for offences committed under clause (e) of section 60.- Any member, employee, director, officer or secretary of the society found guilty under clause (e) of section 60 shall be punishable with an imprisonment for a term not less than three years and not exceeding five years or with a fine upto two million rupees or with both and, if any society is found guilty under the said clause (e) of section 60 shall be liable to a fine up to a maximum of one-fourth of its working capital or to a fine not exceeding ten million rupees." }

def sc62Text : StatutoryText :=
  { act := "Sind Co-operative Societies Act, 1925 (Sind Act VII of 1925)"
    citation := "Section 62(2)"
    pdfFile := sindCoopPdf
    pdfPage := 38
    verbatim := "(2) Whoever contravenes the provisions of this section shall be punishable with fine which may extend to fifty rupees and in the case of a continuing offence with further fine of five rupees for each day on which the offence is continued after conviction therefor." }

/-- s. 60(a): Rs. 50,000 working-capital threshold for strict default offence. -/
def scS60aWorkingCapitalFloorRs : Nat := 50000

/-- s. 61 (ICT via Act XXVIII of 2020): residuary offence fine ≤ Rs. 1,000,000. -/
def scS61IctBand : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 1000000, mode := .fineOnly }

/-- s. 61A (ICT via Act XXVIII of 2020): natural person 36–60 months (3–5 years) OR fine
≤ Rs. 2,000,000 OR both; society fine ≤ 1/4 of working capital OR ≤ Rs. 10,000,000. -/
def scS61AIctNaturalPersonBand : SentenceBand :=
  { minMonths := 36, maxMonths := 60, minFineRs := 0, maxFineRs := some 2000000,
    mode := .eitherOrBoth }

def scS61AIctSocietyFineLawful (workingCapitalRs fineRs : Nat) : Bool :=
  decide (0 < fineRs) &&
  (decide (4 * fineRs ≤ workingCapitalRs) || decide (fineRs ≤ 10000000))

/-- s. 62(2): unauthorized use of "co-operative": fine ≤ Rs. 50 + Rs. 5/day continuing. -/
def scS62FineLawful (baseFine contFine contDays : Nat) : Bool :=
  continuingFineLawful 50 5 baseFine contFine contDays

theorem sc_penalties_boundaries :
    sentenceLawful scS61IctBand 0 1000000 = true ∧
    sentenceLawful scS61IctBand 0 1000001 = false ∧
    sentenceLawful scS61AIctNaturalPersonBand 36 0 = true ∧
    sentenceLawful scS61AIctNaturalPersonBand 35 0 = false ∧
    sentenceLawful scS61AIctNaturalPersonBand 60 2000000 = true ∧
    sentenceLawful scS61AIctNaturalPersonBand 61 0 = false ∧
    scS61AIctSocietyFineLawful 80000000 20000000 = true ∧
    scS61AIctSocietyFineLawful 80000000 20000001 = false ∧
    scS61AIctSocietyFineLawful 400000 10000000 = true ∧
    scS61AIctSocietyFineLawful 400000 10000001 = false ∧
    scS62FineLawful 50 25 5 = true ∧
    scS62FineLawful 51 0 0 = false ∧
    scS62FineLawful 50 26 5 = false := by
  decide +kernel

/-! ## 4. Karachi Rent Restriction Act, 1953 (VIII of 1953)

Territorial & repeal note: Extends to the Karachi Division (s. 1(2), PDF p. 3). Footnote 1 on
PDF p. 3 records that the Act was repealed in its application to areas other than Cantonment
areas by West Pakistan Ordinance No. 38 of 1962, s. 3(1) (w.e.f. 1 July 1963). -/

def krra2_2cText : StatutoryText :=
  { act := "Karachi Rent Restriction Act, 1953 (VIII of 1953)"
    citation := "Section 2(2)(c)"
    pdfFile := krraPdf
    pdfPage := 4
    verbatim := "in relation to all premises, residential or otherwise, constructed after the 15th day of August 1947, such rent as shall secure to the landlord a net return of six per centum and in the case of premises first let on or after the twentieth of October, 1959, eight per centum per annum on the total cost, after deducting the taxes, insurance premium for insurance against fire and earthquake but not otherwise and an amount equal to one and a half per centum per annum of the total cost by way or expenses for maintenance and repairs. The total cost shall include the value of the land and the cost of the construction of the premises;" }

def krra2_4Text : StatutoryText :=
  { act := "Karachi Rent Restriction Act, 1953 (VIII of 1953)"
    citation := "Section 2(4)(a)–(c)"
    pdfFile := krraPdf
    pdfPage := 5
    verbatim := "twenty-five per centum of the rent of the premises let on the first day of December 1941 | an amount not exceeding seven and a half per centum, or in the case of any addition, improvement or alteration, made on or after the twentieth day of October, 1959, eight per centum of the cost of any addition, improvement or alteration | does not exceed fifty rupees per month, or where the premises are used for accommodating a school, a hospital dispensary, library, maternity home, nursing home, or such charitable or public institution as may be notified in this behalf by the Federal Government in the Official Gazette, ten per cent of the rent payable in each such case and in all other cases, fifty percent of such rent, and | an amount not exceeding seven and a half per cent, or in the case of any addition made after the 20th day of October, 1959, eight per centum of the cost of any addition, improvement or alteration | in a case to which clause 2 (c) applies, an amount which would secure to the landlord a net return of six per centum, or in the case of any addition improvement or alteration made on or after the 20th day of October, 1959, eight per centum per annum on the cost of any addition, improvement or alteration" }

/-- s. 2(4)(a)–(b): permitted percentage increase on base rent (in half-percents = units of
`1/200`, so 25% = 50, 10% = 20, 50% = 100) for pre-15 Aug 1947 premises. -/
def krraBaseRentIncreaseHalfPct (isResidential isCharitableOrPublic : Bool)
    (baseRentMonthlyRs : Nat) : Nat :=
  if isResidential then 50
  else if decide (baseRentMonthlyRs ≤ 50) || isCharitableOrPublic then 20
  else 100

/-- s. 2(4)(a)(ii), (b)(ii): improvement allowance cap in half-percents (`15/200 = 7.5%`,
`16/200 = 8%` for post-20 Oct 1959 additions). Note two drafting contrasts in s. 2(4):
(1) clauses (a)(ii) & (c) say `"on or after"` 20 Oct 1959 whereas (b)(ii) says `"after"`
20 Oct 1959; (2) clause (c) expressly specifies `"per annum"` (`6%`/`8%` per annum net return
on improvement cost), whereas clauses (a)(ii) & (b)(ii) state `7.5%`/`8%` of improvement cost
without writing `"per annum"`. -/
def krraImprovementCapHalfPct (qualifiesForPost1959Rate : Bool) : Nat :=
  if qualifiesForPost1959Rate then 16 else 15

/-- s. 2(4)(a)–(b): exact cross-multiplied test that `proposedIncrease` does not exceed the
statutory permitted increase (`baseRent * baseHalfPct + improvCost * improvHalfPct` divided by
200): `200 * proposedIncrease ≤ baseRent * baseHalfPct + improvCost * improvHalfPct`.
Period-unit assumption: because `krraBaseRentIncreaseHalfPct` tests `baseRentRs ≤ 50` against
s. 2(4)(b)(i)'s `"fifty rupees per month"` threshold, this single-period formula keeps
`baseRentRs` and `proposedIncreaseRs` on a monthly basis and applies s. 2(4)(a)(ii)/(b)(ii)'s
literal `7.5%`/`8%` directly to `improvCostRs` without a `/12` annualization divisor (unlike
s. 2(4)(c), which expressly states `"per annum"`); if clauses (a)(ii)/(b)(ii) are construed as
annual allowances on capital cost, `improvCostRs` must be entered on a matching monthly-equivalent
basis (or all figures scaled to a common annual unit while retaining the Rs. 50/month test). -/
def krraPre1947PermittedIncreaseLawful
    (isResidential isCharitableOrPublic qualifiesPost1959 : Bool)
    (baseRentRs improvCostRs proposedIncreaseRs : Nat) : Bool :=
  decide (200 * proposedIncreaseRs ≤
    baseRentRs * krraBaseRentIncreaseHalfPct isResidential isCharitableOrPublic baseRentRs +
    improvCostRs * krraImprovementCapHalfPct qualifiesPost1959)

/-- s. 2(2)(c): post-15 Aug 1947 annual fair-rent ceiling in `1/200`-rupee units:
net return (`6% = 12/200`, or `8% = 16/200` if first let on/after 20 Oct 1959) + maintenance
& repairs (`1.5% = 3/200`) on `totalCostRs` (= land + construction), plus annual taxes and
fire/earthquake insurance premium (`200 * (taxes + fireEqIns)`). -/
def krraPost1947ReturnPlusRepairsHalfPct (firstLetOnOrAfterOct20_1959 : Bool) : Nat :=
  if firstLetOnOrAfterOct20_1959 then 19 else 15

def krraPost1947FairRentLawful (firstLetOnOrAfterOct20_1959 : Bool)
    (totalCostRs taxesRs fireEqInsRs annualRentRs : Nat) : Bool :=
  decide (200 * annualRentRs ≤
    totalCostRs * krraPost1947ReturnPlusRepairsHalfPct firstLetOnOrAfterOct20_1959 +
    200 * (taxesRs + fireEqInsRs))

/-- **s. 2(2)(c) post-1959 uplift:** premises first let on or after 20 Oct 1959 receive an
exact +2% (`+4/200`) higher net return than earlier post-1947 premises (`19 = 15 + 4`). -/
theorem krra_post1947_1959_uplift :
    krraPost1947ReturnPlusRepairsHalfPct true =
      krraPost1947ReturnPlusRepairsHalfPct false + 4 ∧
    krraImprovementCapHalfPct true = krraImprovementCapHalfPct false + 1 := by
  decide +kernel

theorem krra_s2_fair_rent_boundaries :
    krraPre1947PermittedIncreaseLawful true false false 100 200 40 = true ∧
    krraPre1947PermittedIncreaseLawful true false false 100 200 41 = false ∧
    krraPre1947PermittedIncreaseLawful true false true 100 200 41 = true ∧
    krraPre1947PermittedIncreaseLawful false false false 50 0 5 = true ∧
    krraPre1947PermittedIncreaseLawful false false false 50 0 6 = false ∧
    krraPre1947PermittedIncreaseLawful false false false 52 0 26 = true ∧
    krraPre1947PermittedIncreaseLawful false false false 52 0 27 = false ∧
    krraPre1947PermittedIncreaseLawful false true false 200 0 20 = true ∧
    krraPre1947PermittedIncreaseLawful false true false 200 0 21 = false ∧
    krraPost1947FairRentLawful false 20000 500 200 2200 = true ∧
    krraPost1947FairRentLawful false 20000 500 200 2201 = false ∧
    krraPost1947FairRentLawful true 20000 500 200 2600 = true ∧
    krraPost1947FairRentLawful true 20000 500 200 2601 = false := by
  decide +kernel

def krra4Text : StatutoryText :=
  { act := "Karachi Rent Restriction Act, 1953 (VIII of 1953)"
    citation := "Section 4 provisos"
    pdfFile := krraPdf
    pdfPage := 6
    verbatim := "for determining the fair rent after the lapse of a period of four months next after the date on which the premises are first occupied: Provided further that the foregoing proviso shall not have effect until the expiry of a period of four months from the commencement of this Act." }

/-- s. 4 provisos: fair-rent fixation is barred only after the lapse of 4 months from first
occupation (so applications filed *before* first occupation, `appMonth < firstOccMonth`, are
permitted), and that bar has no effect until 4 months after commencement of the Act (for actions
on or after commencement). -/
def krraFairRentFixationTimely (commenceMonth firstOccMonth appMonth : Nat) : Bool :=
  decide (commenceMonth ≤ appMonth) &&
  (decide (appMonth ≤ firstOccMonth + 4) || decide (appMonth ≤ commenceMonth + 4))

def krra6Text : StatutoryText :=
  { act := "Karachi Rent Restriction Act, 1953 (VIII of 1953)"
    citation := "Section 6"
    pdfFile := krraPdf
    pdfPage := 7
    verbatim := "6. Repairs by tenant. ___A tenant may, after notice to the landlord, make necessary repairs or repairs usually made to premises in the locality and deduct the cost thereof from the rent: Provided that___ (a) such cost shall riot exceed one and a half per centum of the total cost of construction within the meaning of clause (c) of subsection (2) of section 2, and (b) the previous permission of the Controller shall be obtained to the making of the repairs." }

/-- s. 6: tenant's repair deduction requires notice, prior Controller permission, and cost
`≤ 1.5%` (`3/200`) of total cost of construction (PDF prints OCR `"riot"` for `"not"`). -/
def krraTenantRepairDeductionLawful (noticeGiven controllerPermitted : Bool)
    (constructionCostRs repairCostRs : Nat) : Bool :=
  noticeGiven && controllerPermitted &&
  fractionCapped 3 200 constructionCostRs repairCostRs

def krra8CapText : StatutoryText :=
  { act := "Karachi Rent Restriction Act, 1953 (VIII of 1953)"
    citation := "Section 8"
    pdfFile := krraPdf
    pdfPage := 7
    verbatim := "8. Increase of rent on account of payment of rates excepted. ___Where the landlord pays any municipal rates, cesses or taxes in respect of any premises, an increase of the rent thereof shall not be deemed to be an increase for the purposes of this Act and the landlord shall be entitled to the amount thereof in addition to the fair rent if such amount does not exceed any increase in the amount for the time being payable by the landlord in respect of such rates, cesses or taxes over the amount paid" }

def krra8Text : StatutoryText :=
  { act := "Karachi Rent Restriction Act, 1953 (VIII of 1953)"
    citation := "Section 8 proviso"
    pdfFile := krraPdf
    pdfPage := 8
    verbatim := "Provided that no such sum in excess of the fair rent shall be payable until the expiry of four clear weeks after the landlord has served on the tenant a notice in writing of his intention to increase the rent, accompanied by a statement showing particulars of the increased amount charged in respect of such rates, cesses or taxes." }

/-- s. 8 & proviso: municipal rates/cesses/taxes pass-through cannot exceed the actual tax
increase (`newTaxRs - baseTaxRs`) and becomes payable only after the expiry of four clear weeks
(28 clear intervening days, excluding both the day of service and the day of payment, so earliest
payable day is `serviceDay + 29`, i.e., `serviceDay + 28 < payDay`) following written notice
accompanied by particulars. -/
def krraRateIncreasePayable (statementAccompanied : Bool)
    (baseTaxRs newTaxRs passThroughRs serviceDay payDay : Nat) : Bool :=
  statementAccompanied &&
  decide (passThroughRs ≤ newTaxRs - baseTaxRs) &&
  decide (serviceDay + 28 < payDay)

theorem krra_s4_s6_s8_boundaries (d : Nat) :
    krraFairRentFixationTimely 0 10 8 = true ∧
    krraFairRentFixationTimely 0 10 14 = true ∧
    krraFairRentFixationTimely 0 10 15 = false ∧
    krraFairRentFixationTimely 10 0 14 = true ∧
    krraFairRentFixationTimely 10 0 15 = false ∧
    krraTenantRepairDeductionLawful true true 10000 150 = true ∧
    krraTenantRepairDeductionLawful true true 10000 151 = false ∧
    krraTenantRepairDeductionLawful true false 10000 100 = false ∧
    krraTenantRepairDeductionLawful true true 0 0 = false ∧
    krraRateIncreasePayable true 100 180 80 d (d + 29) = true ∧
    krraRateIncreasePayable true 100 180 81 d (d + 29) = false ∧
    krraRateIncreasePayable true 100 180 80 d (d + 28) = false ∧
    krraRateIncreasePayable false 100 180 80 d (d + 29) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   decide_eq_true (Nat.lt_succ_self (d + 28)),
   rfl,
   decide_eq_false (Nat.lt_irrefl (d + 28)), rfl⟩

def krra9_10aText : StatutoryText :=
  { act := "Karachi Rent Restriction Act, 1953 (VIII of 1953)"
    citation := "Sections 9(4) and 10(2)(a)"
    pdfFile := krraPdf
    pdfPage := 8
    verbatim := "(4) Any landlord, tenant, occupant or any person acting on their behalf who receives directly or through an agent any fine, premium, Pagri or Mithai or other like sum in addition to rent in contravention of sub-section (1) shall be punishable with imprisonment for a term which may extend to six months or with fine or with both. | the tenant has not paid or tendered rent due buy him in respect of the premises, within fifteen days after the expiry of the time fixed in the agreement of tenancy with his landlord, or in the a sence of any such agreement, within thirty days of the date on which the rent became payable; or" }

def krra10ef_3Text : StatutoryText :=
  { act := "Karachi Rent Restriction Act, 1953 (VIII of 1953)"
    citation := "Section 10(2)(e), first proviso, and (3)"
    pdfFile := krraPdf
    pdfPage := 9
    verbatim := "(e) the tenant has ceased to occupy the premises for a continuous period of four months without reasonable cause; or | Provided that the Controller may give the tenant a reasonable time for putting the landlord in possession of the premises and may extend such time so as not to exceed four months in the aggregate: | if the erection or reconstruction of the building is not commenced or the premises are not occupied by the landlord or the other person aforesaid within fifteen days of the vacation of the premises by the original tenant, or having been so occupied are re-let within two months of the said date to any person other than the original tenant, the Controller may, on the application of the original tenant made within three months of his vacating the premises, direct the landlord to place the original tenant in possession of the premises" }

def krra10_6Text : StatutoryText :=
  { act := "Karachi Rent Restriction Act, 1953 (VIII of 1953)"
    citation := "Section 10(6)"
    pdfFile := krraPdf
    pdfPage := 10
    verbatim := "before the fifth day of each month the monthly rent due from him." }

/-- s. 10(2)(a): tenant rent-default grace period is 15 days where a tenancy agreement fixes
the time for payment, and 30 days in the absence of such an agreement. -/
def krraDefaultGraceDays (hasWrittenTimeAgreement : Bool) : Nat :=
  if hasWrittenTimeAgreement then 15 else 30

def krraRentPaymentInGrace (hasAgreement : Bool) (dueDay payDay : Nat) : Bool :=
  withinWindow dueDay payDay (krraDefaultGraceDays hasAgreement)

/-- s. 10(2)(e) & first proviso: 4-month continuous non-occupancy without reasonable cause
ground; Controller's aggregate vacate time ceiling is 4 months. -/
def krraNonOccupancyEvictionGround (continuousNonOccMonths : Nat)
    (hasReasonableCause : Bool) : Bool :=
  (!hasReasonableCause) && decide (4 ≤ continuousNonOccMonths)

def krraVacateExtensionLawful (aggregateMonths : Nat) : Bool :=
  decide (aggregateMonths ≤ 4)

/-- s. 10(3): post-eviction breach occurs if landlord fails to occupy/commence within 15 days
of vacation OR re-lets to a third party within 2 months of vacation; original tenant must
apply for restoration within 3 months of vacating. -/
def krraLandlordOccupationTimely (vacateDay occupyOrStartDay : Nat) : Bool :=
  withinWindow vacateDay occupyOrStartDay 15

def krraRelettingBarred (vacateMonth reletMonth : Nat) : Bool :=
  withinWindow vacateMonth reletMonth 2

def krraTenantRestorationTimely (vacateMonth appMonth : Nat) : Bool :=
  withinWindow vacateMonth appMonth 3

/-- s. 10(6): pendente lite monthly rent deposit is due strictly before the 5th day of each
month (`1 ≤ dayOfMonth < 5`). -/
def krraPendenteLiteDepositTimely (dayOfMonth : Nat) : Bool :=
  decide (1 ≤ dayOfMonth) && decide (dayOfMonth < 5)

/-- **s. 10(2)(a) grace-period doubling:** absence of an agreed payment date doubles the
tenant's grace period from 15 to 30 days. -/
theorem krra_s10_grace_doubling :
    krraDefaultGraceDays false = 2 * krraDefaultGraceDays true := rfl

theorem krra_s10_boundaries (d m : Nat) :
    krraRentPaymentInGrace true d (d + 15) = true ∧
    krraRentPaymentInGrace true d (d + 16) = false ∧
    krraRentPaymentInGrace false d (d + 30) = true ∧
    krraRentPaymentInGrace false d (d + 31) = false ∧
    krraNonOccupancyEvictionGround 4 false = true ∧
    krraNonOccupancyEvictionGround 3 false = false ∧
    krraNonOccupancyEvictionGround 6 true = false ∧
    krraVacateExtensionLawful 4 = true ∧ krraVacateExtensionLawful 5 = false ∧
    krraLandlordOccupationTimely d (d + 15) = true ∧
    krraLandlordOccupationTimely d (d + 16) = false ∧
    krraRelettingBarred m (m + 2) = true ∧ krraRelettingBarred m (m + 3) = false ∧
    krraTenantRestorationTimely m (m + 3) = true ∧ krraTenantRestorationTimely m (m + 4) = false ∧
    krraPendenteLiteDepositTimely 4 = true ∧ krraPendenteLiteDepositTimely 5 = false ∧
    krraPendenteLiteDepositTimely 0 = false :=
  ⟨(withinWindow_boundary d 15).1, (withinWindow_boundary d 15).2,
   (withinWindow_boundary d 30).1, (withinWindow_boundary d 30).2,
   rfl, rfl, rfl, rfl, rfl,
   (withinWindow_boundary d 15).1, (withinWindow_boundary d 15).2,
   (withinWindow_boundary m 2).1, (withinWindow_boundary m 2).2,
   (withinWindow_boundary m 3).1, (withinWindow_boundary m 3).2,
   rfl, rfl, rfl⟩

def krra13_15Text : StatutoryText :=
  { act := "Karachi Rent Restriction Act, 1953 (VIII of 1953)"
    citation := "Sections 13 and 15(1)"
    pdfFile := krraPdf
    pdfPage := 11
    verbatim := "13. Punishment for contravention of the provisions of section 11. ___Whoever contravenes the provisions of sub-section (1) of section 11 shall, on conviction, be punished with imprisonment which may extend to six months, or with fine, or with both. | 15. Appeals and revision. ___(1) Any party, aggrieved by an order passed by a Controller may, within thirty days from the date of such order, prefer an appeal in writing to the District Judge, Karachi, or such other judicial officer as may be empowered by the Provincial Government to hear such appeals." }

def krra23Text : StatutoryText :=
  { act := "Karachi Rent Restriction Act, 1953 (VIII of 1953)"
    citation := "Section 23"
    pdfFile := krraPdf
    pdfPage := 12
    verbatim := "23. Cognizance of offence. ___No Court shall take cognizance of an offence under this Act except with the previous sanction in writing of the Controller." }

/-- ss. 9(4) & 13: Pagri/Mithai and easement-disturbance penalties share the same 6-month /
uncapped-fine / both sentence band; s. 23 requires prior written sanction of the Controller;
s. 15(1) sets a 30-day appeal clock to the District Judge, Karachi. -/
def krraOffenceBand : SentenceBand :=
  { minMonths := 0, maxMonths := 6, minFineRs := 0, maxFineRs := none, mode := .eitherOrBoth }

def krraAppealDays : Nat := 30

def krraAppealTimely (orderDay appealDay : Nat) : Bool :=
  withinWindow orderDay appealDay krraAppealDays

def krraCognizancePermitted (hasControllerWrittenSanction : Bool) : Bool :=
  hasControllerWrittenSanction

theorem krra_s13_s15_s23_boundaries (d : Nat) :
    sentenceLawful krraOffenceBand 6 0 = true ∧
    sentenceLawful krraOffenceBand 7 0 = false ∧
    sentenceLawful krraOffenceBand 0 50000 = true ∧
    krraAppealTimely d (d + 30) = true ∧
    krraAppealTimely d (d + 31) = false ∧
    krraCognizancePermitted false = false :=
  ⟨rfl, rfl, rfl, (withinWindow_boundary d 30).1, (withinWindow_boundary d 30).2, rfl⟩

/-! ## 5. Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)

Territorial scope: Islamabad Capital Territory (s. 1(2), PDF p. 3).
*Primary-source drafting anomalies recorded:*
- s. 6(4) (PDF p. 7) prints `"direct that such licence shall be renewed for such period not
  exceeding four months …"` (missing `"not"` before `"be renewed"`), plus `"three"` for
  `"there"`.
- s. 37(2) (PDF p. 17) penalizes contravention of `"sub-section (3) of section 19"`, but s. 19
  has no sub-sections (it deems employees public servants); the substantive unlicensed-functionary
  prohibition sits at s. 10(3) (PDF p. 8).
- s. 40(1) (PDF p. 20) prints the double negative `"No offence … shall be tried by a Court not
  inferior to that of Magistrate of the First Class"`. -/

def ict3Text : StatutoryText :=
  { act := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)"
    citation := "Section 3 proviso"
    pdfFile := ictAgriPdf
    pdfPage := 5
    verbatim := "Provided that such period shall not be less than thirty days from the date of issue of the notification." }

/-- s. 3 proviso: objection period in a preliminary notification must be at least 30 days. -/
def ictNotificationObjectionPeriodValid (specifiedDays : Nat) : Bool :=
  decide (30 ≤ specifiedDays)

def ict6_1to3Text : StatutoryText :=
  { act := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)"
    citation := "Section 6(1)–(3)"
    pdfFile := ictAgriPdf
    pdfPage := 6
    verbatim := "on payment of such fee riot exceeding one thousand rupees per annum as may be prescribed:___ Provided that no fee shall be charged from a dealer who is a cooperative society registered under the Co-operative Societies Act, 1925 (Sind Act VII of 1925). | provided that this disqualification will not operate if a period of three years has elapsed since the completion of the sentence imposed on any person in respect of any such offence. (3) If any person carrying on business of a dealer in a notified market area on the date of issue of notification under section 4 fails to apply for a licence within thirty days from the date of issue of such notification, the market committee may refuse to grant him a licence unless he deposits late fee as specified below in cash with the market committee:___ (i) Up to 3 months Rs.1,000.00 (ii) Up to 6 months Rs.2,000.00" }

def ict6_3to5Text : StatutoryText :=
  { act := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)"
    citation := "Section 6(3)(iii), (4) and (5)"
    pdfFile := ictAgriPdf
    pdfPage := 7
    verbatim := "(iii) Exceeding 6 months Rs.3,000.00 (4) The market committee may, on being satisfied that three has been a breach of any of the conditions of a license by an order in writing cancel or suspend such licence and may also direct that such licence shall be renewed for such period not exceeding four months for a first breach and not exceeding nine months for a second or subsequent breach as may be specified in that order: Provided that no such order shall be passed without giving the licensee an opportunity to show cause within fifteen days from the date of issue of the show cause notice. (5) Any person aggrieved by an order passed under sub-section (4) may, at any time within one month of the passing of the order, appeal to the Extra Assistant Director of Agriculture of the district against such order. The order of the Extra Assistant Director of Agriculture passed after providing an opportunity of being heard to the appellant, if confirmed by the Director of Agriculture, shall be final." }

/-- s. 6(1): annual dealer licence fee cap is Rs. 1,000, or Rs. 0 for a registered co-op. -/
def ictMaxDealerLicenceFeeRs (isRegisteredCoop : Bool) : Nat :=
  if isRegisteredCoop then 0 else 1000

def ictDealerLicenceFeeLawful (isRegisteredCoop : Bool) (feeRs : Nat) : Bool :=
  decide (feeRs ≤ ictMaxDealerLicenceFeeRs isRegisteredCoop)

/-- s. 6(2)(d): moral-turpitude disqualification ceases once 3 years have elapsed since
completion of the sentence. -/
def ictMoralTurpitudeRehabilitated (sentenceEndYear appYear : Nat) : Bool :=
  afterWaitingPeriod sentenceEndYear appYear 3

/-- s. 6(3): cash late-application fee tiers once the 30-day grace after s. 4 notification
has expired (`delayMonths` measured after the notification, with `within30Days` capturing the
grace window): 0 if timely, Rs. 1,000 up to 3 months, Rs. 2,000 up to 6 months, Rs. 3,000
exceeding 6 months. -/
def ictDealerLateFeeRs (within30Days : Bool) (delayMonths : Nat) : Nat :=
  if within30Days then 0
  else if delayMonths ≤ 3 then 1000
  else if delayMonths ≤ 6 then 2000
  else 3000

/-- s. 6(4)–(5): non-renewal/breach period ceiling (4 months first breach, 9 months second or
subsequent breach), 15-day show-cause window, and 1-month appeal to Extra Assistant Director. -/
def ictBreachPeriodCapMonths (isFirstBreach : Bool) : Nat :=
  if isFirstBreach then 4 else 9

def ictShowCauseWindowDays : Nat := 15

def ictLicenceAppealTimely (orderMonth appealMonth : Nat) : Bool :=
  withinWindow orderMonth appealMonth 1

/-- **s. 6(3) upper bound and monotonicity:** late fees never exceed Rs. 3,000, and for any
`m₁ ≤ m₂` late fees never decrease with longer delay. -/
theorem ict_s6_late_fee_bounded (within30 : Bool) (m₁ m₂ : Nat) :
    ictDealerLateFeeRs within30 m₁ ≤ 3000 ∧
    (m₁ ≤ m₂ → ictDealerLateFeeRs within30 m₁ ≤ ictDealerLateFeeRs within30 m₂) := by
  cases within30
  · refine ⟨?_, fun hle => ?_⟩
    · change (if m₁ ≤ 3 then 1000 else if m₁ ≤ 6 then 2000 else 3000) ≤ 3000
      by_cases h3 : m₁ ≤ 3
      · rw [if_pos h3]; exact by decide +kernel
      · rw [if_neg h3]
        by_cases h6 : m₁ ≤ 6
        · rw [if_pos h6]; exact by decide +kernel
        · rw [if_neg h6]; exact Nat.le_refl 3000
    · change (if m₁ ≤ 3 then 1000 else if m₁ ≤ 6 then 2000 else 3000) ≤
             (if m₂ ≤ 3 then 1000 else if m₂ ≤ 6 then 2000 else 3000)
      by_cases h13 : m₁ ≤ 3
      · rw [if_pos h13]
        by_cases h23 : m₂ ≤ 3
        · rw [if_pos h23]; exact Nat.le_refl 1000
        · rw [if_neg h23]
          by_cases h26 : m₂ ≤ 6
          · rw [if_pos h26]; exact by decide +kernel
          · rw [if_neg h26]; exact by decide +kernel
      · rw [if_neg h13]
        have h23 : ¬ (m₂ ≤ 3) := fun h => h13 (Nat.le_trans hle h)
        rw [if_neg h23]
        by_cases h16 : m₁ ≤ 6
        · rw [if_pos h16]
          by_cases h26 : m₂ ≤ 6
          · rw [if_pos h26]; exact Nat.le_refl 2000
          · rw [if_neg h26]; exact by decide +kernel
        · rw [if_neg h16]
          have h26 : ¬ (m₂ ≤ 6) := fun h => h16 (Nat.le_trans hle h)
          rw [if_neg h26]; exact Nat.le_refl 3000
  · exact ⟨Nat.zero_le 3000, fun _ => Nat.le_refl 0⟩

theorem ict_s3_s6_boundaries (m y : Nat) :
    ictNotificationObjectionPeriodValid 30 = true ∧
    ictNotificationObjectionPeriodValid 29 = false ∧
    ictDealerLicenceFeeLawful false 1000 = true ∧
    ictDealerLicenceFeeLawful false 1001 = false ∧
    ictDealerLicenceFeeLawful true 0 = true ∧
    ictDealerLicenceFeeLawful true 1 = false ∧
    ictMoralTurpitudeRehabilitated y (y + 3) = true ∧
    ictMoralTurpitudeRehabilitated y (y + 2) = false ∧
    ictDealerLateFeeRs true 0 = 0 ∧
    ictDealerLateFeeRs false 3 = 1000 ∧
    ictDealerLateFeeRs false 4 = 2000 ∧
    ictDealerLateFeeRs false 6 = 2000 ∧
    ictDealerLateFeeRs false 7 = 3000 ∧
    ictBreachPeriodCapMonths true = 4 ∧
    ictBreachPeriodCapMonths false = 9 ∧
    ictLicenceAppealTimely m (m + 1) = true ∧
    ictLicenceAppealTimely m (m + 2) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   (afterWaitingPeriod_boundary y 3 (by decide +kernel)).1,
   (afterWaitingPeriod_boundary y 3 (by decide +kernel)).2,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   (withinWindow_boundary m 1).1, (withinWindow_boundary m 1).2⟩

def ict8aText : StatutoryText :=
  { act := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)"
    citation := "Section 8(1)–(3)"
    pdfFile := ictAgriPdf
    pdfPage := 7
    verbatim := "8. Constitution of the market committee.___ (1) A market committee shall consist of ten or seventeen members as Government may in each case determine. (2) Of these members one may be appointed by Government from amongst the employees of the Agriculture Department. | (a) if the committee is to consist of ten members, there shall be elected; (i) five members from growers of the notified market area concerned; (ii) two members from persons licensed under section 6 and one member from persons licensed under section 10 and working as a weigh man, broker or palledar in the notified market area concerned; and (iii) one member from amongst the consumers resident in the notified market area concerned who is not a dealer or a grower; (b) if the committee is to consist of seventeen ,members, there shall be elected,___ (i) nine members from growers of the notified market area concerned; and (ii) five members from persons licensed under section 6 and one member from persons licenced under section 10 and working as a weighman, broker or palledar from the notified market area concerned; and" }

def ict8bText : StatutoryText :=
  { act := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)"
    citation := "Section 8(3)(b)(iii) and (6)"
    pdfFile := ictAgriPdf
    pdfPage := 8
    verbatim := "(iii) one member amongst the consumers resident in the notified market area concerned who is not a dealer or grower; | (6) A person shall be eligible as a member of a market committee for two consecutive terms, but shall not be re-elected thereafter unless two consecutive terms have expired before such re-election." }

inductive IctCommitteeSize where
  | ten
  | seventeen
  deriving DecidableEq, Repr

structure IctSeatBreakdown where
  agriDeptOfficial : Nat
  growers          : Nat
  s6Dealers        : Nat
  s10Functionary   : Nat
  consumer         : Nat
  deriving DecidableEq, Repr

/-- s. 8(1)–(3): exact statutory composition of a full 10-member or 17-member Market Committee
including the Government-appointed Agriculture Department official (`agriDeptOfficial = 1`).
Note that s. 8(2) is permissive (`"one may be appointed by Government from amongst the
employees of the Agriculture Department"`), so if Government does not make a s. 8(2)
appointment, the elected membership is `9` (for `.ten`) or `16` (for `.seventeen`), which would
correspondingly alter fractional thresholds (`2/3` and `3/4`) if computed on actual membership
rather than the full 10/17 statutory complement. -/
def ictSeatBreakdown : IctCommitteeSize → IctSeatBreakdown
  | .ten => ⟨1, 5, 2, 1, 1⟩
  | .seventeen => ⟨1, 9, 5, 1, 1⟩

def ictTotalSeats (sz : IctCommitteeSize) : Nat :=
  let b := ictSeatBreakdown sz
  b.agriDeptOfficial + b.growers + b.s6Dealers + b.s10Functionary + b.consumer

/-- **s. 8(1)–(3) seat conservation & grower floor:** the statutory seat breakdown sums
exactly to 10 or 17, and growers hold at least half the seats (`2 * growers ≥ total`) in both
configurations. -/
theorem ict_s8_seat_conservation_and_grower_floor (sz : IctCommitteeSize) :
    (sz = .ten → ictTotalSeats sz = 10) ∧
    (sz = .seventeen → ictTotalSeats sz = 17) ∧
    ictTotalSeats sz ≤ 2 * (ictSeatBreakdown sz).growers := by
  cases sz <;> decide +kernel

/-- s. 8(6): term-limit gate — eligible if `consecutiveTermsServed < 2`, OR if at least
2 consecutive terms have expired since the previous consecutive run. -/
def ictMemberReelectionEligible (consecutiveTermsServed termsExpiredSinceLastRun : Nat) : Bool :=
  decide (consecutiveTermsServed < 2) || decide (2 ≤ termsExpiredSinceLastRun)

def ict11_13_14Text : StatutoryText :=
  { act := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)"
    citation := "Sections 11, 13 and 14"
    pdfFile := ictAgriPdf
    pdfPage := 9
    verbatim := "11. Period of office of members.___ Subject to the provisions of section 14, every member shall hold office for a period of two years, from the date of his making oath of office | Provided that a member who is not a grower shall not be eligible for election as chairman;___ Provided further a member who is nova grower shall also not be eligible for election as vicechairman of a market committee consisting of seventeen members. 14. Vote of no-confidence. ___ (1) A chairman or a vice-chairman shall vacate office if a vote of no-confidence is passed against him in the manner prescribed by two-third majority of total number of members of the market committee electing him. (2) A motion of no-confidence against a chairman or vice-chairman shall not be moved before the expiry of six months from the date of his assumption of the office and a second or subsequent motion shall not be moved except with an interval of six months between the first and second motion or any two subsequent motions. (3) A motion of no-confidence shall not be competent after the expiry of thirty days beyond every interval of six months provided under sub-section (2)" }

/-- s. 11: ordinary member tenure is 2 years from oath of office. -/
def ictMemberTenureYears : Nat := 2

/-- s. 13: Chairman must always be a grower; Vice-Chairman must also be a grower on a
17-member Market Committee (PDF prints OCR `"nova"` for `"not a"`). -/
def ictChairmanEligible (isGrower : Bool) : Bool := isGrower

def ictViceChairmanEligible (sz : IctCommitteeSize) (isGrower : Bool) : Bool :=
  match sz with
  | .ten => true
  | .seventeen => isGrower

/-- s. 14(1)–(3): no-confidence requires ≥ 2/3 of total members (evaluated here on the full
10- or 17-member statutory complement including the permissive s. 8(2) Agriculture Department
official; if that official is unappointed and total membership is 9 or 16, 2/3 would be 6/9 or
11/16), after a 6-month cooling-off interval, and within 30 days beyond that 6-month interval. -/
def ictNoConfidencePassed (sz : IctCommitteeSize) (yesVotes : Nat) : Bool :=
  fractionMet 2 3 (ictTotalSeats sz) yesVotes

def ictNoConfidenceTimingValid (sixMonthCoolingOffElapsed : Bool)
    (daysBeyondSixMonthInterval : Nat) : Bool :=
  sixMonthCoolingOffElapsed && decide (daysBeyondSixMonthInterval ≤ 30)

/-- **s. 14(1) exact integer no-confidence thresholds & ss. 8(6)/13/14(2)–(3) gates:**
7 of 10 members (not 6) and 12 of 17 members (not 11); 2 consecutive terms + 2-term cool-off;
grower-only Chairman and grower-only Vice-Chairman on 17-member committees; 30-day window. -/
theorem ict_s14_exact_thresholds :
    ictNoConfidencePassed .ten 7 = true ∧ ictNoConfidencePassed .ten 6 = false ∧
    ictNoConfidencePassed .seventeen 12 = true ∧ ictNoConfidencePassed .seventeen 11 = false ∧
    ictMemberReelectionEligible 1 0 = true ∧ ictMemberReelectionEligible 2 1 = false ∧
    ictMemberReelectionEligible 2 2 = true ∧
    ictChairmanEligible true = true ∧ ictChairmanEligible false = false ∧
    ictViceChairmanEligible .ten false = true ∧
    ictViceChairmanEligible .seventeen false = false ∧
    ictNoConfidenceTimingValid true 30 = true ∧
    ictNoConfidenceTimingValid true 31 = false ∧
    ictNoConfidenceTimingValid false 0 = false := by
  decide +kernel

def ict16_20Text : StatutoryText :=
  { act := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)"
    citation := "Sections 16 provisos and 20(1)–(2)"
    pdfFile := ictAgriPdf
    pdfPage := 10
    verbatim := "Provided that no market committee shall permanently transfer any immovable property except in pursuance of a resolution passed at a meeting specially convened for the purpose by a majority of not less than three-fourth of the members of the market committee:___ Provided further that no market committee shall be competent to exercise any power with regard to immovable property without approval or special, or general directions of the Government or a person authorized by Government in that behalf. | 20. Execution of contracts. ___ (1) Every contract entered into by a market committee shall be in writing and shall be signed on behalf of the market committee by the chairman and two members or, if for any reason, the chairman is unable to act, by the vice-chairman and two members of the market committee and shall be sealed with the common seal of the market committee. (2) No contract other than a contract executed in the manner provided in subsection (1) shall be binding on a market committee." }

/-- s. 16 provisos: permanent transfer of immovable property requires ≥ 3/4 of members
(evaluated here on the full 10- or 17-member complement including the permissive s. 8(2)
Agriculture Department official; on 9 or 16 elected members alone, 3/4 would be 7/9 or 12/16)
PLUS Government approval. -/
def ictImmovableTransferValid (sz : IctCommitteeSize) (yesVotes : Nat)
    (govtApproved : Bool) : Bool :=
  govtApproved && fractionMet 3 4 (ictTotalSeats sz) yesVotes

/-- s. 20(1)–(2): binding contract requires writing, common seal, Chairman (or Vice-Chairman if
Chairman unable), and 2 other members (`3` signatories). -/
def ictContractBinding (inWriting commonSeal chairOrFallbackSigned : Bool)
    (otherMemberSignatories : Nat) : Bool :=
  inWriting && commonSeal && chairOrFallbackSigned && decide (otherMemberSignatories = 2)

/-- **s. 16 vs. s. 14 supermajority ordering & s. 20 contract execution:** every 3/4 s. 16
immovable-property majority passes the 2/3 s. 14 no-confidence threshold, while the minimum
2/3 thresholds (`7/10` and `12/17`) fail s. 16 (which requires `8/10` and `13/17`); and s. 20
binding contracts require writing, common seal, chair/vice-chair, and 2 other members. -/
theorem ict_s16_exact_thresholds_and_ordering :
    (∀ sz y, ictImmovableTransferValid sz y true = true → ictNoConfidencePassed sz y = true) ∧
    ictImmovableTransferValid .ten 8 true = true ∧
    ictImmovableTransferValid .ten 7 true = false ∧
    ictNoConfidencePassed .ten 7 = true ∧
    ictImmovableTransferValid .seventeen 13 true = true ∧
    ictImmovableTransferValid .seventeen 12 true = false ∧
    ictNoConfidencePassed .seventeen 12 = true ∧
    ictContractBinding true true true 2 = true ∧
    ictContractBinding true true true 1 = false ∧
    ictContractBinding true false true 2 = false := by
  refine ⟨fun sz y h => ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  unfold ictImmovableTransferValid fractionMet at h
  unfold ictNoConfidencePassed fractionMet
  have hf := z_and_right h
  have hpos : 0 < ictTotalSeats sz := of_decide_eq_true (z_and_left (z_and_left hf))
  have hle : y ≤ ictTotalSeats sz := of_decide_eq_true (z_and_right (z_and_left hf))
  have h34 : 3 * ictTotalSeats sz ≤ 4 * y := of_decide_eq_true (z_and_right hf)
  have h9 : 9 * ictTotalSeats sz ≤ 12 * y := by
    have hmul := Nat.mul_le_mul_left 3 h34
    rw [← Statutes.z_mul_assoc, ← Statutes.z_mul_assoc] at hmul
    exact hmul
  have h8 : 8 * ictTotalSeats sz ≤ 12 * y :=
    Nat.le_trans (Nat.mul_le_mul_right (ictTotalSeats sz) (by decide +kernel)) h9
  have h4mul : 4 * (2 * ictTotalSeats sz) ≤ 4 * (3 * y) := by
    rw [← Statutes.z_mul_assoc, ← Statutes.z_mul_assoc]
    exact h8
  have h23 : 2 * ictTotalSeats sz ≤ 3 * y :=
    z_le_of_mul_le_mul_left (by decide +kernel : 0 < 4) h4mul
  exact z_and_intro (z_and_intro (decide_eq_true hpos) (decide_eq_true hle)) (decide_eq_true h23)

def ict21Text : StatutoryText :=
  { act := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)"
    citation := "Section 21 proviso"
    pdfFile := ictAgriPdf
    pdfPage := 11
    verbatim := "(a) in respect of any transaction in which delivery of the agricultural produce bought or sold is not actually made; (b) on a person who is not a party to a transaction; and (c) in respect of any subsequent transaction of sale or purchase within the same notified area of an agricultural produce extracted after being subjected to manufacturing processing." }

/-- s. 21 proviso: statutory market-fee liability requires actual delivery, party status, and
non-applicability of the same-area post-processing subsequent-sale exemption (maximum fee rates
are prescribed by Government rules under ss. 21 & 38(2)(f)). -/
def ictMarketFeeLeviable (actualDelivery isParty subsequentProcessedSaleInSameArea : Bool)
    (prescribedMaxRate leviedRate : Nat) : Bool :=
  actualDelivery && isParty && (!subsequentProcessedSaleInSameArea) &&
  decide (leviedRate ≤ prescribedMaxRate)

def ict24_27aText : StatutoryText :=
  { act := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)"
    citation := "Sections 24(2) and 27(1)"
    pdfFile := ictAgriPdf
    pdfPage := 13
    verbatim := "(2) The person against whom an order under sub-section (1) is made may within one month of the issue of such order, appeal to the Government which shall have the power of confirming, modifying or setting aside the order." }

def ict27bText : StatutoryText :=
  { act := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)"
    citation := "Section 27(1)–(2)"
    pdfFile := ictAgriPdf
    pdfPage := 14
    verbatim := "until the expiration of two months next after a notice in writing | Provided that if any such suit is filed without delivering or leaving such notice as aforesaid or before the expiration of the said period of two months or where the plaint does not contain a statement that such notice has been so delivered or left the plaintiff, shall not be entitled to any cost. (2) Every such suit shall be dismissed unless it is instituted within six months from the date of the accrual of the cause of action." }

def ict30_5Text : StatutoryText :=
  { act := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)"
    citation := "Section 30(5)"
    pdfFile := ictAgriPdf
    pdfPage := 15
    verbatim := "the Government may by notification determine the period not exceeding ninety days for which such authority shall act:" }

def ict33EncroachmentText : StatutoryText :=
  { act := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)"
    citation := "Section 33(1)"
    pdfFile := ictAgriPdf
    pdfPage := 16
    verbatim := "require the person responsible for any such encroachment to remove the same in a period of seven days, and if the encroachment is not removed within such period the market committee may cause the encroachment to be removed through its own agency" }

/-- ss. 24(2), 27(1)–(2), 30(5), 33(1): 1-month surcharge appeal, 2-month pre-suit notice &
6-month suit bar, 90-day interim authority ceiling, and 7-day encroachment notice. -/
def ictSurchargeAppealTimely (issueMonth appealMonth : Nat) : Bool :=
  withinWindow issueMonth appealMonth 1

def ictSuitTimely (accrualMonth suitMonth : Nat) : Bool :=
  withinWindow accrualMonth suitMonth 6

def ictSuitEntitledToCosts (plaintStatesNotice : Bool) (noticeMonth suitMonth : Nat) : Bool :=
  plaintStatesNotice && afterWaitingPeriod noticeMonth suitMonth 2

def ictInterimAuthorityTermLawful (days : Nat) : Bool := decide (days ≤ 90)
def ictEncroachmentRemovalNoticeDays : Nat := 7

def ict37Text : StatutoryText :=
  { act := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)"
    citation := "Section 37(1)–(3)"
    pdfFile := ictAgriPdf
    pdfPage := 17
    verbatim := "37. Penalties.___ (1) Whoever contravenes the provisions of section 4 shall be punishable with fine which may extend to one thousand rupees and in case of a continuing contravention, with a fine which, in addition to such fine as aforesaid may extend to one hundred rupees for every day, after the date of first conviction, during which the contravention is continued. (2) Whoever contraventions the provisions of sub-section (3) of section 19, shall be punishable with fine which may extend to one hundred rupees and in the case of continuing contravention with fine which in addition to such fine as aforesaid, may extend to ten rupees for every day, after tile date of first conviction, during which the contravention is continued. (3) Whoever contravenes the provisions of section 21 and 25 shall be punishable with fine which may extend to one thousand rupees." }

def ict39_40Text : StatutoryText :=
  { act := "Islamabad Capital Territory Agricultural Produce Markets Ordinance, 2002 (CXVIII of 2002)"
    citation := "Sections 39(1)(f) and 40(1)"
    pdfFile := ictAgriPdf
    pdfPage := 20
    verbatim := "and may provide that contravention thereof shall be punishable on conviction with a fine which may extend to rupees five hundred. | 40. Trial of offences.___ (1) No offence punishable under this Ordinance or any rule or bye-laws made thereunder shall be tried by a Court not inferior to that of Magistrate of the First Class." }

/-- s. 37(1)–(3) & s. 39(1)(f): fine ceilings (s. 37(1): Rs. 1,000 + Rs. 100/day;
s. 37(2) [printing `"s. 19(3)"`, intended `s. 10(3)`]: Rs. 100 + Rs. 10/day;
s. 37(3): Rs. 1,000; s. 39(1)(f) bye-laws: Rs. 500). -/
def ictS37_1FineLawful (baseFine contFine days : Nat) : Bool :=
  continuingFineLawful 1000 100 baseFine contFine days

def ictS37_2FineLawful (baseFine contFine days : Nat) : Bool :=
  continuingFineLawful 100 10 baseFine contFine days

def ictS37_3Band : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 1000, mode := .fineOnly }

def ictByeLawBand : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 500, mode := .fineOnly }

theorem ict_clocks_and_penalties_boundaries (m : Nat) :
    ictMarketFeeLeviable true true false 50 50 = true ∧
    ictMarketFeeLeviable false true false 50 10 = false ∧
    ictMarketFeeLeviable true true true 50 10 = false ∧
    ictSurchargeAppealTimely m (m + 1) = true ∧
    ictSurchargeAppealTimely m (m + 2) = false ∧
    ictSuitTimely m (m + 6) = true ∧ ictSuitTimely m (m + 7) = false ∧
    ictSuitEntitledToCosts true m (m + 2) = true ∧
    ictSuitEntitledToCosts true m (m + 1) = false ∧
    ictInterimAuthorityTermLawful 90 = true ∧ ictInterimAuthorityTermLawful 91 = false ∧
    ictS37_1FineLawful 1000 500 5 = true ∧ ictS37_1FineLawful 1001 0 0 = false ∧
    ictS37_2FineLawful 100 50 5 = true ∧ ictS37_2FineLawful 100 51 5 = false ∧
    sentenceLawful ictS37_3Band 0 1000 = true ∧ sentenceLawful ictS37_3Band 0 1001 = false ∧
    sentenceLawful ictByeLawBand 0 500 = true ∧ sentenceLawful ictByeLawBand 0 501 = false :=
  ⟨rfl, rfl, rfl,
   (withinWindow_boundary m 1).1, (withinWindow_boundary m 1).2,
   (withinWindow_boundary m 6).1, (withinWindow_boundary m 6).2,
   (afterWaitingPeriod_boundary m 2 (by decide +kernel)).1,
   (afterWaitingPeriod_boundary m 2 (by decide +kernel)).2,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 6. Co-operative Farming Act, 1976 (LII of 1976)

Extends to the whole of Pakistan (s. 1(2), PDF p. 4). *Primary-source note:* the Act fixes
Managing Committee size (7–11), tenure (2 years), and consecutive-term cap (2), but does **not**
fix a Managing Committee quorum (leaving meeting procedure to bye-laws/rules). -/

def cf4_5_8_9Text : StatutoryText :=
  { act := "Co-operative Farming Act, 1976 (LII of 1976)"
    citation := "Sections 4(1), 5, 8 and 9(1)"
    pdfFile := cfPdf
    pdfPage := 6
    verbatim := "4. Conditions of registration.-(1) A co-operative farming society which fulfils the following conditions may apply to the Registrar for registration under this Act, namely:- (a) it consists of not less than twenty members; (b) the total land pooled by its members is- (c) (i) in the case of the Provinces of Baluchistan, the Punjab and Sind, not less than five hundred acres; and (ii) in case of the North-West Frontier Province, not less than three hundred acres; and the land pooled by its members forms one contiguous farm. | he shall register it, and its bye-laws, within fifteen days from the receipt of its application. | 8. General meeting.-Every society shall call an annual general meeting of its members and not less than one other general meeting in an agricultural year. 9. Special general meeting.-(1) On a requisition signed by not less than one-fifth of the total number of members of a society, the Chairman shall call a special general meeting of the society within thirty days of the receipt of the requisition." }

inductive CfProvince where
  | baluchistan
  | punjab
  | sind
  | nwfp
  deriving DecidableEq, Repr

/-- s. 4(1)(a)–(c): minimum 20 members, contiguous farm, and pooled land ≥ 500 acres in
Baluchistan/Punjab/Sind or ≥ 300 acres in NWFP. -/
def cfMinMembers : Nat := 20

def cfMinAcreage : CfProvince → Nat
  | .baluchistan => 500
  | .punjab => 500
  | .sind => 500
  | .nwfp => 300

def cfRegistrationEligible (prov : CfProvince) (members acres : Nat)
    (isContiguous : Bool) : Bool :=
  decide (cfMinMembers ≤ members) &&
  decide (cfMinAcreage prov ≤ acres) &&
  isContiguous

/-- s. 5: Registrar must register an eligible society within 15 days of receipt. -/
def cfRegistrationTimely (receiptDay regDay : Nat) : Bool :=
  withinWindow receiptDay regDay 15

/-- s. 8: at least 1 AGM plus ≥ 1 other general meeting (total ≥ 2) per agricultural year. -/
def cfAnnualMeetingsSufficient (agmHeld : Bool) (otherGeneralMeetings : Nat) : Bool :=
  agmHeld && decide (1 ≤ otherGeneralMeetings)

/-- **s. 4(1)(b) regional dominance:** any society meeting the 500-acre floor of
Baluchistan/Punjab/Sind automatically meets NWFP's 300-acre floor. -/
theorem cf_s4_500_meets_all_provinces {members acres : Nat} {c : Bool}
    (h : cfRegistrationEligible .punjab members acres c = true) (prov : CfProvince) :
    cfRegistrationEligible prov members acres c = true := by
  have hm := z_and_left (z_and_left h)
  have ha : 500 ≤ acres := of_decide_eq_true (z_and_right (z_and_left h))
  have hc := z_and_right h
  cases prov with
  | baluchistan => exact h
  | punjab => exact h
  | sind => exact h
  | nwfp =>
    exact z_and_intro
      (z_and_intro hm (decide_eq_true (Nat.le_trans (by decide +kernel) ha))) hc

def cf9b_10_11aText : StatutoryText :=
  { act := "Co-operative Farming Act, 1976 (LII of 1976)"
    citation := "Sections 9(2), 10(2)–(4), (6) and 11(1) first proviso"
    pdfFile := cfPdf
    pdfPage := 7
    verbatim := "(2) If the Chairman does not call the meeting within the time specified in sub-section (1), the Registrar shall direct the Chairman to call the meeting within a period of seven days and, if the Chairman fails to do so, may himself call the meeting. | (a) a managing committee consisting of not less than seven and not more than eleven members, including the office-bearers; and (b) one representative for the District Co-operative Federation. (3) A member of a committee, including an office-bearer, and the representative shall, unless he resigns or is removed from office earlier, hold office for a term of two years. (4) No member of a committee or an office-bearer or the representative shall hold office for more than two consecutive terms. | (6) A member of a committee, including an office-bearer or the representative, may be removed from office by a resolution passed by a majority of the total number of members of a society in an annual general meeting or a meeting requisitioned for this purpose by not less than one-third of the total number of members. | Provided that a member or group of members owning a subsistence holding may retain for his or their personal use an area not exceeding- (a) in the case of Baluchistan, two acres; and (b) in the case of the other Provinces, one acre:" }

def cf11b_14aText : StatutoryText :=
  { act := "Co-operative Farming Act, 1976 (LII of 1976)"
    citation := "Sections 11(1) second & fourth provisos and 14(1), (3)"
    pdfFile := cfPdf
    pdfPage := 8
    verbatim := "(a) in the case of Baluchistan, four acres, and (b) in the case of the other Provinces, two acres; as may be determined by the committee: | Provided further that a member owning less than a subsistence holding shall not be entitled to retain any land for his personal use. | 14. Withdrawal from membership.-(1) A member who has been a member of a society for not less than three years may, by notice under his hand addressed to the Chairman and delivered to him by the thirty-first day of March in any year, withdraw from membership of the society. | (3) A minor referred to in sub-section (2) may, after he attains majority, withdraw from the membership of the society in the manner provided for in sub-section (1) if the land owned by him has formed part of the co-operative farm for not less than three years." }

/-- s. 9(1)–(2): SGM requisition ≥ 1/5 members; Chairman calls within 30 days; Registrar
direction gives 7 days. -/
def cfSgmRequisitionValid (totalMembers signatories : Nat) : Bool :=
  fractionMet 1 5 totalMembers signatories

def cfSgmChairmanTimely (reqDay callDay : Nat) : Bool := withinWindow reqDay callDay 30
def cfSgmRegistrarDirectionTimely (dirDay callDay : Nat) : Bool := withinWindow dirDay callDay 7

/-- s. 10(2)–(4), (6): Managing Committee size 7..11, 2-year term, max 2 consecutive terms,
removal by strict majority of total members (with ≥ 1/3 requisition if not at AGM). -/
def cfManagingCommitteeSizeValid (size : Nat) : Bool :=
  decide (7 ≤ size) && decide (size ≤ 11)

def cfCommitteeTermYears : Nat := 2
def cfCommitteeMaxConsecutiveTerms : Nat := 2

def cfRemovalRequisitionValid (totalMembers signatories : Nat) : Bool :=
  fractionMet 1 3 totalMembers signatories

def cfRemovalResolutionPassed (totalMembers yesVotes : Nat) : Bool :=
  strictMajority totalMembers yesVotes

inductive CfHoldingTier where
  | belowSubsistence
  | subsistence
  | aboveSubsistence
  deriving DecidableEq, Repr

/-- s. 11(1) provisos: personal-use land retention ceiling in acres. -/
def cfMaxRetainedAcres (prov : CfProvince) (tier : CfHoldingTier) : Nat :=
  match tier with
  | .belowSubsistence => 0
  | .subsistence => match prov with | .baluchistan => 2 | _ => 1
  | .aboveSubsistence => match prov with | .baluchistan => 4 | _ => 2

/-- **s. 11(1) exact 2× provincial factor:** for every holding tier, Baluchistan's personal-use
retention ceiling is exactly twice that of Punjab, Sind, or NWFP. -/
theorem cf_s11_baluchistan_double_other (tier : CfHoldingTier) (prov : CfProvince)
    (h : prov ≠ .baluchistan) :
    cfMaxRetainedAcres .baluchistan tier = 2 * cfMaxRetainedAcres prov tier := by
  cases tier <;> cases prov
  all_goals first | exact absurd rfl h | rfl

/-- s. 14(1), (3): 3-year lock-in before a member (or minor attaining majority) may withdraw. -/
def cfWithdrawalEligible (yearsInSocietyOrFarm : Nat) (noticeByMarch31 : Bool) : Bool :=
  decide (3 ≤ yearsInSocietyOrFarm) && noticeByMarch31

def cf24_25Text : StatutoryText :=
  { act := "Co-operative Farming Act, 1976 (LII of 1976)"
    citation := "Sections 24 and 25"
    pdfFile := cfPdf
    pdfPage := 11
    verbatim := "24. Distribution of produce income of co-operative farm.-Out of the produce income of the co-operative farm the direct expenses | shall first be deducted and the balance shall be distributed as follows, namely:- (a) not less than five per cent each for the Reserve Fund and Development Fund shall be set apart; and (b) of the remaining amount, forty per cent shall be distributed amongst the members in proportion to the value of the land pooled by them and sixty per cent amongst the workers, including working members, and other staff working on the farm according to the quality and quantity of the work done, as determined by the committee. 25. Distribution of profits.-The net profits of a society from sources other than the co-operative farm shall be distributed as follows, that is to say,- (a) one-third shall be set apart for credit to the Development Fund and repayment of loans, in such proportion as may be determined by the society; and (b) the remaining two-thirds shall be distributed amongst the members in proportion to the value of the land pooled by them." }

/-- s. 24: farm produce-income balance distribution: Reserve ≥ 5%, Development ≥ 5%,
`reserve + dev ≤ balance`, and remaining `rem = balance - reserve - dev` split 40% to members
and 60% to farm workers/staff (exact cross-multiplied whole-rupee integer equalities, which
require `rem` to be divisible by 5 for an exact whole-unit solution without rounding). -/
def cfProduceIncomeDistributionLawful (balance reserve dev memberShare workerShare : Nat) : Bool :=
  decide (0 < balance) &&
  decide (balance ≤ 20 * reserve) &&
  decide (balance ≤ 20 * dev) &&
  decide (reserve + dev ≤ balance) &&
  let rem := balance - (reserve + dev)
  decide (memberShare + workerShare = rem) &&
  decide (5 * memberShare = 2 * rem) &&
  decide (5 * workerShare = 3 * rem)

/-- **s. 24 combined minimum retention & worker majority:** any lawful produce-income
distribution retains at least 10% (`1/10`) of the net balance in the Reserve + Development
Funds combined (`bal ≤ 10 * (r + d)`), allocates workers and members in the exact `3 : 2`
ratio (`2 * wrk = 3 * mem`), and strictly prefers workers over members (`mem < wrk`) whenever
the remaining distributable balance `bal - (r + d)` is positive. -/
theorem cf_s24_combined_ten_pct_and_worker_majority
    {bal r d mem wrk : Nat}
    (h : cfProduceIncomeDistributionLawful bal r d mem wrk = true) :
    bal ≤ 10 * (r + d) ∧ 2 * wrk = 3 * mem ∧ (0 < bal - (r + d) → mem < wrk) := by
  unfold cfProduceIncomeDistributionLawful at h
  have hleft := z_and_left h
  have hright := z_and_right h
  have h2 := z_and_left hleft
  have h3 := z_and_left h2
  have hr : bal ≤ 20 * r := of_decide_eq_true (z_and_right h3)
  have hd : bal ≤ 20 * d := of_decide_eq_true (z_and_right h2)
  have hsum : mem + wrk = bal - (r + d) := of_decide_eq_true (z_and_left (z_and_left hright))
  have hmem : 5 * mem = 2 * (bal - (r + d)) := of_decide_eq_true (z_and_right (z_and_left hright))
  have hwrk : 5 * wrk = 3 * (bal - (r + d)) := of_decide_eq_true (z_and_right hright)
  have hratio : 2 * wrk = 3 * mem := by
    have h5eq : 5 * (2 * wrk) = 5 * (3 * mem) := by
      calc 5 * (2 * wrk)
          = 2 * (5 * wrk) := by rw [← Statutes.z_mul_assoc, Nat.mul_comm 5 2, Statutes.z_mul_assoc]
        _ = 2 * (3 * (bal - (r + d))) := by rw [hwrk]
        _ = 3 * (2 * (bal - (r + d))) := by rw [← Statutes.z_mul_assoc, Nat.mul_comm 2 3, Statutes.z_mul_assoc]
        _ = 3 * (5 * mem) := by rw [← hmem]
        _ = 5 * (3 * mem) := by rw [← Statutes.z_mul_assoc, Nat.mul_comm 3 5, Statutes.z_mul_assoc]
    have hle1 : 2 * wrk ≤ 3 * mem :=
      z_le_of_mul_le_mul_left (by decide +kernel : 0 < 5) (Nat.le_of_eq h5eq)
    have hle2 : 3 * mem ≤ 2 * wrk :=
      z_le_of_mul_le_mul_left (by decide +kernel : 0 < 5) (Nat.le_of_eq h5eq.symm)
    exact Nat.le_antisymm hle1 hle2
  refine ⟨?_, hratio, fun hrem => ?_⟩
  · have h2le : 2 * bal ≤ 20 * (r + d) := by
      rw [Nat.mul_add, Nat.two_mul]
      exact Nat.add_le_add hr hd
    have h2' : 2 * bal ≤ 2 * (10 * (r + d)) := by
      rw [← Statutes.z_mul_assoc]; exact h2le
    exact z_le_of_mul_le_mul_left (by decide +kernel : 0 < 2) h2'
  · have hmemPos : 0 < mem := by
      cases mem with
      | zero =>
        rw [Nat.mul_zero] at hratio
        have hwrk0 : wrk = 0 := by
          have hle0 : wrk ≤ 0 :=
            z_le_of_mul_le_mul_left (by decide +kernel : 0 < 2) (by rw [hratio, Nat.mul_zero]; exact Nat.le_refl 0)
          exact Nat.eq_zero_of_le_zero hle0
        rw [Nat.zero_add, hwrk0] at hsum
        rw [← hsum] at hrem
        exact absurd hrem (Nat.lt_irrefl 0)
      | succ _ => exact Nat.zero_lt_succ _
    have h2lt : 2 * mem < 2 * wrk := by
      rw [hratio]
      have h3 : 3 * mem = 2 * mem + mem := by
        rw [Nat.succ_mul]
      rw [h3]
      exact Nat.lt_add_of_pos_right hmemPos
    by_cases hlt : mem < wrk
    · exact hlt
    · have hge : wrk ≤ mem := Nat.le_of_not_gt hlt
      exact absurd h2lt (Nat.not_lt_of_ge (Nat.mul_le_mul_left 2 hge))

/-- s. 25: non-farm net profits split 1/3 to Development Fund & loan repayment, 2/3 to members
(exact whole-rupee integer equalities, requiring `netProfits` divisible by 3 without rounding). -/
def cfNonFarmProfitSplitLawful (netProfits devAndLoans memberShare : Nat) : Bool :=
  decide (devAndLoans + memberShare = netProfits) &&
  decide (3 * devAndLoans = netProfits) &&
  decide (3 * memberShare = 2 * netProfits)

def cf27_28Text : StatutoryText :=
  { act := "Co-operative Farming Act, 1976 (LII of 1976)"
    citation := "Sections 27(1) and 28(1)"
    pdfFile := cfPdf
    pdfPage := 12
    verbatim := "27. Winding up.-(1) If one third of the total number of members of a society apply to the Chairman of the District Co-operative Federation for winding up the society | 28. Winding up if membership is reduced.-(1) Where the membership of a society is reduced to less than twenty members or the area of the co-operative farm is reduced to less than the minimum area specified in clause (b) of sub-section (1) of section 4, the Chairman of the District Co-operative Federation may, after allowing the society a period of sixty days to make up the deficiency by order in writing direct that the society be wound up" }

def cf32Text : StatutoryText :=
  { act := "Co-operative Farming Act, 1976 (LII of 1976)"
    citation := "Section 32(1)–(2)"
    pdfFile := cfPdf
    pdfPage := 13
    verbatim := "it shall be reported to the Chairman of the District Co-operative Federation, who shall refer it for decision to not more than three arbitrators appointed by him from amongst the members of the District Co-operative Federation. (2) Any party aggrieved by the award of the arbitrators under sub-section (1) may, within one month of the date of the communication of the order, prefer an appeal to the District Judge." }

def cf35_37Text : StatutoryText :=
  { act := "Co-operative Farming Act, 1976 (LII of 1976)"
    citation := "Sections 35(1)–(3) and 37(2)–(3)"
    pdfFile := cfPdf
    pdfPage := 14
    verbatim := "35. District Co-operative Federation.-(1) In each district in which not less than two societies are in existence, there shall be formed a District Co-operative Federation of Co-operative Farming Societies which shall consist of one representative from each society in the district. (2) Each District Co-operative Federation shall elect at its general meeting its officebearers, including the Chairman, two representatives for the District Co-operative Council and one representative for the Provincial Co-operative Federation | (3) The office-bearers, including the Chairman, and representatives shall hold office for a term of two years. | (2) Each Provincial Co-operative Federation shall elect in its general meeting its officebearers, including the Chairman, five representatives for the Provincial Co-operative Council and one representative for the National Co-operative Council. (3) A representative shall hold office for a term of one year." }

def cf50Text : StatutoryText :=
  { act := "Co-operative Farming Act, 1976 (LII of 1976)"
    citation := "Section 50(1) and (3)"
    pdfFile := cfPdf
    pdfPage := 18
    verbatim := "by resolution passed by a three-fourths majority of the members present at a special general meeting of each such society held for the purpose, amalgamate as a single society: Provided that each member has had fifteen clear days’ notice of the resolution and the date of the meeting. | it shall not be made without giving three months’ notice to the creditors of both or such societies: Provided further that if a creditor of any of the societies concerned objects to such amalgamation or transfer of assets and liabilities and gives written notice to that effect to the society or societies concerned one month before the date fixed for the amalgamation or transfer, the amalgamation or transfer shall not be made until the dues of such creditor have been satisfied." }

def cf53Text : StatutoryText :=
  { act := "Co-operative Farming Act, 1976 (LII of 1976)"
    citation := "Section 53"
    pdfFile := cfPdf
    pdfPage := 19
    verbatim := "53. Notice necessary in suits.-No suit shall be instituted against a society or any of the office-bearers in respect of any act relating to the buiness of the society until the expiration of three months next, after notice in writing has been given to the Chairman of the District Co-operative Federation." }

/-- ss. 27–28, 32, 35, 37, 50, 53: winding-up cure period (60 days), arbitrators (1..3),
1-month arbitration appeal to District Judge, DCF floor (≥ 2 societies, 2-year term), PCF rep
term (1 year), and 3-month pre-suit notice. -/
def cfWindingUpCurePeriodDays : Nat := 60
def cfArbitratorCountValid (n : Nat) : Bool := decide (1 ≤ n) && decide (n ≤ 3)
def cfArbitrationAppealTimely (commMonth appealMonth : Nat) : Bool := withinWindow commMonth appealMonth 1
def cfDcfFormationRequired (societiesInDistrict : Nat) : Bool := decide (2 ≤ societiesInDistrict)
def cfDcfTermYears : Nat := 2
def cfPcfRepTermYears : Nat := 1
def cfSuitNoticeElapsed (noticeMonth suitMonth : Nat) : Bool := afterWaitingPeriod noticeMonth suitMonth 3

theorem cf_all_boundaries (d m : Nat) :
    cfRegistrationEligible .punjab 20 500 true = true ∧
    cfRegistrationEligible .punjab 19 500 true = false ∧
    cfRegistrationEligible .punjab 20 499 true = false ∧
    cfRegistrationEligible .nwfp 20 300 true = true ∧
    cfRegistrationEligible .nwfp 20 299 true = false ∧
    cfRegistrationTimely d (d + 15) = true ∧ cfRegistrationTimely d (d + 16) = false ∧
    cfManagingCommitteeSizeValid 7 = true ∧ cfManagingCommitteeSizeValid 11 = true ∧
    cfManagingCommitteeSizeValid 6 = false ∧ cfManagingCommitteeSizeValid 12 = false ∧
    cfWithdrawalEligible 3 true = true ∧ cfWithdrawalEligible 2 true = false ∧
    cfProduceIncomeDistributionLawful 1000 50 50 360 540 = true ∧
    cfProduceIncomeDistributionLawful 1000 49 51 360 540 = false ∧
    cfNonFarmProfitSplitLawful 300 100 200 = true ∧
    cfNonFarmProfitSplitLawful 300 99 201 = false ∧
    cfArbitratorCountValid 3 = true ∧ cfArbitratorCountValid 4 = false ∧
    cfArbitrationAppealTimely m (m + 1) = true ∧ cfArbitrationAppealTimely m (m + 2) = false ∧
    cfDcfFormationRequired 2 = true ∧ cfDcfFormationRequired 1 = false ∧
    cfSuitNoticeElapsed m (m + 3) = true ∧ cfSuitNoticeElapsed m (m + 2) = false ∧
    cfSgmRequisitionValid 20 4 = true ∧ cfSgmRequisitionValid 20 3 = false ∧
    cfSgmChairmanTimely d (d + 30) = true ∧ cfSgmChairmanTimely d (d + 31) = false ∧
    cfSgmRegistrarDirectionTimely d (d + 7) = true ∧
    cfSgmRegistrarDirectionTimely d (d + 8) = false ∧
    cfRemovalRequisitionValid 21 7 = true ∧ cfRemovalRequisitionValid 21 6 = false ∧
    cfRemovalResolutionPassed 21 11 = true ∧ cfRemovalResolutionPassed 21 10 = false ∧
    cfWindingUpCurePeriodDays = 60 :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   (withinWindow_boundary d 15).1, (withinWindow_boundary d 15).2,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   (withinWindow_boundary m 1).1, (withinWindow_boundary m 1).2,
   rfl, rfl,
   (afterWaitingPeriod_boundary m 3 (by decide +kernel)).1,
   (afterWaitingPeriod_boundary m 3 (by decide +kernel)).2,
   rfl, rfl,
   (withinWindow_boundary d 30).1, (withinWindow_boundary d 30).2,
   (withinWindow_boundary d 7).1, (withinWindow_boundary d 7).2,
   rfl, rfl, rfl, rfl, rfl⟩

/-! ## 7. Works of Defence Act, 1903 (VII of 1903)

Extends to the whole of Pakistan (s. 1(2), PDF p. 4). Appeals to the High Court under s. 43
(PDF p. 20) are governed by the Code of Civil Procedure, 1908 provisions for appeals from
original decrees (and externally by the Limitation Act, 1908); s. 43 fixes no standalone day
count of its own. -/

def woda4_6aText : StatutoryText :=
  { act := "Works of Defence Act, 1903 (VII of 1903)"
    citation := "Sections 4 proviso and 6(2)"
    pdfFile := wodaPdf
    pdfPage := 8
    verbatim := "Provided that no person shall enter into any building or upon any enclosed court or garden attached to a dwelling -house (unless with the consent of the occupier thereof) without previously giving such occupier at least seven days’ notice in writing of his intention to do so. | (2) The powers conferred by sub-section (1) shall not be exercised,___ | (a) save as otherwise provided by sub-section (3),before the making of the award hereinafter referred to in section 12, nor (b) save as otherwise provided by sub-section (4), after the expiration of six months from the making of the said award, or any shorter period on the expiration of which the officer exercising such powers gives notice to the Collector that there will be no further exercise of them." }

def woda6b_7aText : StatutoryText :=
  { act := "Works of Defence Act, 1903 (VII of 1903)"
    citation := "Sections 6(3)–(4) and 7(a)"
    pdfFile := wodaPdf
    pdfPage := 9
    verbatim := "(3) In case of emergency, the Federal Government * * * may, by notification in the official Gazette, declare that all or any powers conferred by sub-section (1) may be exercised at any time within six months after the publication of the notice referred to in section 3, sub-section (2), and such powers may be exercised accordingly | (4) Nothing in sub-section (2) shall be deemed to preclude any such officer or his servants or workmen from exercising at any time the said powers for the purpose of removing, wholly or in part, any building or other obstruction maintained, created, added to, altered, planted, stacked, stored or otherwise accumulated in contravention of this Act | (a) Within an outer boundary which, except so far as is otherwise provided in section 39, sub-section (4), may extend to a distance of two thousand yards from the crest of the outer parapet of the work,-" }

def woda7bcText : StatutoryText :=
  { act := "Works of Defence Act, 1903 (VII of 1903)"
    citation := "Section 7(b) and (c)"
    pdfFile := wodaPdf
    pdfPage := 10
    verbatim := "Within a second boundary which may extend to a distance of one thousand yards from the crest of the outer parapet of the work, the restrictions enumerated in clause (a) shall apply with the following additional limitations | Within a third boundary which may extend to a distance of five hundred yards from the crest of the outer parapet of the work, the restrictions enumerated in clauses (a) and (b) shall apply with the following additional limitation, namely:- no building or other construction on the surface, and no excavation, building or other construction below the surface, shall be maintained or erected: Provided that, with the written approval of the Commanding Officer and on such conditions as he may prescribe, a building or other construction on the surface may be maintained and open railings and dry brush-wood fences may be exempted from this prohibition." }

def woda39_4Text : StatutoryText :=
  { act := "Works of Defence Act, 1903 (VII of 1903)"
    citation := "Section 39(4)"
    pdfFile := wodaPdf
    pdfPage := 19
    verbatim := "(4) Notwithstanding anything contained in section 7, clause (a), any land, upon the use and enjoyment of which restrictions are imposed under this section, may be included in the outer boundary, even though its distance from the crest of the outer parapet of the work exceeds two thousand yards." }

/-- s. 4 proviso: at least 7 days' prior written notice to enter a building or enclosed court/
garden attached to a dwelling-house without occupier's consent. -/
def wodaDwellingEntryLawful (occupierConsented : Bool) (noticeDay entryDay : Nat) : Bool :=
  occupierConsented || afterWaitingPeriod noticeDay entryDay 7

/-- s. 6(2)–(4): demolition/clearing powers:
* under s. 6(4), removal of any contravention is lawful at any time;
* under s. 6(2)(a)–(b), ordinarily lawful only after the s. 12 award and within 6 months of it
  (and before any earlier no-further-exercise notice to the Collector);
* under s. 6(3), an emergency Gazette notification lifts ONLY the pre-award bar in s. 6(2)(a),
  allowing exercise within 6 months after s. 3(2) public notice **or** within 6 months after
  the s. 12 award under s. 6(2)(b) (assuming `s3NoticeMonth ≤ s12AwardMonth` and no early closing
  notice under s. 6(2)(b)). -/
def wodaDemolitionPowerLawful (isContraventionRemoval isEmergencyNotified
    officerClosedEarly : Bool) (s3NoticeMonth s12AwardMonth actionMonth : Nat) : Bool :=
  if isContraventionRemoval then true
  else
    (!officerClosedEarly) &&
    ((isEmergencyNotified && withinWindow s3NoticeMonth actionMonth 6) ||
     withinWindow s12AwardMonth actionMonth 6)

/-- **s. 6(2)–(4) demolition gates:** pre-award ordinary demolition is barred (`actionMonth <
awardMonth`), contravention removal under s. 6(4) is always lawful, and an emergency Gazette
notification under s. 6(3) permits demolition within 6 months of s. 3(2) notice AND preserves
the ordinary 6-month post-award window under s. 6(2)(b) (while barring both the pre-award gap
past `noticeM + 6` when `noticeM + 7 < awardM` and action past `awardM + 6`). -/
theorem woda_s6_demolition_gates {noticeM awardM actionM : Nat}
    (hlt : actionM < awardM) (hgap : noticeM + 7 < awardM) :
    wodaDemolitionPowerLawful false false false noticeM awardM actionM = false ∧
    wodaDemolitionPowerLawful true false true noticeM awardM actionM = true ∧
    wodaDemolitionPowerLawful false true false noticeM awardM (noticeM + 6) = true ∧
    wodaDemolitionPowerLawful false true false noticeM awardM (noticeM + 7) = false ∧
    wodaDemolitionPowerLawful false true false noticeM awardM (awardM + 6) = true ∧
    wodaDemolitionPowerLawful false true false noticeM awardM (awardM + 7) = false := by
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · unfold wodaDemolitionPowerLawful
    rw [withinWindow_before_trigger hlt]
    rfl
  · unfold wodaDemolitionPowerLawful
    rw [(withinWindow_boundary noticeM 6).1]
    rfl
  · unfold wodaDemolitionPowerLawful
    rw [(withinWindow_boundary noticeM 6).2, withinWindow_before_trigger hgap]
    rfl
  · unfold wodaDemolitionPowerLawful
    rw [(withinWindow_boundary awardM 6).1, z_or_true_right]
    rfl
  · unfold wodaDemolitionPowerLawful
    have hgt : noticeM + 6 < awardM + 7 :=
      Nat.lt_trans (Nat.lt_succ_self (noticeM + 6))
        (Nat.lt_of_lt_of_le hgap (z_le_add_right awardM 7))
    have hwinN : withinWindow noticeM (awardM + 7) 6 = false := by
      unfold withinWindow
      rw [decide_eq_false (Nat.not_le_of_gt hgt), z_and_false_right]
    rw [hwinN, (withinWindow_boundary awardM 6).2]
    rfl

/-- s. 7(a)–(c) & s. 39(4): three concentric maximum restriction distances from the crest of
the outer parapet: 2,000 yards (outer, expandable beyond 2,000 yards under s. 39(4)),
1,000 yards (second), and 500 yards (third/innermost). -/
def wodaOuterMaxYards : Nat := 2000
def wodaSecondMaxYards : Nat := 1000
def wodaThirdMaxYards : Nat := 500

def wodaWithinOuterZone (distYards : Nat) (expandedUnderS39 : Bool) : Bool :=
  expandedUnderS39 || decide (distYards ≤ wodaOuterMaxYards)

def wodaWithinSecondZone (distYards : Nat) : Bool :=
  decide (distYards ≤ wodaSecondMaxYards)

def wodaWithinThirdZone (distYards : Nat) : Bool :=
  decide (distYards ≤ wodaThirdMaxYards)

/-- **s. 7 concentric zone nesting & exact halving:** `500 = 1000 / 2` and `1000 = 2000 / 2`,
so every point within the 500-yard third zone lies within the 1,000-yard second zone, and every
point within the 1,000-yard second zone lies within the 2,000-yard outer zone. -/
theorem woda_s7_concentric_nesting (d : Nat) (exp : Bool) :
    (wodaOuterMaxYards = 2 * wodaSecondMaxYards ∧
     wodaSecondMaxYards = 2 * wodaThirdMaxYards) ∧
    (wodaWithinThirdZone d = true → wodaWithinSecondZone d = true) ∧
    (wodaWithinSecondZone d = true → wodaWithinOuterZone d exp = true) := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · intro h
    exact decide_eq_true (Nat.le_trans (of_decide_eq_true h) (by decide +kernel))
  · intro h
    unfold wodaWithinOuterZone wodaOuterMaxYards
    rw [decide_eq_true (Nat.le_trans (of_decide_eq_true h) (by decide +kernel)), z_or_true_right]

def woda9_10Text : StatutoryText :=
  { act := "Works of Defence Act, 1903 (VII of 1903)"
    citation := "Section 9(1)–(2)"
    pdfFile := wodaPdf
    pdfPage := 11
    verbatim := "9. Notice to persons interested.___ (1) At any time before the expiration of(a) the period of eighteen months from the publication of the declaration referred to in section 3, or (b) such other period not exceeding three years from the said publication as the Federal Government * * * may, by notification in the official Gazette, direct in this behalf | (such time not being earlier than fifteen days after the date of publication of the notice)" }

def woda10Text : StatutoryText :=
  { act := "Works of Defence Act, 1903 (VII of 1903)"
    citation := "Section 10"
    pdfFile := wodaPdf
    pdfPage := 12
    verbatim := "(such time not being earlier than fifteen days after the date of the requisition) | rents and profits (if any) received or receivable on account thereof for three years next preceding the date of the statement." }

/-- s. 9(1): Collector's public notice due within 18 months of s. 3 declaration, or up to
36 months (3 years) if extended by Federal Government notification. -/
def wodaCollectorNoticeWindowMonths (extendedMonthsOpt : Option Nat) : Nat :=
  match extendedMonthsOpt with
  | none => 18
  | some m => min 36 m

def wodaCollectorNoticeTimely (declMonth noticeMonth : Nat)
    (extendedMonthsOpt : Option Nat) : Bool :=
  withinWindow declMonth noticeMonth (wodaCollectorNoticeWindowMonths extendedMonthsOpt)

/-- ss. 9(2) & 10: appearance / statement date cannot be earlier than 15 days after
publication of notice or requisition; s. 10 covers rents/profits for 3 preceding years. -/
def wodaAppearanceDateValid (noticeDay appearanceDay : Nat) : Bool :=
  afterWaitingPeriod noticeDay appearanceDay 15

def wodaS10RentsLookbackYears : Nat := 3

def woda18Text : StatutoryText :=
  { act := "Works of Defence Act, 1903 (VII of 1903)"
    citation := "Section 18(1) proviso"
    pdfFile := wodaPdf
    pdfPage := 13
    verbatim := "Provided that every such application shall be made,(a) if the person making it was present or represented before the Collector at the time when he made his award, within six weeks from the date of the Collector’s award; (b) in other cases, within six weeks of the receipt of the notice from the Collector under section 13, sub-section (2), or within six months from the date of the Collector’s award, whichever period shall first expire." }

def woda31Text : StatutoryText :=
  { act := "Works of Defence Act, 1903 (VII of 1903)"
    citation := "Section 31(2) second proviso"
    pdfFile := wodaPdf
    pdfPage := 16
    verbatim := "Provided, secondly, that no person who has received the amount otherwise than under protest shall be entitled to make any application under section 18:" }

/-- s. 18(1) proviso & s. 31(2) second proviso: Court reference application requires that
compensation was NOT accepted without protest; if present/represented, due within 6 weeks
(42 days) of award; if absent, due within BOTH 6 weeks (42 days) of receiving s. 13(2) notice
AND 6 months of award ("whichever period shall first expire"). -/
def wodaReferencePresentTimely (acceptedWithoutProtest : Bool)
    (awardDay appDay : Nat) : Bool :=
  (!acceptedWithoutProtest) && withinWindow awardDay appDay 42

def wodaReferenceAbsentTimely (acceptedWithoutProtest : Bool)
    (noticeDay appDay awardMonth appMonth : Nat) : Bool :=
  (!acceptedWithoutProtest) &&
  withinWindow noticeDay appDay 42 &&
  withinWindow awardMonth appMonth 6

/-- **s. 18(1)(b) "whichever first expires" strictness:** an absent applicant loses if EITHER
the 6-week post-notice clock OR the 6-month post-award clock has expired, and anyone who
accepted payment without protest is unconditionally barred under s. 31(2). -/
theorem woda_s18_s31_boundaries (d m : Nat) :
    wodaReferencePresentTimely false d (d + 42) = true ∧
    wodaReferencePresentTimely false d (d + 43) = false ∧
    wodaReferencePresentTimely true d d = false ∧
    wodaReferenceAbsentTimely false d (d + 42) m (m + 6) = true ∧
    wodaReferenceAbsentTimely false d (d + 43) m (m + 1) = false ∧
    wodaReferenceAbsentTimely false d (d + 1) m (m + 7) = false ∧
    wodaReferenceAbsentTimely true d d m m = false := by
  have h42 := withinWindow_boundary d 42
  have h6 := withinWindow_boundary m 6
  have h1 : withinWindow m (m + 1) 6 = true :=
    z_and_intro (decide_eq_true (z_le_add_right m 1))
      (decide_eq_true (Nat.add_le_add_left (by decide +kernel) m))
  have hd1 : withinWindow d (d + 1) 42 = true :=
    z_and_intro (decide_eq_true (z_le_add_right d 1))
      (decide_eq_true (Nat.add_le_add_left (by decide +kernel) d))
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, rfl⟩
  · unfold wodaReferencePresentTimely; exact h42.1
  · unfold wodaReferencePresentTimely; exact h42.2
  · unfold wodaReferenceAbsentTimely; exact z_and_intro h42.1 h6.1
  · unfold wodaReferenceAbsentTimely; rw [h42.2]; rfl
  · unfold wodaReferenceAbsentTimely; rw [hd1, h6.2]; rfl

def woda25_28Text : StatutoryText :=
  { act := "Works of Defence Act, 1903 (VII of 1903)"
    citation := "Sections 25 and 28"
    pdfFile := wodaPdf
    pdfPage := 15
    verbatim := "25. Rules as to amount of compensation.___(1) When the applicant has made a claim to compensation, pursuant to any notice given under section 9, the amount awarded to him by the Court shall not exceed the amount so claimed or be less than the amount awarded by the Collector under section 12. (2) When the applicant has refused to make such claim or has omitted without sufficient reason (to be allowed by the Judge) to make such claim, the amount awarded by the Court shall in no case exceed the amount awarded by the Collector. (3) When the applicant has omitted for a sufficient reason (to be allowed by the Judge) to make such claim, the amount awarded to him by the Court shall not be less than, and may exceed, the amount awarded by the Collector. | 28. Collector may be directed to pay interest on excess compensation. If the sum which, in the opinion of the Court, the Collector ought to have awarded as compensation is in excess of the sum which the Collector did award as compensation, the Court may direct that the Collector shall pay interest on such excess at the rate of six per centum per annum from the date of his award to the date of payment of such excess into Court." }

def woda34Text : StatutoryText :=
  { act := "Works of Defence Act, 1903 (VII of 1903)"
    citation := "Section 34"
    pdfFile := wodaPdf
    pdfPage := 17
    verbatim := "34. Payment of Interest. When the amount of any compensation awarded under this Act is not paid or deposited within fifteen days of making the award, the Collector shall pay the amount awarded with interest thereon at the rate of six per centum per annum from the date of the award until it is so paid or deposited." }

inductive WodaClaimPosture where
  | claimed (claimedRs : Nat)
  | refusedOrUnexcusedOmission
  | excusedOmission
  deriving DecidableEq, Repr

/-- s. 25(1)–(3): Court award bounds depending on whether the applicant filed a s. 9 claim. -/
def wodaCourtAwardLawful (posture : WodaClaimPosture)
    (collectorAwardRs courtAwardRs : Nat) : Bool :=
  match posture with
  | .claimed c => decide (collectorAwardRs ≤ courtAwardRs) && decide (courtAwardRs ≤ c)
  | .refusedOrUnexcusedOmission => decide (courtAwardRs ≤ collectorAwardRs)
  | .excusedOmission => decide (collectorAwardRs ≤ courtAwardRs)

/-- **s. 25(1)–(3) Collector-award invariance:** the Collector's own award is lawful under
s. 25(2) and s. 25(3), and also under s. 25(1) whenever the claim was at least the Collector's
award; only an unexcused non-claimant risks a Court reduction below the Collector's award. -/
theorem woda_s25_collector_award_bounds (coll claimed : Nat) (h : coll ≤ claimed) :
    wodaCourtAwardLawful (.claimed claimed) coll coll = true ∧
    wodaCourtAwardLawful .refusedOrUnexcusedOmission coll coll = true ∧
    wodaCourtAwardLawful .excusedOmission coll coll = true :=
  ⟨z_and_intro (decide_eq_true (Nat.le_refl coll)) (decide_eq_true h),
   decide_eq_true (Nat.le_refl coll),
   decide_eq_true (Nat.le_refl coll)⟩

/-- ss. 28 & 34: statutory interest rate is 6% per annum; mandatory under s. 34 once more than
15 days pass from award without payment or deposit. -/
def wodaStatutoryInterestPct : Nat := 6
def wodaPaymentGraceDays : Nat := 15

def wodaMandatoryInterestTriggered (paidOrDeposited : Bool)
    (awardDay checkDay : Nat) : Bool :=
  (!paidOrDeposited) && !withinWindow awardDay checkDay wodaPaymentGraceDays

def woda36Text : StatutoryText :=
  { act := "Works of Defence Act, 1903 (VII of 1903)"
    citation := "Section 36"
    pdfFile := wodaPdf
    pdfPage := 18
    verbatim := "shall be punishable with imprisonment for a term which may extend to one month, or with fine which may extend to fifty rupees, or with both, and, in the case of a continuing offence, with an additional fine which may extend to five rupees for every day after the first in regard to which he is convicted of having persisted in the offence;" }

def woda41Text : StatutoryText :=
  { act := "Works of Defence Act, 1903 (VII of 1903)"
    citation := "Section 41"
    pdfFile := wodaPdf
    pdfPage := 19
    verbatim := "41. Notice in case of suits for anything done in pursuance of Act. No suit or other proceeding shall be commenced or prosecuted against any person for anything done in pursuance of this Act, without giving to such person a month’s previous notice in writing of the intended proceeding, and of the cause thereof, nor after tender of sufficient amends." }

/-- s. 36: imprisonment ≤ 1 month, or fine ≤ Rs. 50, or both, plus continuing fine
≤ Rs. 5/day after the first day; s. 41: 1 month's prior notice and no sufficient amends. -/
def wodaS36BaseBand : SentenceBand :=
  { minMonths := 0, maxMonths := 1, minFineRs := 0, maxFineRs := some 50, mode := .eitherOrBoth }

def wodaS36ContinuingFineLawful (contFineRs daysAfterFirst : Nat) : Bool :=
  decide (contFineRs ≤ 5 * daysAfterFirst)

def wodaSuitPermitted (sufficientAmendsTendered : Bool) (noticeMonth suitMonth : Nat) : Bool :=
  (!sufficientAmendsTendered) && afterWaitingPeriod noticeMonth suitMonth 1

theorem woda_clocks_and_penalties_boundaries (d m : Nat) :
    wodaDwellingEntryLawful false d (d + 7) = true ∧
    wodaDwellingEntryLawful false d (d + 6) = false ∧
    wodaDwellingEntryLawful true d d = true ∧
    wodaCollectorNoticeTimely m (m + 18) none = true ∧
    wodaCollectorNoticeTimely m (m + 19) none = false ∧
    wodaCollectorNoticeTimely m (m + 36) (some 48) = true ∧
    wodaCollectorNoticeTimely m (m + 37) (some 48) = false ∧
    wodaAppearanceDateValid d (d + 15) = true ∧
    wodaAppearanceDateValid d (d + 14) = false ∧
    wodaMandatoryInterestTriggered false d (d + 15) = false ∧
    wodaMandatoryInterestTriggered false d (d + 16) = true ∧
    sentenceLawful wodaS36BaseBand 1 50 = true ∧
    sentenceLawful wodaS36BaseBand 2 0 = false ∧
    sentenceLawful wodaS36BaseBand 0 51 = false ∧
    wodaS36ContinuingFineLawful 25 5 = true ∧
    wodaS36ContinuingFineLawful 26 5 = false ∧
    wodaSuitPermitted false m (m + 1) = true ∧
    wodaSuitPermitted false m m = false ∧
    wodaSuitPermitted true m (m + 2) = false := by
  have h7 := afterWaitingPeriod_boundary d 7 (by decide +kernel)
  have h15 := afterWaitingPeriod_boundary d 15 (by decide +kernel)
  have h18 := withinWindow_boundary m 18
  have h36 := withinWindow_boundary m 36
  have hw15 := withinWindow_boundary d 15
  have h1 := afterWaitingPeriod_boundary m 1 (by decide +kernel)
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_, h15.1, h15.2, ?_, ?_,
          rfl, rfl, rfl, rfl, rfl, h1.1, ?_, rfl⟩
  · unfold wodaDwellingEntryLawful; exact h7.1
  · unfold wodaDwellingEntryLawful; exact h7.2
  · unfold wodaCollectorNoticeTimely wodaCollectorNoticeWindowMonths; exact h18.1
  · unfold wodaCollectorNoticeTimely wodaCollectorNoticeWindowMonths; exact h18.2
  · unfold wodaCollectorNoticeTimely wodaCollectorNoticeWindowMonths; exact h36.1
  · unfold wodaCollectorNoticeTimely wodaCollectorNoticeWindowMonths; exact h36.2
  · unfold wodaMandatoryInterestTriggered wodaPaymentGraceDays; rw [hw15.1]; rfl
  · unfold wodaMandatoryInterestTriggered wodaPaymentGraceDays; rw [hw15.2]; rfl
  · unfold wodaSuitPermitted afterWaitingPeriod
    rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self m))]
    rfl

/-! ## 8. Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)

*Primary-source findings:*
- **Board composition & tenure:** Art. 12(1) (PDF p. 7) states only `"such number of Directors
  as the Federal Government may think fit to appoint"` (one appointed Chairman) and delegates
  Directors' terms of office to rules under Art. 48(2)(h) (PDF p. 19); the Order fixes NO
  numeric Board size or Director tenure. Art. 47(1) (p. 19) allows a transitional trustee
  supervision Board of `"one or more members"`.
- **Compensation Tribunal clock:** Art. 39(3) (p. 16) delegates the Tribunal reference period
  to rules (`"within such time as may be prescribed by rules"`, Art. 48(2)(m)).
- **Offence ceilings:** Art. 44 (p. 18) fixes only trial forum (`Magistrate of the first
  class`); the Order itself contains NO substantive offence penalty ceilings. -/

def lin12Text : StatutoryText :=
  { act := "Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)"
    citation := "Article 12(1)"
    pdfFile := linPdf
    pdfPage := 7
    verbatim := "12. Constitution of Corporation.__ (1) A Corporation shall consist of such number of Directors as the Federal Government may think fit to appoint; and one of the Directors shall be appointed by the Federal Government to be the Chairman of the Corporation." }

def lin39_3Text : StatutoryText :=
  { act := "Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)"
    citation := "Article 39(3)"
    pdfFile := linPdf
    pdfPage := 16
    verbatim := "(3) If the amount so offered is not acceptable to the insurer, he may, within such time as may be prescribed by rules, have the matter referred to the Tribunal for decision." }

def lin44Text : StatutoryText :=
  { act := "Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)"
    citation := "Article 44"
    pdfFile := linPdf
    pdfPage := 18
    verbatim := "44. Cognizance of offences. No court inferior to that of a Magistrate of the first class shall try any offence punishable under this Order." }

def lin47Text : StatutoryText :=
  { act := "Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)"
    citation := "Article 47(1)"
    pdfFile := linPdf
    pdfPage := 19
    verbatim := "47. Constitution of a Broad. (1) The Federal Government may constitute a board consisting of one or more members to guide, coordinate and supervise the activities of trustee" }

/-- Art. 12(1) & Art. 47(1): at least 1 Director (since one must be Chairman) for a
Corporation, and at least 1 member for the transitional trustee-supervision Board. -/
def linBoardSizeValid (members : Nat) : Bool := decide (1 ≤ members)

def lin10_12Text : StatutoryText :=
  { act := "Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)"
    citation := "Article 10 proviso"
    pdfFile := linPdf
    pdfPage := 6
    verbatim := "Provided that nothing contained in this Article shall apply to any employee who has, by notice in writing given within ten days of the specified date, intimated to the trustee his intention not to continue in employment." }

def lin18_19Text : StatutoryText :=
  { act := "Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)"
    citation := "Article 18(3)"
    pdfFile := linPdf
    pdfPage := 10
    verbatim := "(3) Where at any time before the expiration of six months from the appointed date a question arises under this Article or under any rules made thereunder as to whether any property is or was held or used by the insurer for the purposes of his life insurance business, the question shall be referred to the Tribunal for decision." }

def lin19_2Text : StatutoryText :=
  { act := "Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)"
    citation := "Article 19(2)"
    pdfFile := linPdf
    pdfPage := 11
    verbatim := "if the alteration is not acceptable to any employee, the Corporation may terminate his employment by giving him compensation equivalent to three months’ remuneration unless the contract of service with such employee provides for a shorter notice of termination." }

def lin22_1Text : StatutoryText :=
  { act := "Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)"
    citation := "Article 22(1)"
    pdfFile := linPdf
    pdfPage := 12
    verbatim := "Where an insurer whose life insurance business has been transferred to and vested in a Corporation under this Order has, at any time within fifteen years preceding the appointed date,-" }

def lin34_50Text : StatutoryText :=
  { act := "Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)"
    citation := "Article 34(1) and (4)"
    pdfFile := linPdf
    pdfPage := 15
    verbatim := "34. Repatriation of assets and liabilities in the case of foreign insurers in certain cases.__(1) Any insurer incorporated outside Pakistan may, within six months of the appointed date, make an application to the Federal Government | computed as at the 31st December, 1971, in accordance with the basis prescribed by the Controller of Insurance under sub-section (7) of section 13 of the Act, or the basis used by the actuary of an insurer to calculate the last valuation of liabilities of the insurer, whichever is higher." }

def lin50Text : StatutoryText :=
  { act := "Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)"
    citation := "Article 50 proviso"
    pdfFile := linPdf
    pdfPage := 21
    verbatim := "Provided that no such power shall be exercised after the expiry of one year from the commencement of this Order." }

/-- Arts. 10, 18(3), 19(2), 22(1), 34(1)/(4), 50: employee opt-out (10 days), severance
(`min 3 contractNoticeMonths` months' remuneration), composite property & foreign repatriation
references (6 months), clawback look-back (15 years), foreign liability valuation (`max` of
Controller & actuary bases), and removal-of-difficulties sunset (1 year). -/
def linEmployeeOptOutTimely (specDay noticeDay : Nat) : Bool := withinWindow specDay noticeDay 10
def linSeveranceMonths (contractNoticeMonths : Option Nat) : Nat :=
  match contractNoticeMonths with
  | none => 3
  | some n => min 3 n
def linCompositeDisputeTimely (appointedMonth refMonth : Nat) : Bool :=
  withinWindow appointedMonth refMonth 6
def linClawbackWithinLookback (txYear appointedYear : Nat) : Bool :=
  withinWindow txYear appointedYear 15
def linForeignRepatriationTimely (appointedMonth appMonth : Nat) : Bool :=
  withinWindow appointedMonth appMonth 6
def linForeignLiabilityValuation (controllerBasis actuaryBasis : Nat) : Nat :=
  max controllerBasis actuaryBasis
def linRemovalOfDifficultiesTimely (commenceYear orderYear : Nat) : Bool :=
  withinWindow commenceYear orderYear 1

def lin29_31Text : StatutoryText :=
  { act := "Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)"
    citation := "Articles 29 and 31"
    pdfFile := linPdf
    pdfPage := 14
    verbatim := "29. Actuarial valuation. A Corporation shall, once at least in every two years, cause an investigation to be made by actuaries into the financial condition of the business of the Corporation, including a valuation of the liabilities of the Corporation and submit the report of the actuaries to the Federal Government. | 31. Surplus how to be utilized. If as a result of any investigation undertaken by a corporation under Article 29 any surplus emerges, ninety seven and half per cent of such surplus shall be allocated to or reserved for the policy-holders of the Corporation and the remainder may be utilized for such purposes and in such manner as the Federal Government may determine." }

/-- Art. 29: mandatory actuarial valuation at least once in every 2 years. -/
def linActuarialValuationIntervalYears : Nat := 2

def linActuarialValuationTimely (prevYear currYear : Nat) : Bool :=
  withinWindow prevYear currYear linActuarialValuationIntervalYears

/-- Art. 31: flagship State Life surplus split — 97.5% (`39/40`) of emerging actuarial surplus
allocated to or reserved for policyholders and the remaining 2.5% (`1/40`) utilized for such
purposes and in such manner as the Federal Government may determine (exact cross-multiplied
whole-rupee integer equalities, which require `surplus` to be divisible by 40 for an exact
whole-unit solution without rounding). -/
def linSurplusSplitLawful (surplus policyHolderShare govtShare : Nat) : Bool :=
  decide (policyHolderShare + govtShare = surplus) &&
  decide (40 * policyHolderShare = 39 * surplus) &&
  decide (40 * govtShare = surplus)

/-- **Art. 31 exact 39:1 ratio:** policyholders' 97.5% allocation is exactly thirty-nine times
the 2.5% remainder to be utilized for such purposes as the Federal Government may determine
(`policyHolderShare = 39 * govtShare`). -/
theorem lin_art31_policyholders_thirty_nine_times_govt {s ph g : Nat}
    (h : linSurplusSplitLawful s ph g = true) :
    ph = 39 * g := by
  have hph : 40 * ph = 39 * s := of_decide_eq_true (z_and_right (z_and_left h))
  have hg : 40 * g = s := of_decide_eq_true (z_and_right h)
  have h40 : 40 * ph = 40 * (39 * g) := by
    rw [hph, ← hg, ← Statutes.z_mul_assoc, Nat.mul_comm 39 40, Statutes.z_mul_assoc]
  have hle1 : ph ≤ 39 * g :=
    z_le_of_mul_le_mul_left (by decide +kernel : 0 < 40) (Nat.le_of_eq h40)
  have hle2 : 39 * g ≤ ph :=
    z_le_of_mul_le_mul_left (by decide +kernel : 0 < 40) (Nat.le_of_eq h40.symm)
  exact Nat.le_antisymm hle1 hle2

def linSchPart1Text : StatutoryText :=
  { act := "Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)"
    citation := "The Schedule, Part I, Paragraphs 1 and 2(2)"
    pdfFile := linPdf
    pdfPage := 22
    verbatim := "1.___ The compensation to be given to an insurer having a share capital, other than an insurer incorporated outside Pakistan shall, at his option, be___ (i) twenty times the allocation to the shareholders from the annual average surplus, multiplied by a figure referred to in paragraph 3, or (ii) the amount of the paid-up capital of the insurer: Provided that, if the liability to the holders of life insurance policies as at the 31st December, 1970, computed on the basis laid down by the Controller of Insurance under sub-section (7) of section 13 of the Act exceeds the life fund as shown in the accounts maintained in accordance with the Third Schedule to the Act as at that date, the compensation payable should be reduced by an amount equal to the difference as at that date between such liability and the life fund. | (i) not less than six years in the case of an insurer carrying on life insurance business since before the 1st January, 1966, in respect of which there has been actuarial investigation for not less than two periods; and (ii) not less than three years in the case of an insurer who commenced life insurance business on or after the 1st January, 1966, in respect of which there has been actuarial investigation for one or more periods." }

def linSchPart2_3Text : StatutoryText :=
  { act := "Life Insurance (Nationalisation) Order, 1972 (P.O. 10 of 1972)"
    citation := "The Schedule, Paragraphs 4, 5 and 6"
    pdfFile := linPdf
    pdfPage := 23
    verbatim := "4. For the purpose of clause (i) paragraph I, the actual allocation to shareholders shall be deemed to be 5% of such surplus if the actual allocation is less than 5% | 5. The compensation to be given to an insurer having no share capital shall be two times the annual average surplus as computed in the manner laid down in paragraph 2 | 6. The compensation to be given to an insurer incorporated outside Pakistan whose paid-up capital is held outside Pakistan shall be twenty times the allocation to the shareholders from the annual average surplus, as computed in the manner laid down in paragraph 2." }

/-- Schedule Para 2(2): checks the statutory minimum-period floor for an aggregate actuarial
investigation period (≥ 6 years covering ≥ 2 periods if carrying on business before 1 Jan 1966;
≥ 3 years covering ≥ 1 period if commenced on or after 1 Jan 1966). Note that Para 2(2) (as
amended by Act LXVII of 1973) selects *the minimum* such period ending on the latest possible
date coincident with or earlier than 31 Dec 1970; this predicate checks the lower-bound floor
only, not minimality over candidate valuation dates. -/
def linInvestigationPeriodValid (commencedBeforeJan1_1966 : Bool)
    (yearsCovered investigationPeriods : Nat) : Bool :=
  if commencedBeforeJan1_1966 then
    decide (6 ≤ yearsCovered) && decide (2 ≤ investigationPeriods)
  else
    decide (3 ≤ yearsCovered) && decide (1 ≤ investigationPeriods)

/-- Schedule Part I Para 1(i) & Para 4: the unscaled `20 × deemedShareholderAlloc` base
component equals `max (20 * actualShareholderAlloc) annualAvgSurplus` because Para 4 deems any
allocation below `5%` (`1/20`) of surplus to be `5%`, and `20 × 5% = 100%`. (The Para 3
business-in-force proportion multiplier in Para 1(i) and the insurer's alternative Para 1(ii)
paid-up life capital option are quoted verbatim in `linSchPart1Text` and are external to this
base helper.) `linApplyLifeFundDeficit` models the Para 1 proviso reduction of any gross
compensation figure by `policyLiability1970 - lifeFund1970` (zero when liabilities do not
exceed the life fund). -/
def linPart1DeemedTwentyX (annualAvgSurplus actualShareholderAlloc : Nat) : Nat :=
  max (20 * actualShareholderAlloc) annualAvgSurplus

def linApplyLifeFundDeficit (grossComp policyLiability1970 lifeFund1970 : Nat) : Nat :=
  grossComp - (policyLiability1970 - lifeFund1970)

/-- Schedule Part II Para 5 (no share capital): `2 × annualAvgSurplus`.
Schedule Part III Para 6 (foreign insurer): `20 × shareholderAlloc`. -/
def linMutualCompensation (annualAvgSurplus : Nat) : Nat := 2 * annualAvgSurplus
def linForeignInsurerCompensation (shareholderAlloc : Nat) : Nat := 20 * shareholderAlloc

/-- **Schedule Para 1 & 4 floor theorem:** applying the 5% deemed shareholder allocation floor
ensures `20 × deemedShareholderAlloc` is NEVER less than `100%` of the annual average surplus,
equals `surplus` whenever `20 * alloc ≤ surplus`, equals `20 * alloc` otherwise, and the Para 1
proviso reduces compensation by zero whenever the life fund covers policy liabilities. -/
theorem lin_schedule_compensation_invariants (surplus alloc gross liab fund : Nat)
    (hcov : liab ≤ fund) :
    surplus ≤ linPart1DeemedTwentyX surplus alloc ∧
    (20 * alloc ≤ surplus → linPart1DeemedTwentyX surplus alloc = surplus) ∧
    (surplus ≤ 20 * alloc → linPart1DeemedTwentyX surplus alloc = 20 * alloc) ∧
    linApplyLifeFundDeficit gross liab fund = gross := by
  refine ⟨Statutes.z_le_max_right (20 * alloc) surplus, ?_, ?_, ?_⟩
  · intro hle
    unfold linPart1DeemedTwentyX
    rw [Nat.max_def, if_pos hle]
  · intro hge
    unfold linPart1DeemedTwentyX
    rw [Nat.max_def]
    by_cases hle : 20 * alloc ≤ surplus
    · rw [if_pos hle]; exact Nat.le_antisymm hge hle
    · rw [if_neg hle]
  · unfold linApplyLifeFundDeficit
    rw [z_sub_eq_zero_of_le hcov, Nat.sub_zero]

theorem lin_all_boundaries (d m y : Nat) :
    linEmployeeOptOutTimely d (d + 10) = true ∧ linEmployeeOptOutTimely d (d + 11) = false ∧
    linSeveranceMonths none = 3 ∧ linSeveranceMonths (some 1) = 1 ∧
    linSeveranceMonths (some 6) = 3 ∧
    linCompositeDisputeTimely m (m + 6) = true ∧ linCompositeDisputeTimely m (m + 7) = false ∧
    linClawbackWithinLookback y (y + 15) = true ∧ linClawbackWithinLookback y (y + 16) = false ∧
    linForeignRepatriationTimely m (m + 6) = true ∧
    linActuarialValuationTimely y (y + 2) = true ∧ linActuarialValuationTimely y (y + 3) = false ∧
    linSurplusSplitLawful 4000 3900 100 = true ∧
    linSurplusSplitLawful 4000 3899 101 = false ∧
    linInvestigationPeriodValid true 6 2 = true ∧ linInvestigationPeriodValid true 5 2 = false ∧
    linInvestigationPeriodValid false 3 1 = true ∧ linInvestigationPeriodValid false 2 1 = false ∧
    linPart1DeemedTwentyX 1000 30 = 1000 ∧ linPart1DeemedTwentyX 1000 80 = 1600 ∧
    linMutualCompensation 500 = 1000 ∧ linForeignInsurerCompensation 50 = 1000 ∧
    linRemovalOfDifficultiesTimely y (y + 1) = true ∧
    linRemovalOfDifficultiesTimely y (y + 2) = false :=
  ⟨(withinWindow_boundary d 10).1, (withinWindow_boundary d 10).2,
   rfl, rfl, rfl,
   (withinWindow_boundary m 6).1, (withinWindow_boundary m 6).2,
   (withinWindow_boundary y 15).1, (withinWindow_boundary y 15).2,
   (withinWindow_boundary m 6).1,
   (withinWindow_boundary y 2).1, (withinWindow_boundary y 2).2,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   (withinWindow_boundary y 1).1, (withinWindow_boundary y 1).2⟩

/-! ## 9. War Risks Insurance Ordinance, 1971 (XXXII of 1971)

*Primary-source findings:*
- Rupee thresholds for compulsory insurance (ss. 8(2)(i), 9(1), 10) and liability/deductible
  percentages (s. 4(2)(a)–(b)) are delegated to Federal Government Gazette notifications and
  Schemes rather than fixed in the Ordinance itself.
- s. 18(3) (PDF p. 11) prescribes `"imprisonment which may extend to two years, or with fine
  which may extend to one thousand rupees"` **without** `"or with both"` — strictly disjunctive
  (`.eitherNotBoth`). -/

def wrio2cdText : StatutoryText :=
  { act := "War Risks Insurance Ordinance, 1971 (XXXII of 1971)"
    citation := "Section 2(c)–(d)"
    pdfFile := wrioPdf
    pdfPage := 3
    verbatim := "“factory” means any premises including the precincts thereof where-on twenty or more workers are working, or were working on any day of the preceding twelve months, and in any part of which a manufacturing process is being carried on, with the aid of power, or is ordinarily so carried on, but does not include a mine subject to the operation of the Mines Act, 1923; | “factory buildings” includes all buildings comprised in the factory and such other buildings including residential buildings for staff and workmen, hospitals and welfare centres within a radius of two miles from the main factory building as are in the same ownership or occupation as the factory and are used for the purpose of the factory;" }

/-- s. 2(c)–(d): statutory factory threshold (≥ 20 workers on any day in preceding 12 months,
with aid of power, excluding Mines Act 1923 mines) and 2-mile radius for ancillary factory
buildings. -/
def wrioIsFactory (maxWorkersLast12Months : Nat) (usesPower isMinesActMine : Bool) : Bool :=
  decide (20 ≤ maxWorkersLast12Months) && usesPower && (!isMinesActMine)

def wrioAncillaryBuildingCovered (distanceMiles : Nat)
    (sameOwnerOrOccupier usedForFactory : Bool) : Bool :=
  decide (distanceMiles ≤ 2) && sameOwnerOrOccupier && usedForFactory

def wrio4_5Text : StatutoryText :=
  { act := "War Risks Insurance Ordinance, 1971 (XXXII of 1971)"
    citation := "Section 4(2)(a)–(b)"
    pdfFile := wrioPdf
    pdfPage := 6
    verbatim := "that me liability of the Federal Government as insurer shall hot exceed such percentage of insurable value of the goods or property as may be prescribed in relation to any goods or property or any class of goods or property; (b) that in respect of each claim the issued shall bear such percentage of loss or damage as maybe prescribed in relation to any goods or property or any class of goods or property, or such other amount as may be fixed with reference to the insurable value of prescribed scale, whichever is greater;" }

def wrio5bText : StatutoryText :=
  { act := "War Risks Insurance Ordinance, 1971 (XXXII of 1971)"
    citation := "Section 5(b)(ii)"
    pdfFile := wrioPdf
    pdfPage := 7
    verbatim := "(ii) compensation, within the aforesaid limits, for the loss in value ascertained on the basis of values and prices ruling at the time at which the policy of insurance was taken out, or at which the loss occurred, whichever is less, suffered by the property as a result of the damage, after due allowance has been made for depreciation during the current period of insurance cover;" }

/-- s. 4(2)(b): insured's deductible per claim is `max pctLossRs fixedScaleRs`.
s. 5(b)(ii): compensation ceiling for **loss in value suffered by the property as a result of
the damage** (not total property value except on a total loss), ascertained on values/prices
ruling at policy date (`valueAtPolicyDateRs`) or at loss date (`valueAtLossDateRs`), whichever
is less, less depreciation during the current period of insurance cover (and within the overall
liability limit under s. 4(2)(a), as an alternative to the Federal Government's s. 5(b)(i)
restoration-cost option). -/
def wrioInsuredDeductibleRs (pctLossRs fixedScaleRs : Nat) : Nat :=
  max pctLossRs fixedScaleRs

def wrioPropertyCompensationCapRs (valueAtPolicyDateRs valueAtLossDateRs depreciationRs : Nat) :
    Nat :=
  min valueAtPolicyDateRs valueAtLossDateRs - depreciationRs

/-- **s. 4(2)(b) & s. 5(b)(ii) dual valuation bounds:** the insured's deductible is never below
either the percentage or fixed floor, and s. 5(b)(ii) loss-in-value compensation never exceeds
the ascertained loss in value at policy-date prices OR at loss-date prices. -/
theorem wrio_s5_comp_le_both_dates (pct fixed vPol vLoss dep : Nat) :
    pct ≤ wrioInsuredDeductibleRs pct fixed ∧
    fixed ≤ wrioInsuredDeductibleRs pct fixed ∧
    wrioPropertyCompensationCapRs vPol vLoss dep ≤ vPol ∧
    wrioPropertyCompensationCapRs vPol vLoss dep ≤ vLoss :=
  ⟨Statutes.z_le_max_left pct fixed,
   Statutes.z_le_max_right pct fixed,
   Nat.le_trans (Nat.sub_le _ _) (Statutes.z_min_le_left vPol vLoss),
   Nat.le_trans (Nat.sub_le _ _) (Statutes.z_min_le_right vPol vLoss)⟩

def wrio8_9Text : StatutoryText :=
  { act := "War Risks Insurance Ordinance, 1971 (XXXII of 1971)"
    citation := "Sections 8(2)(i) and 9(1)"
    pdfFile := wrioPdf
    pdfPage := 8
    verbatim := "(i) to goods insurable under this Ordinance, other than goods in transit referred to in sub-clause (ii) of clause (h) of section 2, if and so long as the value of such goods does not exceed such amount as the Federal Government may, by notification in the official Gazette, specify in this behalf; | 9.Compulsory insurance of factories.-(1) Every owner of a factory or a factory under construction exceeding in value such amount as the Federal Government may, by notification in the official Gazette, specify in this behalf, except a factory belonging to the Federal Government or a Provincial Government or a factory exempted under sub-section (2), shall, by such date as the Federal Government may, by a like notification, specify in this behalf; take out a policy of insurance, against war risks issued in accordance with the Scheme whereby he is insured in respect of all property which appertains to the factory for a sum not less than the insurable value of such property:" }

def wrio10_13Text : StatutoryText :=
  { act := "War Risks Insurance Ordinance, 1971 (XXXII of 1971)"
    citation := "Sections 10 and 13"
    pdfFile := wrioPdf
    pdfPage := 9
    verbatim := "10. Compulsory insurance of buildings. Every company which owns a building, or a building under construction exceeding in value such amount as the Federal Government may, by notification in the official Gazette, specify in this behalf, shall | take out a policy of insurance against war risks issued in accordance with the Scheme whereby the owner is insured in respect of all property insurable under this Ordinance which appertains to the building for a sum not less than the insurable value of such property. | 13. Penalty for contravention of sections 8, 9, or section 10. Whoever contravenes the provisions of section 8, section 9 or section 10 or, having taken out a policy of insurance, fails to pay any instalment of premium thereon which is subsequently due shall be liable to pay, in addition to the premium due from him, a surcharge equal to twenty per cent of the premium so due as also interest at the rate of one per cent per annum above bank rate calculated at monthly rates:" }

/-- s. 8(2)(i): compulsory goods insurance applies without a value threshold to insurable
goods in transit (subject to the s. 2(h)(ii) proviso, under which goods carried in **goods
vehicles, barges, and inland steamers** receive no insurance cover unless a Federal Government
notification is issued in that behalf, and excluding ships that sailed before the Ordinance
came into force), and to other insurable goods whenever `goodsValueRs > notifiedThresholdRs`
(not exempted under s. 8(2)(ii)). -/
def wrioGoodsInsuranceCompulsory (isGoodsInTransit isExemptDesc : Bool)
    (goodsValueRs notifiedThresholdRs : Nat) : Bool :=
  (!isExemptDesc) && (isGoodsInTransit || decide (notifiedThresholdRs < goodsValueRs))

/-- s. 9(1) & s. 10: compulsory insurance coverage adequacy requires `sumInsured ≥ insurableValue`;
s. 10 applies to company-owned buildings exceeding the notified threshold. -/
def wrioFactoryInsuranceRequired (isGovtFactory isExemptCorp : Bool)
    (factoryValueRs notifiedThresholdRs : Nat) : Bool :=
  (!isGovtFactory) && (!isExemptCorp) && decide (notifiedThresholdRs < factoryValueRs)

def wrioBuildingInsuranceRequired (ownerIsCompany : Bool)
    (buildingValueRs notifiedThresholdRs : Nat) : Bool :=
  ownerIsCompany && decide (notifiedThresholdRs < buildingValueRs)

def wrioPolicyCoverageAdequate (insurableValueRs sumInsuredRs : Nat) : Bool :=
  decide (insurableValueRs ≤ sumInsuredRs)

/-- s. 13: default surcharge equals 20% (`1/5`) of overdue premium, plus annual interest rate
`bankRatePct + 1`% calculated at monthly rates (exact cross-multiplied whole-rupee surcharge
relation `5 * surchargeRs = premiumDueRs`, which requires `premiumDueRs` divisible by 5 for an
exact whole-rupee solution without rounding). Note the s. 13 proviso: the Federal Government
may, by order in writing, waive recovery of whole or part of the surcharge and interest where
default was due to destitution or circumstances beyond the defaulter's control. -/
def wrioS13SurchargeExact (premiumDueRs surchargeRs : Nat) : Bool :=
  decide (5 * surchargeRs = premiumDueRs)

def wrioS13DefaultInterestPct (bankRatePct : Nat) : Nat := bankRatePct + 1

def wrio18Text : StatutoryText :=
  { act := "War Risks Insurance Ordinance, 1971 (XXXII of 1971)"
    citation := "Section 18(2)–(3)"
    pdfFile := wrioPdf
    pdfPage := 11
    verbatim := "(2) Whoever wilfully obstruct any person in the exercise of his powers under sub-section (1) or fails without reasonable cause to comply with anything required of him thereunder shall, in respect of each such obstruction or failure, be punishable with fine which may extend to five thousand rupees and with a further fine 'which may extend to one thousand rupees for every day after the first during which the obstruction or failure continues. (3) Whoever, in purporting to comply with his obligations under sub-section (1), knowingly or recklessly makes a statement false in material particular, shall be punishable with imprisonment which may extend to two years, or with fine which may extend to one thousand rupees." }

def wrio19_21Text : StatutoryText :=
  { act := "War Risks Insurance Ordinance, 1971 (XXXII of 1971)"
    citation := "Sections 19(2) and 21"
    pdfFile := wrioPdf
    pdfPage := 12
    verbatim := "(2) Whoever contravenes the provisions of sub-section (1) shall be punishable with fine which may extend to five thousand rupees and with a further fine which may extend to one thousand rupees for every day after the first during which the contravention continues. | 21. Limitation of prosecution. No prosecution for any offence punishable under this Ordinance shall be instituted against any person except by, or with the sanction of, the Federal Government or an authority authorised by it in this behalf." }

/-- ss. 18(2) & 19(2): fine ≤ Rs. 5,000 + continuing fine ≤ Rs. 1,000/day after first.
s. 18(3): strictly disjunctive — imprisonment ≤ 24 months OR fine ≤ Rs. 1,000 (NO `"or with
both"` in statutory text!). -/
def wrioObstructionOrUnauthorizedFineLawful (baseFine contFine daysAfterFirst : Nat) : Bool :=
  continuingFineLawful 5000 1000 baseFine contFine daysAfterFirst

def wrioS18_3FalseStatementBand : SentenceBand :=
  { minMonths := 0, maxMonths := 24, minFineRs := 0, maxFineRs := some 1000,
    mode := .eitherNotBoth }

/-- **s. 18(3) strict disjunction:** combining positive imprisonment AND positive fine is
unlawful under the text of s. 18(3), which omits `"or with both"`. -/
theorem wrio_s18_3_forbids_combined_sentence {m f : Nat} (hm : 0 < m) (hf : 0 < f) :
    sentenceLawful wrioS18_3FalseStatementBand m f = false := by
  unfold sentenceLawful wrioS18_3FalseStatementBand
  have hm0 : m ≠ 0 := Nat.ne_of_gt hm
  have hf0 : f ≠ 0 := Nat.ne_of_gt hf
  rw [decide_eq_false hf0, decide_eq_false hm0]
  cases decide (0 < m) <;> rfl

theorem wrio_all_boundaries :
    wrioIsFactory 20 true false = true ∧ wrioIsFactory 19 true false = false ∧
    wrioIsFactory 50 false false = false ∧ wrioIsFactory 50 true true = false ∧
    wrioAncillaryBuildingCovered 2 true true = true ∧
    wrioAncillaryBuildingCovered 3 true true = false ∧
    wrioGoodsInsuranceCompulsory true false 0 50000 = true ∧
    wrioGoodsInsuranceCompulsory false false 50000 50000 = false ∧
    wrioGoodsInsuranceCompulsory false false 50001 50000 = true ∧
    wrioBuildingInsuranceRequired false 1000000 10000 = false ∧
    wrioBuildingInsuranceRequired true 10001 10000 = true ∧
    wrioS13SurchargeExact 500 100 = true ∧ wrioS13SurchargeExact 500 99 = false ∧
    wrioS13DefaultInterestPct 8 = 9 ∧
    wrioObstructionOrUnauthorizedFineLawful 5000 3000 3 = true ∧
    wrioObstructionOrUnauthorizedFineLawful 5001 0 0 = false ∧
    sentenceLawful wrioS18_3FalseStatementBand 24 0 = true ∧
    sentenceLawful wrioS18_3FalseStatementBand 25 0 = false ∧
    sentenceLawful wrioS18_3FalseStatementBand 0 1000 = true ∧
    sentenceLawful wrioS18_3FalseStatementBand 0 1001 = false ∧
    sentenceLawful wrioS18_3FalseStatementBand 1 1 = false := by
  decide +kernel

/-! ## 10. War Injuries (Compensation Insurance) Act, 1943 (XXIII of 1943)

Extends to the whole of Pakistan (s. 1(2), PDF p. 3). Note that s. 14(3) (p. 10) delegates the
appeal period against an evaded-premium determination to rules made under s. 20(2)(g). -/

def wicia2egText : StatutoryText :=
  { act := "War Injuries (Compensation Insurance) Act, 1943 (XXIII of 1943)"
    citation := "Section 2(e) proviso and (g) proviso"
    pdfFile := wiciaPdf
    pdfPage := 4
    verbatim := "Provide that every injury specified in items 2 to 9 of the First Schedule shall be deemed to result in permanent partial disablement; | Provided that permanent total disablement shall be deemed to result from the permanent total loss of the sight of both eyes or from an injury specified in item 1 of the First Schedule or from any combination of injuries specified in items 2 to 9 of the First Schedule where the aggregate percentage of disability as specified in that Schedule against those injuries amounts to one hundred percent." }

def wiciaSch1aText : StatutoryText :=
  { act := "War Injuries (Compensation Insurance) Act, 1943 (XXIII of 1943)"
    citation := "The First Schedule, Items 1–7"
    pdfFile := wiciaPdf
    pdfPage := 12
    verbatim := "1 Loss of two or more limbs. Lunacy. Jacksonian epilepsy. Very severe facial disfigurement. 100 2 Loss of right arm above or at the elbow. 90 3 Severe facial disfigurement. Total loss of speech. Loss of left arm above or at the elbow. Loss of right arm below the elbow. Loss of leg at or above the knee. 70 4 Loss of left arm below the elbow. Loss of leg below the knee. Permanent total loss of hearing. 60 5 Loss of one eye. Loss of right thumb or four fingers of right hand. 50 6 Loss of all toes of both feet above knuckle. Loss of left thumb or four fingers of left/ hand or three fingers of right hand. 40 7 Loss of all toes of one foot above knuckle. Loss of all toes of both feet at or below knuckle. 30" }

def wiciaSch1bText : StatutoryText :=
  { act := "War Injuries (Compensation Insurance) Act, 1943 (XXIII of 1943)"
    citation := "The First Schedule, Items 8–9"
    pdfFile := wiciaPdf
    pdfPage := 13
    verbatim := "8 Limited restriction of movement of joints through injury without penetration, limited functions of limb through fracture. Loss of two fingers of either hand. 20 | 9 | Loss of one phalanx of thumb. Loss of index finger. 10 Loss of great toe." }

inductive WiciaScheduleItem where
  | item1 | item2 | item3 | item4 | item5 | item6 | item7 | item8 | item9
  deriving DecidableEq, Repr

/-- First Schedule: statutory percentage of disability for each of the 9 scheduled items. -/
def wiciaScheduleDisabilityPct : WiciaScheduleItem → Nat
  | .item1 => 100
  | .item2 => 90
  | .item3 => 70
  | .item4 => 60
  | .item5 => 50
  | .item6 => 40
  | .item7 => 30
  | .item8 => 20
  | .item9 => 10

def wiciaSumPct : List WiciaScheduleItem → Nat
  | [] => 0
  | x :: xs => wiciaScheduleDisabilityPct x + wiciaSumPct xs

/-- s. 2(g) proviso: permanent total disablement deemed from loss of sight of both eyes,
Item 1, or any combination of Items 2–9 whose aggregate disability percentage reaches 100%. -/
def wiciaDeemedPermanentTotal (lostBothEyes : Bool) (items : List WiciaScheduleItem) : Bool :=
  lostBothEyes || decide (100 ≤ wiciaSumPct items)

/-- **First Schedule monotonicity & exact 100% threshold:** items 1 through 9 are strictly
decreasing (note the 20-point jump from 90% to 70% between items 2 and 3, with no 80% tier),
and combining e.g. Item 4 (60%) + Item 6 (40%) reaches deemed permanent total disablement. -/
theorem wicia_first_schedule_monotone_and_deemed_total :
    wiciaScheduleDisabilityPct .item1 > wiciaScheduleDisabilityPct .item2 ∧
    wiciaScheduleDisabilityPct .item2 > wiciaScheduleDisabilityPct .item3 ∧
    wiciaScheduleDisabilityPct .item3 > wiciaScheduleDisabilityPct .item4 ∧
    wiciaScheduleDisabilityPct .item4 > wiciaScheduleDisabilityPct .item5 ∧
    wiciaScheduleDisabilityPct .item5 > wiciaScheduleDisabilityPct .item6 ∧
    wiciaScheduleDisabilityPct .item6 > wiciaScheduleDisabilityPct .item7 ∧
    wiciaScheduleDisabilityPct .item7 > wiciaScheduleDisabilityPct .item8 ∧
    wiciaScheduleDisabilityPct .item8 > wiciaScheduleDisabilityPct .item9 ∧
    wiciaDeemedPermanentTotal false [.item1] = true ∧
    wiciaDeemedPermanentTotal false [.item4, .item6] = true ∧
    wiciaDeemedPermanentTotal false [.item4, .item7] = false ∧
    wiciaDeemedPermanentTotal true [] = true := by
  decide +kernel

def wicia4_5aText : StatutoryText :=
  { act := "War Injuries (Compensation Insurance) Act, 1943 (XXIII of 1943)"
    citation := "Sections 4(1) and 5(1)(a)–(c)"
    pdfFile := wiciaPdf
    pdfPage := 5
    verbatim := "the right shall extend only to so much of such compensation or damages as exceeds the amount of compensation payable under this Act. | (a) where death results from the injury⸻ (i) in the case of an adult-the amount payable in a like case under the Workmen’s Compensation Act, 1923 (VIII of 1923), reduced by seven hundred and twenty rupees, and (ii) in the case of a minor-two hundred rupees; (b) where permanent total disablement results from the injury⸻ (i) in the case of an adult-the amount payable in a like case under the Workmen’s Compensation Act, 1923 (VIII of 1923), reduced by one thousand and eight rupees | (iii) where more injuries than one are sustained-the aggregate of the compensation payable in respect of those injuries, so however as not to exceed in any case the compensation which would have been payable if permanent total dilatability had resulted from the injuries;" }

def wicia5d_6Text : StatutoryText :=
  { act := "War Injuries (Compensation Insurance) Act, 1943 (XXIII of 1943)"
    citation := "Sections 5(1)(d), 5(2) and 6(e)"
    pdfFile := wiciaPdf
    pdfPage := 6
    verbatim := "(i) in the case of an adult-the half-monthly payments payable in a like case under the Workmen's Compensation Act, 1923 (VIII of 1923), reduced in each case for so long as he receives any payment under the Scheme made under the War Injuries Ordinance, 1941(Ord. VII of 1941), by seven rupees | (2) Where the monthly wages of a workman are more than three hundred rupees the compensation payable under this Act shall be the amount payable under the provisions of sub-section (1) in the case of a workman whose monthly wages are more than two hundred rupees. | (e) workmen employed on any estate which is maintained for the purpose of growing cinchona, coffee, rubber or tea, and on which on any day in the preceding twelve months twenty-five or more persons have been employed as workmen;" }

/-- s. 4(1): residual non-WICIA claim against an employer is limited to `otherComp - wiciaComp`. -/
def wiciaResidualOtherCompensationRs (otherCompRs wiciaCompRs : Nat) : Nat :=
  otherCompRs - wiciaCompRs

/-- s. 5(1): exact statutory compensation formulas (adult death `- Rs. 720`, minor death flat
`Rs. 200`, adult PTD `- Rs. 1,008`, multiple partial injuries capped at `ptdCompRs`, adult
half-monthly temporary disablement `- Rs. 7` while receiving WIO 1941 relief). -/
def wiciaDeathCompensationRs (isAdult : Bool) (wcaAdultDeathRs : Nat) : Nat :=
  if isAdult then wcaAdultDeathRs - 720 else 200

def wiciaAdultPtdCompensationRs (wcaAdultPtdRs : Nat) : Nat := wcaAdultPtdRs - 1008

def wiciaMultiplePartialCompRs (sumIndividualCompRs ptdCompRs : Nat) : Nat :=
  min sumIndividualCompRs ptdCompRs

def wiciaAdultTempHalfMonthlyRs (wcaHalfMonthlyRs : Nat)
    (receivingWio1941Payment : Bool) : Nat :=
  if receivingWio1941Payment then wcaHalfMonthlyRs - 7 else wcaHalfMonthlyRs

/-- s. 5(2): monthly wages > Rs. 300 are capped to the "> Rs. 200" wage bracket. -/
def wiciaWageCapApplies (monthlyWagesRs : Nat) : Bool := decide (300 < monthlyWagesRs)

/-- s. 6(e): plantation estate coverage requires ≥ 25 workmen on any day in preceding 12 months. -/
def wiciaPlantationCovered (maxWorkmenLast12Months : Nat) : Bool :=
  decide (25 ≤ maxWorkmenLast12Months)

/-- **s. 4(1) & s. 5(1)(c)(iii) caps:** residual other compensation plus WICIA compensation
equals `max otherComp wiciaComp`, and multiple partial injuries never exceed PTD compensation. -/
theorem wicia_s4_s5_caps (other wicia sumPart ptd : Nat) (hle : wicia ≤ other) :
    wiciaResidualOtherCompensationRs other wicia + wicia = other ∧
    wiciaMultiplePartialCompRs sumPart ptd ≤ ptd :=
  ⟨Statutes.z_sub_add_cancel hle, Statutes.z_min_le_right sumPart ptd⟩

def wicia7afText : StatutoryText :=
  { act := "War Injuries (Compensation Insurance) Act, 1943 (XXIII of 1943)"
    citation := "Section 7(5)(a) and (f)"
    pdfFile := wiciaPdf
    pdfPage := 7
    verbatim := "including provision for punishment by fine not exceeding one thousand rupees for the contravention of any requirement of the Scheme; | provide for the final assessment of the total premium due on a policy of insurance under the Scheme either as the equivalent of advance payments of premium already made by an employer, or as a percentage of the total wages hills of an employer for the periods with reference to which the amount of any advance payments made by him was fixed or as a percentage of the total wages bill of an employer for a period of not less than twelve or more than fifteen months immediately preceding the termination of * * * hostilities" }

def wicia7g_9Text : StatutoryText :=
  { act := "War Injuries (Compensation Insurance) Act, 1943 (XXIII of 1943)"
    citation := "Sections 7(5)(g) provisos and 9(1)–(3)"
    pdfFile := wiciaPdf
    pdfPage := 8
    verbatim := "Provided that, where the amount of the periodic payment based on the total wages bill of the prescribed period is less than eight rupees, it shall be increased to eight rupees: Provided further that the first of such periodic payments shall subject to the aforesaid minimum of eight rupees be an amount representing not more than four annas per hundred rupees of the wages bill for the period by reference to which the amount of the payment is fixed: Provided further that such periodic payments shall not be more frequent than once in each quarter of a year: Provided further that the rate of any periodic payment after the first shall subject to the aforesaid minimum of eight rupees not be higher than the rate estimated to raise the amount in the Fund after repayment of the advances, if any, paid into the Fund by the Federal Government under sub-section (2) of section 11, to a sum of rupees fifteen lakhs. | 9. Compulsory insurance.__ (1) Every employer of workmen to whom this Act applies or is subsequently made applicable except an employer whose total wages bill for any quarter after the commencement of this Act has never exceeded fifteen hundred rupees shall | (2) Whoever contravenes the provisions of sub-section (1) or, having taken out a policy of insurance as required by that sub-section, fails to make any payment by way of premium thereon which is subsequently due from him in accordance with the provisions of the Scheme shall be punishable with fine which may extend to one thousand rupees and shall also be punishable with a further fine which may extend to five hundred rupees for every day after having been so convicted on which the contravention or failure continues. (3) This section shall not bind the Government nor, unless the Federal Government by notification in the official Gazette otherwise orders, any Government Railway." }

/-- Statutory bases for final premium assessment under s. 7(5)(f) (as amended by Ord. LIV of
1944): (1) equivalent of advance payments already made, (2) percentage of total wages bills for
the advance-payment reference periods (not restricted to 12–15 months; PDF prints OCR `"hills"`
for `"bills"`), or (3) percentage of total wages bill for a 12–15 month period immediately
preceding termination of hostilities. -/
inductive WiciaFinalAssessmentBasis where
  | equivalentOfAdvancePayments
  | advancePaymentPeriods (months : Nat)
  | preTerminationWindow (months : Nat)
  deriving DecidableEq, Repr

/-- s. 7(5)(f) (as amended by Ord. LIV of 1944): validates final assessment period across all
three statutory limbs — `equivalentOfAdvancePayments` requires no period window,
`advancePaymentPeriods` permits any positive advance-payment period (`0 < months`, e.g. 9
months), and `preTerminationWindow` enforces the 12-to-15-month pre-termination window. -/
def wiciaAssessmentWindowValid : WiciaFinalAssessmentBasis → Bool
  | .equivalentOfAdvancePayments => true
  | .advancePaymentPeriods months => decide (0 < months)
  | .preTerminationWindow months => decide (12 ≤ months) && decide (months ≤ 15)

/-- s. 7(5)(g) provisos: minimum periodic payment Rs. 8; first periodic payment capped at
4 annas per Rs. 100 (`1/4` rupee per Rs. 100 = `1/400` of wages bill) subject to the Rs. 8
floor; Rs. 15 lakh (`1,500,000`) Fund target (after repaying s. 11(2) Federal Government
advances) capping later periodic payment rates (subject to the Rs. 8 minimum). -/
def wiciaMinPeriodicPaymentRs : Nat := 8
def wiciaFundTargetCeilingRs : Nat := 1500000

def wiciaFirstPeriodicPaymentLawful (wagesBillRs paymentRs : Nat) : Bool :=
  decide (wiciaMinPeriodicPaymentRs ≤ paymentRs) &&
  (decide (400 * paymentRs ≤ wagesBillRs) || decide (paymentRs = wiciaMinPeriodicPaymentRs))

/-- **s. 7(5)(g) exact crossover at Rs. 3,200:** 4 annas per Rs. 100 equals Rs. 8 at a wages
bill of exactly Rs. 3,200 (`400 * 8 = 3200`). For any wages bill below Rs. 3,200, Rs. 8 is the
UNIQUE lawful first periodic payment. -/
theorem wicia_s7g_crossover_at_3200 {wages pay : Nat} (hlt : wages < 3200)
    (h : wiciaFirstPeriodicPaymentLawful wages pay = true) :
    pay = 8 := by
  have hge : 8 ≤ pay := of_decide_eq_true (z_and_left h)
  cases z_or_elim (z_and_right h) with
  | inl hcap =>
    have h400 : 400 * pay ≤ wages := of_decide_eq_true hcap
    have h3200 : 3200 ≤ 400 * pay := Nat.mul_le_mul_left 400 hge
    exact absurd (Nat.le_trans h3200 h400) (Nat.not_le_of_gt hlt)
  | inr heq => exact of_decide_eq_true heq

/-- s. 9(1) & (3): compulsory insurance applies to covered employers except Government,
unnotified Government Railways, and small employers whose quarterly wages bill never exceeded
Rs. 1,500. -/
def wiciaCompulsoryInsuranceRequired (isGovt isUnnotifiedGovtRailway : Bool)
    (maxQuarterWagesBillRs : Nat) : Bool :=
  (!isGovt) && (!isUnnotifiedGovtRailway) && decide (1500 < maxQuarterWagesBillRs)

def wicia10_11Text : StatutoryText :=
  { act := "War Injuries (Compensation Insurance) Act, 1943 (XXIII of 1943)"
    citation := "Sections 10(3) and 11(4)"
    pdfFile := wiciaPdf
    pdfPage := 9
    verbatim := "(3) Whoever contravenes the provisions of sub-section (1) shall be punishable with fine which may extend to five thousand rupees and with a further fine which may extend to one thousand rupees for every day after the first on which the contravention continues. | (4) The Federal Government shall prepare in such form and manner as may be prescribed and shall publish every six months an account of all sums received into and paid out of the Fund." }

def wicia12_13Text : StatutoryText :=
  { act := "War Injuries (Compensation Insurance) Act, 1943 (XXIII of 1943)"
    citation := "Sections 12(2)–(3) and 13(2)–(3)"
    pdfFile := wiciaPdf
    pdfPage := 10
    verbatim := "where the arrangement or contract is for a term of less than one month. (3) The Scheme may make provision for the supply by a contractor to a principal of any information necessary to enable the purposes of this section to be carried out including provision for punishment by fine not exceeding one thousand rupees for the contravention of any requirement of the Scheme. | (2) Whoever willfully obstructs any person in the exercise of his powers under this section or fails without reasonable excuse to comply with any request made thereunder shall, in respect of each occasion on which any such obstruction or failure takes place, be punishable with fine which may extend to one thousand rupees. (3) Whoever in purporting to comply with his obligations under this section knowingly or recklessly makes a statement false in a material particular shall be punishable with fine which may extend to one thousand rupees." }

def wicia15Text : StatutoryText :=
  { act := "War Injuries (Compensation Insurance) Act, 1943 (XXIII of 1943)"
    citation := "Section 15"
    pdfFile := wiciaPdf
    pdfPage := 11
    verbatim := "payment of any compensation for the payment of which he is liable under this Act may be made out of the Fund, and the sum so paid together with a penalty of such amount not exceeding the sum so paid as may be determined by an officer authorised in this behalf by the Federal Government shall be recoverable from the employer as an arrear of land revenue for payment into the Fund." }

/-- s. 11(4): Fund accounts published every 6 months. s. 12(2): contractor exempt when contract
term is `< 1 month` (i.e., `termMonths = 0`). -/
def wiciaFundPublicationMonths : Nat := 6
def wiciaContractorExemptByShortTerm (contractTermMonths : Nat) : Bool :=
  decide (contractTermMonths < 1)

/-- ss. 7(5)(a), 9(2), 10(3), 12(3), 13(2)–(3), 15: statutory fine bands and uninsured-employer
recovery cap (`penaltyRs ≤ compPaidRs`, so total recovery ≤ `2 * compPaidRs`). -/
def wiciaS9_2FineLawful (baseFine contFine daysAfterConviction : Nat) : Bool :=
  continuingFineLawful 1000 500 baseFine contFine daysAfterConviction

def wiciaS10_3FineLawful (baseFine contFine daysAfterFirst : Nat) : Bool :=
  continuingFineLawful 5000 1000 baseFine contFine daysAfterFirst

def wiciaInfoOrSchemeBand : SentenceBand :=
  { minMonths := 0, maxMonths := 0, minFineRs := 0, maxFineRs := some 1000, mode := .fineOnly }

def wiciaS15PenaltyLawful (compPaidRs penaltyRs : Nat) : Bool :=
  decide (penaltyRs ≤ compPaidRs)

/-- **s. 15 2× recovery cap:** total recovery from an uninsured employer (`compPaid + penalty`)
can never exceed twice the compensation paid out of the Fund. -/
theorem wicia_s15_total_recovery_le_double {comp pen : Nat}
    (h : wiciaS15PenaltyLawful comp pen = true) :
    comp + pen ≤ 2 * comp := by
  rw [Nat.two_mul]
  exact Nat.add_le_add_left (of_decide_eq_true h) comp

/-- **s. 9(1) small-employer exemption & s. 5(1)(a)(ii) flat minor death benefit:** an employer
whose quarterly wages bill never exceeded Rs. 1,500 is exempt from compulsory insurance, and a
minor's death compensation is flat Rs. 200 regardless of the adult WCA death schedule. -/
theorem wicia_s5_s9_invariants {wages : Nat} (hle : wages ≤ 1500) (g r : Bool) (wca : Nat) :
    wiciaCompulsoryInsuranceRequired g r wages = false ∧
    wiciaDeathCompensationRs false wca = 200 := by
  refine ⟨?_, rfl⟩
  unfold wiciaCompulsoryInsuranceRequired
  rw [decide_eq_false (Nat.not_lt_of_ge hle), z_and_false_right]

theorem wicia_all_boundaries :
    wiciaDeathCompensationRs true 4000 = 3280 ∧
    wiciaDeathCompensationRs false 4000 = 200 ∧
    wiciaAdultPtdCompensationRs 5000 = 3992 ∧
    wiciaAdultTempHalfMonthlyRs 30 true = 23 ∧
    wiciaAdultTempHalfMonthlyRs 30 false = 30 ∧
    wiciaWageCapApplies 301 = true ∧ wiciaWageCapApplies 300 = false ∧
    wiciaPlantationCovered 25 = true ∧ wiciaPlantationCovered 24 = false ∧
    wiciaAssessmentWindowValid (.preTerminationWindow 12) = true ∧
    wiciaAssessmentWindowValid (.preTerminationWindow 15) = true ∧
    wiciaAssessmentWindowValid (.preTerminationWindow 11) = false ∧
    wiciaAssessmentWindowValid (.preTerminationWindow 16) = false ∧
    wiciaAssessmentWindowValid (.advancePaymentPeriods 9) = true ∧
    wiciaAssessmentWindowValid (.advancePaymentPeriods 0) = false ∧
    wiciaAssessmentWindowValid .equivalentOfAdvancePayments = true ∧
    wiciaFirstPeriodicPaymentLawful 3200 8 = true ∧
    wiciaFirstPeriodicPaymentLawful 3200 9 = false ∧
    wiciaFirstPeriodicPaymentLawful 4000 10 = true ∧
    wiciaFirstPeriodicPaymentLawful 4000 11 = false ∧
    wiciaFirstPeriodicPaymentLawful 1000 8 = true ∧
    wiciaFirstPeriodicPaymentLawful 1000 7 = false ∧
    wiciaCompulsoryInsuranceRequired false false 1501 = true ∧
    wiciaCompulsoryInsuranceRequired false false 1500 = false ∧
    wiciaCompulsoryInsuranceRequired true false 50000 = false ∧
    wiciaContractorExemptByShortTerm 0 = true ∧
    wiciaContractorExemptByShortTerm 1 = false ∧
    wiciaS9_2FineLawful 1000 1500 3 = true ∧
    wiciaS9_2FineLawful 1000 1501 3 = false ∧
    wiciaS10_3FineLawful 5000 2000 2 = true ∧
    wiciaS10_3FineLawful 5001 0 0 = false ∧
    sentenceLawful wiciaInfoOrSchemeBand 0 1000 = true ∧
    sentenceLawful wiciaInfoOrSchemeBand 0 1001 = false ∧
    wiciaS15PenaltyLawful 3000 3000 = true ∧
    wiciaS15PenaltyLawful 3000 3001 = false := by
  decide +kernel

end Statutes.LegacyCivilAndAgri
