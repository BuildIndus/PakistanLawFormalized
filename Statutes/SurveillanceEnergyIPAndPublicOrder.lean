import Statutes.Source

/-! # Surveillance, Energy Theft, Intellectual Property, Public Order, Benevolent Fund, Petroleum and Antiquities
Formalization of exact statutory clocks, composition/quorum thresholds, term/renewal limits,
flash-point/storage ceilings, schedule benefit tables, and penalty bands across **ten major
Pakistani statutes** (nine federal enactments plus the West Pakistan Maintenance of Public Order
Ordinance, 1960 — a provincial ordinance by origin continued in force in ICT and the Provinces)
directly from the official primary-source Pakistan Code PDFs (plus the Constitution of Pakistan,
1973, Article 10 overlay for preventive detention):

1. **Investigation for Fair Trial Act, 2013 (Act I of 2013)** — s. 3(a)–(b) & s. 4 (authorized
   officer rank ≥ BPS-20 working with and notified for an enumerated applicant), s. 7(1)–(2)
   (mandatory prior written Ministerial permission, which may be full or partial; NO 48-hour
   emergency bypass or Judge-in-chambers clock is printed in this Act), s. 14 (initial warrant
   duration printed as **"not longer than six days"** in this official Pakistan Code PDF vs.
   proviso re-issue periods **"not exceeding sixty days"** — documented internal PDF discrepancy),
   s. 17(1) (seven-day service/execution clock for interception warrants), ss. 20–21, 26, 34(2),
   35 (offence penalty bands; s. 20 fine-only, s. 21 omits `"or with both"`, s. 35 unauthorized
   surveillance carries uncapped fine and forbids fine-alone), s. 27(1) (3-Minister Review
   Committee, six-monthly reports), s. 28(1) (2-Judge Division Bench; no appeal deadline
   printed), s. 29(3) (30-day representation on misuse complaints), s. 39 (1-year removal of
   difficulty), Schedule I (5 scheduled statutes; broken `[See Section 3(1)]` cross-reference
   and skipped clause `s. 3(o)`).
2. **Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)** — s. 2(1)(c) & (k)
   (distribution `≤ 300 Psig` vs. main `≥ 300 Psig` pressure boundary overlap at 300 Psig),
   s. 5(9) (amicus curiae ≥ 10 years experience in the relevant field), s. 7(2) (21-day leave
   to defend + newspaper-publication extension to Court-set deadline), s. 8 (30-day set-aside
   from decree or knowledge if summons not duly served; 10-day leave application after set-aside),
   s. 9(1)–(4) (90-day suit disposal with discretionary security waived if delay not attributable
   to defendant; 7-day adjournment ceiling subject to extraordinary circumstances with recorded
   reasons; Rs. 1,000,000 frivolous/vexatious compensation ceiling), s. 10(1) & (4) (execution
   hearing after 30 days; 30-day summary objection inquiry), s. 13(1), (4), (6), (7) (30-day
   High Court appeal from judgment/decree/sentence/final order; leave-to-defend and non-dispositive
   interlocutory bar; 90-day admitted-appeal disposal; 6-month automatic stay lapse), ss. 14–19 &
   21(1) (exact penalty bands comparing main pipeline, auxiliary/distribution pipeline, domestic
   meter, industrial/commercial meter, transmission subversion with Rs. 1M fine floor and no
   ceiling, malicious waste/injury, and residual fine + Rs. 100,000/day continuing default), s. 22
   (1-year gas suspension), s. 23 (≥ BPS-17 search rank), s. 24 (one-way override making
   non-domestic offences cognizable & non-bailable; domestic offences remain governed by CrPC
   Second Schedule), s. 25 (15-day informer inquiry; exact 5% recovery reward), s. 29(1) proviso
   (30-day deposit window).
3. **Intellectual Property Organization of Pakistan Act, 2012 (Act XXII of 2012)** — s. 4(1)–(2)
   (15-member Policy Board: Chairman + 5 public ex-officio + 5 private + 4 provincial; subject
   to s. 5 variation), s. 4(5) (≥ BPS-20 proxy), s. 4(6) (Chairman's casting vote), s. 4(7)–(8)
   (private members: 3 years + second 3-year term; no initial term printed for provincial members,
   though s. 4(8) replacement members take the s. 4(7) term), s. 8(2)–(3) (≥ 2 meetings/year;
   simple-majority quorum ≥ 8 of 15 required even to present agenda; simple-majority vote),
   s. 9(1) & (4) (Chairman 3-year term; 90-day vacancy clock on death or resignation), s. 12(2)
   (Director-General ≥ BPS-21), s. 15 (90-day criminal trial disposal), s. 16(4), (6), (10) (IP
   Tribunal Presiding Officer qualifications distinguishing serving vs. former District & Sessions
   Judge, 3-year term + re-appointment, age-65 retirement cap), s. 19 (nominal 30-day High Court
   appeal), s. 30(1) (3-month annual report), Schedule (6 IP laws, skipping PPC s. 484; tension
   between s. 17(5) and s. 17(6) on pending suits).
4. **Registered Designs Ordinance, 2000 (Ord. XLV of 2000)** — s. 3(3) (12-month novelty
   disclosure grace period), s. 5(5) & proviso & s. 12(2) proviso (pre-certificate infringement
   bar despite back-dated or Registrar-directed registration date), s. 6(1) proviso (associated-
   article registration capped at original/extended expiry), s. 7(1) & (3) (10-year initial term
   + two 10-year extensions = 30 years maximum; late extension within a requested period ≤ 6
   months accompanied by additional fee), s. 9 (one-way non-deeming bar unless design number
   accompanies `"registered"`), s. 10(1) (cancellation: within 2 years before Registrar, at any
   time before High Court; NO statutory appeal or rectification clocks printed in ss. 5(6), 10(2),
   16), s. 12(1) proviso (6-month convention priority window), ss. 27–29 (penalties; broken s. 27
   cross-reference to s. 7 directions; no criminal infringement offence printed in this Ordinance).
5. **Prevention of Smuggling Act, 1977 (Act XXII of 1977)** — s. 2(1)(d) & Expl. (property
   threshold strictly exceeding Rs. 100,000 valued at market value at acquisition), s. 2(1)(f)
   (Chapter II smuggling limited to export), s. 3(6) (15-day grounds communication), s. 5(1)–(8)
   (3-judge Review Board whose majority must include the Chairman, periodic 3-month favorable
   reviews before expiry, anti-national declaration invoking Constitution Art. 10(7) proviso),
   s. 6(2) proviso & Expl. (bar on fresh same-grounds order after Board-recommended revocation;
   3-month unreviewed aggregate excluding Board-authorized periods), s. 7 (delegation ranks:
   Federal ≥ Joint Secretary, Provincial ≥ Secretary), ss. 14(4), 15(1), 17(2), 21(1), 25(4)
   (s. 14(4) custody pending bond/inquiry vs. 3-month-capped reasoned prison detention instead
   of bond; 3-year bond/restriction/default-prison caps; 1-year bond-forfeiture prison cap),
   s. 29(1) & (3) (nominal 30-day Ch. III appeal + Limitation Act 1908; s. 25(4) omitted from
   appeal list), s. 31(1) (≥ 30-day forfeiture notice duration floor + recorded written reasons
   proviso), s. 34(1) (`0 < forfeited < 1/2` indivisible or value-impairing fine-in-lieu option),
   s. 39(1) (30-day domestic surrender from service vs. judge-specified overseas repatriation),
   s. 43(1)–(2) (nominal 30-day Ch. IV appeal + Limitation Act 1908), ss. 44–45 (Special Judge
   forum), s. 47(1) (≥ 5-year Special Prosecutor experience), ss. 4(1)(b), 17(3), 35(2), 39(5)
   (penalties; uncapped fines).
6. **West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960)** —
   provincial ordinance by origin (s. 1(2): West Pakistan except Tribal Areas; pre-1973 text
   printed in Pakistan Code without later provincial 30-day DM amendments), s. 3(1), Expl. II,
   (5)–(5-f), (6) (6-month extension ceiling, 7-day unlawful-association look-back, 2-member
   Judge+officer Board, 3-month initial review, "as soon as may be" grounds) contrasted formally
   against the **Constitution of Pakistan, 1973, Article 10(4), (5), (7), (9)** overlay (3-judge
   Board, repeated 3-month reviews, 15-day grounds ceiling, 8-month public-order aggregate cap
   within 24 months commencing on first detention for non-excepted detainees), s. 5(2), (4),
   (5-b), (6) (3-month DM cap subject to Government special order, 2-year cap, 3-month residence
   limit, whole-Province/whole-district vs. part-area resident exclusion bar), s. 6(1) & s. 7(1)
   (2-month publication/entry bans; 10-day s. 7 representation), s. 20-A (3-month duration
   threshold for represented-against standing orders; broken s. 20-A(2) cross-references to
   seizure subsections), and ss. 3(8)(b), 4(2), 13, 16–20, 22 (cognizable non-bailable penalties
   with uncapped fines).
7. **Press, Newspapers, News Agencies and Books Registration Ordinance, 2002 (Ord. XCVIII of
   2002)** — s. 4(3)(b) (5-year moral-turpitude look-back), s. 4(5) & s. 10(4) (30-day deemed
   authentication if DCO fails to act within 30 days vs. s. 11(4) 30-day decision without deeming),
   s. 4(6) (14-day press shift notice), s. 7 (18-year minimum age), s. 9 (1-year foreign-absence
   cap + substitute notice), s. 11(1) & (3) (3-month initial publication clock + all 7 periodicity
   lapse clocks: daily / news agency 16 days, weekly 8 weeks, fortnightly 2 months, monthly 4
   months, quarterly 6 months, six-monthly 1 year, with s. 11(5) beyond-control saving), s. 12
   (0% foreign ownership permitted without approval; per-noncitizen 25% ceiling + prior approval),
   s. 14(1) (Rs. 100 / Rs. 150 fees), s. 18(1)–(2) (14-day editor disclaimer extendable for
   sufficient cause; 3-day certificate), s. 19(2) (60-day post-cancellation title bar), s. 20(1)–(2)
   (30-day High Court appeal; 60-day disposal), s. 21(1) & s. 24 (gratis copies; s. 21(1)(b)
   "not exceeding four" vs. "another ... or two" anomaly), ss. 39 & 41 (BPS-20 Press Registrar;
   7-day certificate), ss. 25–32 & 36 (First-Class Magistrate + Government complaint; conjunctive
   s. 27; uncapped s. 30; per-default fines in ss. 31–32 plus copy value under s. 31).
8. **Federal Employees Benevolent Fund and Group Insurance Act, 1969 (Act II of 1969)** —
   s. 2(4) (enumerated federal/notified employee classes + age-60/Railways/Provincial-deputation
   exclusions + duplicate clause `(d)` anomaly), s. 2(5)(b) (literal `"not handicapped or mentally
   retarded"` PDF wording contrasted with protective reading of the age-21 cap), s. 4(1)–(2) &
   s. 8(2)–(3) (8-member Board of Trustees holding office at Federal Government pleasure; quorum
   = 3; casting vote), s. 12(3) & s. 18(3) (default does not forfeit entitlement), s. 13(1)–(5) &
   s. 15A (four benefit regimes: pre-1988 15-yr/age-65, 1988–2003 life/15-yr/age-70 with retired
   death requiring age < 70, post-2003 life/remaining-15-yr with age-70 omitted + 20% top-up for
   grants unexpired on 30 Nov 2003 in exact paisas, post-15-Jun-2013 security-related in-service
   death additional monthly + lump-sum grants), First Schedule (exact 1% in paisas capped at
   Rs. 26 = 2,600 paisas; all 25 monthly grant bands Rs. 150 to Rs. 750) and Second Schedule
   (all 46 subscription & grant bands Rs. 11–100 / Rs. 270–1620, including the S.No. 45→46 `+1`
   subscription step).
9. **Petroleum Act, 1934 (Act XXX of 1934, as amended through Act XLII of 2023 & Act XXVI of
   2025)** — metricated Centigrade flash-point partition in s. 2(b)–(bc) & s. 11 (Class A
   `< 24°C`, Class B `24..54°C`, Class C `55..92°C`, Excluded `≥ 93°C`; s. 19 testing
   certificate omits Class C after 2023 amendment), metricated non-licensed quantity &
   receptacle thresholds in ss. 6–9 (Class A warning `< 10 L` restricted to glass/stoneware/metal;
   Class B `≤ 2000 L` at any one place & receptacle `≤ 800 L`; Class A non-sale `≤ 30 L`,
   glass/stoneware `≤ 1 L`, metal `≤ 25 L`; compliant motor conveyance/engine owner Class A
   motive-power reserve `≤ 100 L` with isolation excluding listed rooms above `30 L`), s. 20(1)
   (7-day re-test), s. 23(1)–(4) (zero imprisonment printed across s. 23 — with fines up to
   Rs. 100,000,000, Federal Government override in s. 23(1)–(2), mandatory licence cancellation
   under s. 23(3C), mandatory smuggling-conveyance/contents confiscation under s. 23(3D), 6-month
   expired/cancelled Form K renewal grace, 1-month renewal clock, 30-day appeal to Secretary
   Petroleum Division), s. 24(2) (30-day confiscation appeal to Court of Sessions), s. 25 (Court
   of Sessions trial forum despite zero imprisonment provisions).
10. **Antiquities Act, 1975 (Act VII of 1976)** — s. 2(b) (75-year `"ancient"` threshold),
    s. 5A (7-day accidental-discovery report + 7-day DG take-over decision + 3-year unspecified
    imprisonment & mandatory forfeiture), s. 9(2) & (4) (3-month pre-emption + mandatory
    forfeiture of void sales), s. 11(1) (3-month representation), s. 12(5) (6-month guardianship
    termination notice), s. 14(1) (Rs. 1,000 summary-application threshold), s. 16(2)(e) (High
    Court appeal from acquisition arbitration awards), s. 22 (200-foot proximity buffer), ss. 17,
    19, 20, 23–29, 32–34, 37(3) (all offence penalty bands noting s. 24(1) `"fire"`→fine PDF
    typo, s. 26(2) Customs Act export delegation & mandatory confiscation, s. 33 First-Class
    Magistrate minimum court floor, s. 34(1) complete 6-section warrantless arrest list `{5A, 19,
    25, 26, 27, 29}`, and the s. 37(3) subordinate-rules fine cap of Rs. 200,000 exceeding the
    Act's own s. 32 residual cap of Rs. 5,000 by 40×).

Every hand-written public theorem is kernel-checked with **zero axioms** (no `sorry`, no
`axiom`, no `native_decide`, no `Classical.*`, no `simp`, no `omega`). -/

namespace Statutes.SurveillanceEnergyIPAndPublicOrder

private def iftaPdf : String :=
  "pdfs/administrator289aee517e7b8512e341194f9e846738-978299391607.pdf"

private def gasPdf : String :=
  "pdfs/administratorbc7a7889f6f45447c3879f7c2107c0b2-f4183ad58c25.pdf"

private def ipoPdf : String :=
  "pdfs/administrator0b76cb2fe668d9adcc52e221e05cf399-6be43cc0c787.pdf"

private def designsPdf : String :=
  "pdfs/administratorc8837f7797bb62e0d29f9b64f19cc243-670447e7c5d7.pdf"

private def smugglingPdf : String :=
  "pdfs/administrator77b10988f073410347ac390ee29eb5c9-b35740fa5f38.pdf"

private def mpoPdf : String :=
  "pdfs/administrator256e821fd20edd7e9e02adee441a3fc5-eb9edaa4501e.pdf"

private def pressPdf : String :=
  "pdfs/administrator9b041bc2dac2f74ab9c497a50d4fb7a7-fc3bf2075e45.pdf"

private def febfPdf : String :=
  "pdfs/administratorf5d28cf7afe0001fb64d2cb4cfea1cb4-8525b7ade6c2.pdf"

private def petroleumPdf : String :=
  "pdfs/administratoraf7c6baac7fe9336655a19d970889424-f847d84e311f.pdf"

private def antiquitiesPdf : String :=
  "pdfs/administratorda80475067b0b4ebdd3688ea3792097f-5f4ee2d5eb5d.pdf"

private def constitutionPdf : String :=
  "constitution/6926e060076ed_467-4c33e1a857bd.pdf"


/-! ## 0. Shared vocabulary, clock predicates and constructive zero-axiom helpers -/

/-- How a statutory penalty clause combines imprisonment and fine, recorded verbatim. -/
inductive PenaltyMode where
  /-- Only a fine is printed; no imprisonment is authorized. -/
  | fineOnly
  /-- "imprisonment ..., or with fine" (text omits "or with both"). -/
  | orFine
  /-- "imprisonment ..., or with fine, or with both". -/
  | orBoth
  /-- "imprisonment ... and with fine" (conjunctive "and"). -/
  | andFine
  /-- "imprisonment ... and shall also be liable to fine". -/
  | alsoLiableToFine
  deriving DecidableEq, Repr

/-- Kind of imprisonment printed by the penalty clause. -/
inductive ImprisonmentKind where
  | none
  | unspecified
  | simple
  | rigorous
  deriving DecidableEq, Repr

/-- What the penalty clause prints about forfeiture or confiscation of property. -/
inductive ForfeitureKind where
  | notPrinted
  | discretionary
  | liable
  | mandatory
  deriving DecidableEq, Repr

/-- A statutory punishment band. Imprisonment bounds are in months; fines are in rupees.
`fineCap = none` means the clause prints an uncapped fine (or no fine when `mode` has none). -/
structure Penalty where
  minMonths        : Nat := 0
  maxMonths        : Nat := 0
  imprisonmentKind : ImprisonmentKind := .unspecified
  fineFloor        : Nat := 0
  fineCap          : Option Nat := none
  mode             : PenaltyMode
  forfeiture       : ForfeitureKind := .notPrinted
  deriving DecidableEq, Repr

/-- Can a court lawfully impose a fine alone without imprisonment? -/
def Penalty.fineAloneLawful (p : Penalty) : Bool :=
  match p.mode with
  | .fineOnly | .orFine | .orBoth => true
  | .andFine | .alsoLiableToFine => false

/-- Does the penalty clause authorize any imprisonment? -/
def Penalty.hasImprisonment (p : Penalty) : Bool :=
  decide (0 < p.maxMonths)

/-- Is an imprisonment term (in months) within `[minMonths, maxMonths]`? -/
def Penalty.termWithinBand (p : Penalty) (months : Nat) : Bool :=
  decide (p.minMonths ≤ months) && decide (months ≤ p.maxMonths)

/-- Is a fine amount (in rupees) within the statutory band? -/
def Penalty.fineWithinBand (p : Penalty) (rupees : Nat) : Bool :=
  decide (p.fineFloor ≤ rupees) &&
    match p.fineCap with
    | none => true
    | some cap => decide (rupees ≤ cap)

/-- Convert whole years to months. -/
def years (n : Nat) : Nat := 12 * n

/-- An action on day `action` falls within `window` days of a trigger on day `trigger`.
Enforces the chronological lower bound `trigger ≤ action`. -/
def withinDays (window trigger action : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + window)

/-- An action on month index `action` falls within `window` months of a trigger on `trigger`.
Enforces the chronological lower bound `trigger ≤ action`.
(Modeling note: integer month indices approximate calendar-month reckoning across variable-length
calendar months.) -/
def withinMonths (window trigger action : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + window)

private theorem z_mul_lt_mul_left {a b k : Nat} (hk : 0 < k) (h : a < b) : k * a < k * b := by
  have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k h
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) h1

private theorem z_add_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rw [Nat.add_zero, Nat.sub_zero]
  | succ b ih => rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub]; exact ih

private theorem z_le_sub_of_add_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c - b :=
  Nat.le_trans (Nat.le_of_eq (z_add_sub_cancel a b).symm) (Nat.sub_le_sub_right h b)

private theorem z_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a ih =>
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero a)
    | succ b => rw [Nat.succ_sub_succ_eq_sub]; exact ih (Nat.le_of_succ_le_succ h)

private theorem z_le_of_sub_eq_zero {a b : Nat} (h : a - b = 0) : a ≤ b := by
  induction a generalizing b with
  | zero => exact Nat.zero_le b
  | succ a ih =>
    cases b with
    | zero => rw [Nat.sub_zero] at h; exact Nat.noConfusion h
    | succ b =>
      rw [Nat.succ_sub_succ_eq_sub] at h
      exact Nat.succ_le_succ (ih h)

private theorem z_div_go_irrel (k : Nat) (hk : 0 < k) :
    ∀ f1 f2 a b (ha1 : a < f1) (ha2 : b < f2), a = b →
      Nat.div.go k hk f1 a ha1 = Nat.div.go k hk f2 b ha2 := by
  intro f1
  induction f1 with
  | zero => intro f2 a b ha1; exact absurd ha1 (Nat.not_lt_zero a)
  | succ f1 ih =>
    intro f2 a b ha1 ha2 hab
    cases f2 with
    | zero => exact absurd ha2 (Nat.not_lt_zero b)
    | succ f2 =>
      subst hab
      change (if h : k ≤ a then Nat.div.go k hk f1 (a - k) _ + 1 else 0) =
             (if h : k ≤ a then Nat.div.go k hk f2 (a - k) _ + 1 else 0)
      by_cases hka : k ≤ a
      · rw [dif_pos hka, dif_pos hka]
        exact congrArg (· + 1) (ih f2 (a - k) (a - k) _ _ rfl)
      · rw [dif_neg hka, dif_neg hka]

private theorem z_div_add_self (x k : Nat) (hk : 0 < k) : (x + k) / k = x / k + 1 := by
  change (x + k).div k = x.div k + 1
  rw [Nat.div.eq_def (x + k) k, Nat.div.eq_def x k, dif_pos hk, dif_pos hk]
  change (if h : k ≤ x + k then Nat.div.go k hk (x + k) (x + k - k) _ + 1 else 0) =
         Nat.div.go k hk (x + 1) x (Nat.lt_succ_self x) + 1
  have hle : k ≤ x + k := Nat.le_add_left k x
  rw [dif_pos hle]
  exact congrArg (· + 1)
    (z_div_go_irrel k hk (x + k) (x + 1) (x + k - k) x _ (Nat.lt_succ_self x) (z_add_sub_cancel x k))

private theorem z_int_negSucc_lt_ofNat (n m : Nat) : Int.negSucc n < (m : Int) := by
  change Int.NonNeg ((m : Int) - (Int.negSucc n + 1))
  cases n with
  | zero => exact Int.NonNeg.mk m
  | succ k => exact Int.NonNeg.mk (m + Nat.succ k)

private theorem z_int_not_ofNat_le_negSucc (m n : Nat) : ¬ ((m : Int) ≤ Int.negSucc n) := by
  intro h
  cases m with
  | zero =>
    change Int.NonNeg (Int.negSucc n) at h
    cases h
  | succ m =>
    change Int.NonNeg (Int.negSucc (n + Nat.succ m)) at h
    cases h

private theorem z_int_ofNat_le_iff (a b : Nat) : (a : Int) ≤ (b : Int) ↔ a ≤ b := by
  have heq : (b : Int) - (a : Int) = Int.subNatNat b a := by
    cases a with
    | zero =>
      change Int.ofNat b = Int.subNatNat b 0
      dsimp only [Int.subNatNat]
      rw [Nat.zero_sub]
      rfl
    | succ a => rfl
  constructor
  · intro h
    change Int.NonNeg ((b : Int) - (a : Int)) at h
    rw [heq] at h
    dsimp only [Int.subNatNat] at h
    cases hsub : a - b with
    | zero => exact z_le_of_sub_eq_zero hsub
    | succ k =>
      rw [hsub] at h
      cases h
  · intro h
    change Int.NonNeg ((b : Int) - (a : Int))
    rw [heq]
    dsimp only [Int.subNatNat]
    rw [z_sub_eq_zero_of_le h]
    exact Int.NonNeg.mk (b - a)

private theorem z_int_ofNat_lt_iff (a b : Nat) : (a : Int) < (b : Int) ↔ a < b :=
  z_int_ofNat_le_iff (a + 1) b

theorem withinDays_not_before_trigger (window trigger action : Nat) (h : action < trigger) :
    withinDays window trigger action = false := by
  dsimp only [withinDays]
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

theorem withinDays_last_day (window trigger : Nat) :
    withinDays window trigger (trigger + window) = true := by
  dsimp only [withinDays]
  rw [decide_eq_true (Nat.le_add_right trigger window), decide_eq_true (Nat.le_refl _)]
  rfl

theorem withinDays_day_after (window trigger : Nat) :
    withinDays window trigger (trigger + window + 1) = false := by
  dsimp only [withinDays]
  rw [decide_eq_false (Nat.not_succ_le_self (trigger + window))]
  exact Bool.and_false _

theorem withinMonths_not_before_trigger (window trigger action : Nat) (h : action < trigger) :
    withinMonths window trigger action = false := by
  dsimp only [withinMonths]
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

theorem withinMonths_last_month (window trigger : Nat) :
    withinMonths window trigger (trigger + window) = true := by
  dsimp only [withinMonths]
  rw [decide_eq_true (Nat.le_add_right trigger window), decide_eq_true (Nat.le_refl _)]
  rfl

theorem withinMonths_month_after (window trigger : Nat) :
    withinMonths window trigger (trigger + window + 1) = false := by
  dsimp only [withinMonths]
  rw [decide_eq_false (Nat.not_succ_le_self (trigger + window))]
  exact Bool.and_false _


/-! ## 1. Investigation for Fair Trial Act, 2013 (Act I of 2013)

Key statutory verification notes against the official Pakistan Code PDF:
- **No 48-hour emergency/ministerial/Judge-in-chambers clock exists** in this Act. Section 7(2)
  forbids any warrant application without the Minister's prior written permission (which under
  s. 7(1) may be granted fully or partly), with no emergency bypass and no statutory response
  clock for the Minister or Judge in chambers.
- **Section 14 internal PDF discrepancy:** This official Pakistan Code PDF literally prints the
  initial warrant duration as `"not longer than six days"` (p. 7), whereas the immediately
  following proviso allows re-issue `"for another period not exceeding sixty days"` and further
  reissues `"not exceeding sixty days at a time"`. We report and formalize only what the local
  Pakistan Code PDF prints (`6` days initial vs. `60` days re-issue) and prove the 10× gap. -/

def iftaS3AuthorizedOfficerText : StatutoryText :=
  { act := "Investigation for Fair Trial Act, 2013 (Act I of 2013)"
    citation := "Section 3(a)–(b)"
    pdfFile := iftaPdf
    pdfPage := 4
    verbatim := "(a) “applicant” means, Directorate General Inter Services Intelligence, the three Services Intelligence Agencies, Intelligence Bureau and Police; (b) “authorized officer”, means any officer not below the rank of BPS-20 or equivalent who is working with the applicant and is notified under Section 4 to represent the applicant when making application or taking up any proceedings under this Act;" }

def iftaS4AndS7Sub1Text : StatutoryText :=
  { act := "Investigation for Fair Trial Act, 2013 (Act I of 2013)"
    citation := "Section 4 and Section 7(1)"
    pdfFile := iftaPdf
    pdfPage := 5
    verbatim := "4. Notification of authorized officer.____ The applicant shall, before making an application, first notify an appropriate officer not below BPS-20or equivalent, duly authorized by him to represent the said applicant for making an application under this Act. | 7. Action by the Minister on the material presented to him.___(1) The Minister shall examine the report with supporting material and through a written order may either decline the permission sought or grant permission fully or partly." }

def iftaS4AndS7Text : StatutoryText :=
  { act := "Investigation for Fair Trial Act, 2013 (Act I of 2013)"
    citation := "Section 7(2)"
    pdfFile := iftaPdf
    pdfPage := 6
    verbatim := "(2) No application shall be made to the Judge except with prior written permission of the Minister." }

/-- s. 3(b) & s. 4: minimum pay-scale rank of an authorized officer. -/
def iftaMinAuthorizedBps : Nat := 20

/-- s. 3(a)–(b), s. 4, s. 7(1)–(2): rank, notification, and Ministerial-permission gate for an
application to the High Court Judge in chambers. Requires:
1. officer rank `≥ BPS-20` (or equivalent),
2. working with and notified under s. 4 for an enumerated applicant under s. 3(a)
   (`notifiedForEnumeratedApplicant`),
3. prior written Ministerial permission under s. 7(2) (`priorMinisterPermission`), AND
4. the requested warrant lies within the scope of that permission (`withinScopeOfMinisterialPermission`,
   since s. 7(1) permits partial Ministerial permission).
(Note: s. 8(c) imposes additional filing requirements such as a signed affidavit and details of
previous warrants.) -/
def iftaApplicationPermitted (officerBps : Nat)
    (notifiedForEnumeratedApplicant priorMinisterPermission withinScopeOfMinisterialPermission : Bool) : Bool :=
  decide (iftaMinAuthorizedBps ≤ officerBps) &&
    notifiedForEnumeratedApplicant &&
    priorMinisterPermission &&
    withinScopeOfMinisterialPermission

/-- **s. 3(a)–(b) + s. 4 + s. 7(1)–(2):** BPS-19 is ineligible even with notification and full
permission; an unnotified officer or an application outside partial Ministerial permission is
barred; and no application can proceed without prior written Ministerial permission (no
emergency bypass is printed in the Act). -/
theorem ifta_application_gate :
    iftaApplicationPermitted 19 true true true = false ∧
    iftaApplicationPermitted 20 false true true = false ∧
    iftaApplicationPermitted 20 true false true = false ∧
    iftaApplicationPermitted 20 true true false = false ∧
    iftaApplicationPermitted 20 true true true = true ∧
    (∀ bps notif scope, iftaApplicationPermitted bps notif false scope = false) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro bps notif scope
  dsimp only [iftaApplicationPermitted]
  rw [Bool.and_false, Bool.false_and]

def iftaS14DurationText : StatutoryText :=
  { act := "Investigation for Fair Trial Act, 2013 (Act I of 2013)"
    citation := "Section 14 (exact Pakistan Code PDF wording)"
    pdfFile := iftaPdf
    pdfPage := 7
    verbatim := "14. Duration of warrant of interception. ___ Warrant shall be issued for a period of not longer than six days: Provided that it may be re-issued after the said period by the Judge upon the request of the authorized officer of the applicant, if, after examining the gist of the intelligence and evidence collected by the applicant thus far, he is satisfied that as a consequence of issuance of warrant, suitable progress is being made and there is sound justification for re-issuance of warrant for another period not exceeding sixty days. Thereafter, the same consideration shall apply for every request for reissue of warrant for further periods not exceeding sixty days at a time." }

/-- s. 14 as literally printed in this Pakistan Code PDF: initial warrant ceiling (`6` days). -/
def iftaInitialWarrantMaxDaysPrinted : Nat := 6

/-- s. 14 proviso: re-issue and subsequent re-issue warrant ceiling (`60` days at a time). -/
def iftaReissueWarrantMaxDays : Nat := 60

/-- s. 14: whether a positive warrant duration `days` lies within the printed ceiling
(`≤ 6` days on initial issue as printed in this PDF, `≤ 60` days on each re-issue). -/
def iftaWarrantDurationLawful (isReissue : Bool) (days : Nat) : Bool :=
  decide (0 < days) &&
    decide (days ≤ if isReissue then iftaReissueWarrantMaxDays else iftaInitialWarrantMaxDaysPrinted)

/-- Cumulative maximum surveillance span under the printed s. 14 text after `reissues` renewals:
`6 + 60 * reissues` days. -/
def iftaCumulativeMaxDaysPrinted (reissues : Nat) : Nat :=
  iftaInitialWarrantMaxDaysPrinted + iftaReissueWarrantMaxDays * reissues

/-- **s. 14 boundary & PDF printing anomaly:** on the literal text of the Pakistan Code PDF, a
60-day initial warrant exceeds the printed 6-day ceiling (a 10× gap against the 60-day re-issue
ceiling despite the proviso's phrase `"for another period not exceeding sixty days"`). -/
theorem ifta_s14_duration_boundaries_and_anomaly :
    iftaWarrantDurationLawful false 0 = false ∧
    iftaWarrantDurationLawful false 6 = true ∧
    iftaWarrantDurationLawful false 7 = false ∧
    iftaWarrantDurationLawful false 60 = false ∧
    iftaWarrantDurationLawful true 60 = true ∧
    iftaWarrantDurationLawful true 61 = false ∧
    iftaInitialWarrantMaxDaysPrinted * 10 = iftaReissueWarrantMaxDays ∧
    iftaCumulativeMaxDaysPrinted 2 = 126 := by decide +kernel

def iftaS17ServiceClockText : StatutoryText :=
  { act := "Investigation for Fair Trial Act, 2013 (Act I of 2013)"
    citation := "Section 17(1)"
    pdfFile := iftaPdf
    pdfPage := 8
    verbatim := "17. Method of executing the Warrant. ____ (1) Where the warrant is issued, the applicant in case of the warrant of interception, shall approach the designated agency or body, for serving the same on service provider in the manner provided for in Schedule III and the designated agency or body shall duly serve the said warrant on the service provider or give effect to it within seven days." }

/-- s. 17(1): service / execution clock on the Designated Agency or Body (`7 days`), applicable
specifically **in case of a warrant of interception** (not general non-interception surveillance).
Modeling note: s. 17(1) does not explicitly state whether the 7-day period runs from warrant
issuance or from when the applicant approaches the Designated Agency or Body; `clockStartDay`
represents the operative start date (taking warrant issue date as `clockStartDay` is a modeling
assumption). -/
def iftaServiceClockDays : Nat := 7

def iftaInterceptionWarrantServedInTime (clockStartDay servedDay : Nat) : Bool :=
  withinDays iftaServiceClockDays clockStartDay servedDay

theorem ifta_s17_service_clock (clockStartDay : Nat) :
    iftaInterceptionWarrantServedInTime clockStartDay (clockStartDay + 7) = true ∧
    iftaInterceptionWarrantServedInTime clockStartDay (clockStartDay + 8) = false :=
  ⟨withinDays_last_day 7 clockStartDay, withinDays_day_after 7 clockStartDay⟩

def iftaS27OversightAndS28BenchText : StatutoryText :=
  { act := "Investigation for Fair Trial Act, 2013 (Act I of 2013)"
    citation := "Section 27(1) and Section 28(1)"
    pdfFile := iftaPdf
    pdfPage := 10
    verbatim := "A Review Committee Comprising Ministers of Defence, Interior and Law shall on a six monthly basis call for reports from all the applicants about the warrants obtained by them | prefer a representation to the Chief Justice of High Court concerned, for Constitution of a Division Bench of two Judges for hearing in chambers." }

def iftaS29RepresentationClockText : StatutoryText :=
  { act := "Investigation for Fair Trial Act, 2013 (Act I of 2013)"
    citation := "Section 29(3)"
    pdfFile := iftaPdf
    pdfPage := 11
    verbatim := "(3) A person aggrieved by decision of a Judge under sub-section (2) may file a representation to the Chief Justice of High Court concerned within thirty days, for constitution of a Division Bench for hearing and deciding the representation in chambers." }

/-- s. 27(1): 3-Minister Review Committee calling reports every 6 months. -/
def iftaReviewCommitteeSize : Nat := 3
def iftaReviewIntervalMonths : Nat := 6

/-- s. 28(1): 2-Judge Division Bench hearing representations in chambers. -/
def iftaDivisionBenchSize : Nat := 2

/-- s. 29(3): 30-day clock for representation against a Judge's misuse-complaint decision.
(Note: s. 28 prints no time limit for an applicant's representation against warrant refusal.) -/
def iftaMisuseRepresentationDays : Nat := 30

def iftaMisuseReprTimely (decisionDay filedDay : Nat) : Bool :=
  withinDays iftaMisuseRepresentationDays decisionDay filedDay

theorem ifta_oversight_and_representation (decisionDay : Nat) :
    iftaReviewCommitteeSize = 3 ∧
    iftaReviewIntervalMonths = 6 ∧
    iftaDivisionBenchSize = 2 ∧
    iftaMisuseReprTimely decisionDay (decisionDay + 30) = true ∧
    iftaMisuseReprTimely decisionDay (decisionDay + 31) = false :=
  ⟨rfl, rfl, rfl,
   withinDays_last_day 30 decisionDay,
   withinDays_day_after 30 decisionDay⟩

def iftaS20S21PenaltiesText : StatutoryText :=
  { act := "Investigation for Fair Trial Act, 2013 (Act I of 2013)"
    citation := "Sections 20 and 21"
    pdfFile := iftaPdf
    pdfPage := 9
    verbatim := "shall be punished with fine upto ten million rupees. | the officials of the service provider and the concerned staff shall be punished with imprisonment which may extend to one year or with fine which may extend to ten million rupees." }

def iftaS26PenaltyText : StatutoryText :=
  { act := "Investigation for Fair Trial Act, 2013 (Act I of 2013)"
    citation := "Section 26"
    pdfFile := iftaPdf
    pdfPage := 10
    verbatim := "be punished with imprisonment of upto five years or with fine of upto ten million rupees or with both." }

def iftaS34S35S39Text : StatutoryText :=
  { act := "Investigation for Fair Trial Act, 2013 (Act I of 2013)"
    citation := "Sections 34(2), 35 and 39"
    pdfFile := iftaPdf
    pdfPage := 12
    verbatim := "(2) Any person who violates the provisions of sub-section (1), shall be punished with imprisonment of upto five years or with fine upto ten million rupees or with both. | be punished with imprisonment for upto three years and shall also be liable to fine. | for a period of one year from its coming into force the Federal Government may, by Order not inconsistent with the provisions of the Act, remove the difficulty." }

/-- The five penal offences created by the Investigation for Fair Trial Act, 2013. -/
inductive IftaOffence where
  /-- s. 20: service provider declining, failing or interfering in warrant execution. -/
  | serviceProviderNonCoop
  /-- s. 21: unauthorized disclosure or misuse of data by service-provider staff. -/
  | serviceProviderConfidentiality
  /-- s. 26: breach of secrecy / compromising future intelligence-gathering capabilities. -/
  | nonDisclosure
  /-- s. 34(2): misuse of intercepted material. -/
  | misuseInterceptedMaterial
  /-- s. 35: unauthorized surveillance or interception. -/
  | unauthorizedSurveillance
  deriving DecidableEq, Repr

/-- Exact statutory punishment bands under ss. 20, 21, 26, 34(2), 35. -/
def iftaPenalty : IftaOffence → Penalty
  | .serviceProviderNonCoop =>
      { maxMonths := 0, imprisonmentKind := .none,
        fineCap := some 10_000_000, mode := .fineOnly }
  | .serviceProviderConfidentiality =>
      { maxMonths := years 1, fineCap := some 10_000_000, mode := .orFine }
  | .nonDisclosure =>
      { maxMonths := years 5, fineCap := some 10_000_000, mode := .orBoth }
  | .misuseInterceptedMaterial =>
      { maxMonths := years 5, fineCap := some 10_000_000, mode := .orBoth }
  | .unauthorizedSurveillance =>
      { maxMonths := years 3, fineCap := none, mode := .alsoLiableToFine }

/-- s. 39: removal of difficulty clock (`1 year` = `12 months`). -/
def iftaRemovalOfDifficultyMonths : Nat := years 1

/-- **IFTA penalty structure:**
1. s. 20 is strictly fine-only (Rs. 10M);
2. s. 21 prints `"imprisonment ... or with fine"` omitting `"or with both"`;
3. s. 35 unauthorized surveillance has a lower prison cap (36 months) than s. 34(2) misuse
   (60 months), yet s. 35 forbids a fine alone AND prints no fine ceiling! -/
theorem ifta_penalty_structure :
    (iftaPenalty .serviceProviderNonCoop).hasImprisonment = false ∧
    (iftaPenalty .serviceProviderConfidentiality).mode = .orFine ∧
    (iftaPenalty .misuseInterceptedMaterial).maxMonths = 60 ∧
    (iftaPenalty .misuseInterceptedMaterial).fineAloneLawful = true ∧
    (iftaPenalty .unauthorizedSurveillance).maxMonths = 36 ∧
    (iftaPenalty .unauthorizedSurveillance).fineCap = none ∧
    (iftaPenalty .unauthorizedSurveillance).fineAloneLawful = false ∧
    iftaRemovalOfDifficultyMonths = 12 := by decide +kernel

def iftaScheduleIText : StatutoryText :=
  { act := "Investigation for Fair Trial Act, 2013 (Act I of 2013)"
    citation := "Schedule I, entries 1–4 (printed header cites Section 3(1) instead of 3(m))"
    pdfFile := iftaPdf
    pdfPage := 12
    verbatim := "SCHEDULE I See Section 3(1) 1. The Private Military Organizations Abolition and Prohibition Act, 1974, (IV of 1974) to the extent of terrorist activities; 2. Offences under the Prevention of Anti-National Activities Act, 1974 (VII of 1974) to the extent of terrorist activities; 3. Offences under the Anti-Terrorism Act, 1997 (XXVII of 1997); 4. Offences under the Pakistan Nuclear Regulatory Authority Ordinance, 2001 (III of 2001) to the extent of terrorist activities;" }

/-- Schedule I lists 5 scheduled statutes (entries 1–4 on p. 12, entry 5 NCA Act 2010 on p. 13). -/
def iftaScheduledStatuteCount : Nat := 5

theorem ifta_schedule_count : iftaScheduledStatuteCount = 5 := rfl


/-! ## 2. Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016) -/

def gasS2DistributionPressureText : StatutoryText :=
  { act := "Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)"
    citation := "Section 2(1)(c)"
    pdfFile := gasPdf
    pdfPage := 3
    verbatim := "a gas pipeline used for transportation of natural gas at a pressure not exceeding 300 Psig or such pressure as the Oil and Gas Regularity Authority may prescribe from time to time" }

def gasS2MainPressureText : StatutoryText :=
  { act := "Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)"
    citation := "Section 2(1)(k)"
    pdfFile := gasPdf
    pdfPage := 4
    verbatim := "a transmission line with gas at a pressure of not less than 300 Psig or such pressure as the Oil and Gas Regularity Authority may prescribe from time to time" }

/-- s. 2(1)(c): default distribution-pipeline pressure test (`≤ 300 Psig`). -/
def gasDistributionPressureOk (psig : Nat) : Bool := decide (psig ≤ 300)

/-- s. 2(1)(k): default main-pipeline pressure test (`≥ 300 Psig`). -/
def gasMainPressureOk (psig : Nat) : Bool := decide (300 ≤ psig)

/-- **s. 2(1)(c) vs. s. 2(1)(k) boundary overlap:** the statutory pressure clauses overlap at
one and only one integer value — exactly `300 Psig` (`≤ 300` and `≥ 300` both hold). -/
theorem gas_pipeline_pressure_overlap_iff (psig : Nat) :
    (gasDistributionPressureOk psig = true ∧ gasMainPressureOk psig = true) ↔ psig = 300 := by
  dsimp only [gasDistributionPressureOk, gasMainPressureOk]
  constructor
  · intro ⟨h1, h2⟩
    exact Nat.le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2)
  · intro h
    subst h
    exact ⟨rfl, rfl⟩

def gasS5AmicusText : StatutoryText :=
  { act := "Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)"
    citation := "Section 5(9)"
    pdfFile := gasPdf
    pdfPage := 7
    verbatim := "(9) The Gas Utility Court may, if it so requires, be assisted in technical aspects of the natural gas sector involved in any case by an amicus curiae who has at least ten years experience in the relevant field." }

/-- s. 5(9): minimum technical experience for an amicus curiae (`10 years` **in the relevant field**). -/
def gasAmicusMinExpYears : Nat := 10

def gasAmicusQualified (expYears : Nat) (inRelevantField : Bool) : Bool :=
  inRelevantField && decide (gasAmicusMinExpYears ≤ expYears)

theorem gas_amicus_threshold :
    gasAmicusQualified 9 true = false ∧
    gasAmicusQualified 10 false = false ∧
    gasAmicusQualified 10 true = true := ⟨rfl, rfl, rfl⟩

def gasS7LeaveToDefendText : StatutoryText :=
  { act := "Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)"
    citation := "Section 7(2)"
    pdfFile := gasPdf
    pdfPage := 8
    verbatim := "(2) The defendant shall file the application for leave to defend within twenty-one days of the date of first service, provided that where service has been validly effected only through publication in the newspapers, the Gas Utility Court may extend the time for filing an application for leave to defend if satisfied that the defendant did not have knowledge thereof." }

/-- s. 7(2): leave-to-defend clock (`21 days` from first service). -/
def gasLeaveToDefendDays : Nat := 21

/-- s. 7(2) with proviso: timely within 21 days of first service, OR where service was validly
effected *only* by newspaper publication and the Court is satisfied the defendant lacked
knowledge, filed on or before the Court-granted `extendedDeadlineDay` (with
`firstServiceDay ≤ filedDay`). -/
def gasLeaveToDefendPermitted (firstServiceDay filedDay : Nat)
    (serviceOnlyByPublication lackedKnowledge : Bool)
    (extendedDeadlineDay : Option Nat) : Bool :=
  withinDays gasLeaveToDefendDays firstServiceDay filedDay ||
    match extendedDeadlineDay with
    | none => false
    | some extDay =>
        serviceOnlyByPublication && lackedKnowledge &&
          decide (firstServiceDay ≤ filedDay) && decide (filedDay ≤ extDay)

theorem gas_s7_leave_to_defend (d : Nat) :
    gasLeaveToDefendPermitted d (d + 21) false false none = true ∧
    gasLeaveToDefendPermitted d (d + 22) false false none = false ∧
    gasLeaveToDefendPermitted d (d + 28) true true (some (d + 28)) = true ∧
    gasLeaveToDefendPermitted d (d + 29) true true (some (d + 28)) = false ∧
    gasLeaveToDefendPermitted d (d + 22) false true (some (d + 28)) = false := by
  dsimp only [gasLeaveToDefendPermitted, gasLeaveToDefendDays]
  have h21 : withinDays 21 d (d + 21) = true := withinDays_last_day 21 d
  have h22 : withinDays 21 d (d + 22) = false := withinDays_day_after 21 d
  have h28 : withinDays 21 d (d + 28) = false := by
    dsimp only [withinDays]
    have hlt : d + 21 < d + 28 := Nat.add_lt_add_left (by decide +kernel) d
    rw [decide_eq_false (Nat.not_le_of_gt hlt)]
    exact Bool.and_false _
  have h29 : withinDays 21 d (d + 29) = false := by
    dsimp only [withinDays]
    have hlt : d + 21 < d + 29 := Nat.add_lt_add_left (by decide +kernel) d
    rw [decide_eq_false (Nat.not_le_of_gt hlt)]
    exact Bool.and_false _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h21]; rfl
  · rw [h22]; rfl
  · rw [h28, decide_eq_true (Nat.le_add_right d 28), decide_eq_true (Nat.le_refl (d + 28))]; rfl
  · rw [h29, decide_eq_true (Nat.le_add_right d 29),
        decide_eq_false (Nat.not_succ_le_self (d + 28))]; rfl
  · rw [h22]; rfl

def gasS8S9S10ClocksText : StatutoryText :=
  { act := "Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)"
    citation := "Sections 8, 9(1)–(4), and 10(1)"
    pdfFile := gasPdf
    pdfPage := 9
    verbatim := "within thirty days of the date of the decree, or where the summons was not duly served when he has knowledge of the decree, apply to the Gas Utility Court for an order to set it aside | allow him to make the application within ten days of the order. | shall be disposed of within ninety days from the day on which leave was granted, and in case proceedings continue beyond the said period the defendant may be required to furnish security in such amount as the Gas Utility Court deems fit | except in extraordinary circumstances and for reasons to be recorded, a Gas Utility Court shall not allow adjournments of more than seven days. | compensation not exceeding one million rupees | heard by the Gas Utility Court for execution of its decree on the expiry of thirty days from the date of pronouncement of judgment and decree" }

def gasS10ObjAndS13AppealText : StatutoryText :=
  { act := "Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)"
    citation := "Section 10(4) and Section 13(1)"
    pdfFile := gasPdf
    pdfPage := 10
    verbatim := "shall complete such process within thirty days of filing of the claims or objections. | may, within thirty days of such judgment, decree, sentence or final order, prefer an appeal to the High Court." }

def gasS13DisposalAndStayText : StatutoryText :=
  { act := "Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)"
    citation := "Section 13(4), (6) and (7)"
    pdfFile := gasPdf
    pdfPage := 11
    verbatim := "(4) In case an appeal under sub-section (1) is admitted, it shall be decided within ninety days from the date of admission. | (6) No appeal, review or revision shall lie against an order accepting or rejecting an application for leave to defend, or any interlocutory order of the Gas Utility Court which does not dispose of the entire case before the Gas Utility Court. | (7) Any order for stay of execution of a decree shall automatically lapse on the expiry of six months from the date of the order" }

/-- Gas Utility Court and High Court procedural clocks under ss. 8, 9, 10, 13. -/
def gasSetAsideDecreeDays : Nat := 30
def gasLeaveAfterSetAsideDays : Nat := 10
def gasSuitDisposalDays : Nat := 90
def gasMaxAdjournmentDays : Nat := 7
def gasFrivolousCompensationCapRs : Nat := 1_000_000
def gasExecutionWaitDays : Nat := 30
def gasExecutionObjectionDays : Nat := 30
def gasAppealDays : Nat := 30
def gasAppealDisposalDays : Nat := 90
def gasStayLapseMonths : Nat := 6

/-- s. 8: application to set aside an ex-parte decree under s. 7(1) is timely within 30 days of
the decree date, OR, where summons was not duly served, within 30 days of knowledge of the
decree. -/
def gasSetAsideApplicationTimely (decreeDay knowledgeDay filedDay : Nat)
    (summonsDulyServed : Bool) : Bool :=
  withinDays gasSetAsideDecreeDays (if summonsDulyServed then decreeDay else knowledgeDay) filedDay

/-- s. 9(3): adjournment up to 7 days is permitted unconditionally; longer adjournments are
barred *except* in extraordinary circumstances for reasons to be recorded. -/
def gasAdjournmentPermitted (adjournmentDays : Nat)
    (extraordinaryWithRecordedReasons : Bool) : Bool :=
  decide (adjournmentDays ≤ gasMaxAdjournmentDays) || extraordinaryWithRecordedReasons

/-- s. 10(1): execution hearing occurs on or after expiry of 30 days from decree pronouncement. -/
def gasExecutionHearingRipe (decreeDay hearingDay : Nat) : Bool :=
  decide (decreeDay + gasExecutionWaitDays ≤ hearingDay)

/-- s. 13(1) & (6): whether an order of a Gas Utility Court is appealable to the High Court
under s. 13(1). Final orders (as well as judgments, decrees, and sentences) are appealable;
leave-to-defend orders and interlocutory orders *not disposing of the entire case* are barred
under s. 13(6). -/
inductive GasOrderKind where
  | judgmentOrDecree
  | sentence
  | finalOrder
  | leaveToDefendOrder
  | interlocutoryNotDisposingEntireCase
  deriving DecidableEq, Repr

def gasOrderAppealable : GasOrderKind → Bool
  | .judgmentOrDecree | .sentence | .finalOrder => true
  | .leaveToDefendOrder | .interlocutoryNotDisposingEntireCase => false

/-- **ss. 8–10, 13 procedural clocks:** verifies exact day/month ceilings, s. 8 knowledge
alternative when summons was not duly served, s. 9(3) extraordinary-circumstances adjournment
exception, execution waiting period, and s. 13(1)/(6) final-order vs. interlocutory rules. -/
theorem gas_court_procedural_clocks (d k : Nat) :
    gasSetAsideApplicationTimely d k (d + 30) true = true ∧
    gasSetAsideApplicationTimely d k (d + 31) true = false ∧
    gasSetAsideApplicationTimely d k (k + 30) false = true ∧
    gasSetAsideApplicationTimely d k (k + 31) false = false ∧
    withinDays gasLeaveAfterSetAsideDays d (d + 10) = true ∧
    withinDays gasSuitDisposalDays d (d + 90) = true ∧
    withinDays gasSuitDisposalDays d (d + 91) = false ∧
    gasAdjournmentPermitted 7 false = true ∧
    gasAdjournmentPermitted 8 false = false ∧
    gasAdjournmentPermitted 8 true = true ∧
    gasFrivolousCompensationCapRs = 1_000_000 ∧
    gasExecutionHearingRipe d (d + 29) = false ∧
    gasExecutionHearingRipe d (d + 30) = true ∧
    withinDays gasAppealDays d (d + 30) = true ∧
    withinDays gasAppealDisposalDays d (d + 90) = true ∧
    gasStayLapseMonths = 6 ∧
    gasOrderAppealable .finalOrder = true ∧
    gasOrderAppealable .leaveToDefendOrder = false ∧
    gasOrderAppealable .interlocutoryNotDisposingEntireCase = false := by
  refine ⟨withinDays_last_day 30 d, withinDays_day_after 30 d,
    withinDays_last_day 30 k, withinDays_day_after 30 k,
    withinDays_last_day 10 d,
    withinDays_last_day 90 d, withinDays_day_after 90 d,
    rfl, rfl, rfl, rfl, ?_, ?_,
    withinDays_last_day 30 d, withinDays_last_day 90 d, rfl, rfl, rfl, rfl⟩
  · dsimp only [gasExecutionHearingRipe, gasExecutionWaitDays]
    have hlt : d + 29 < d + 30 := Nat.add_lt_add_left (by decide +kernel) d
    exact decide_eq_false (Nat.not_le_of_gt hlt)
  · dsimp only [gasExecutionHearingRipe, gasExecutionWaitDays]
    exact decide_eq_true (Nat.le_refl (d + 30))

def gasS9Sub2Text : StatutoryText :=
  { act := "Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)"
    citation := "Section 9(2)"
    pdfFile := gasPdf
    pdfPage := 9
    verbatim := "(2) The requirement of furnishing security under sub-section (1) shall be dispensed with if, in the opinion of the Gas Utility Court, the delay is not attributable to the conduct of the defendant." }

def gasS20NoTimeBarText : StatutoryText :=
  { act := "Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)"
    citation := "Section 20"
    pdfFile := gasPdf
    pdfPage := 12
    verbatim := "20. Penalties not to affect other liabilities.-The penalties imposed under sections 14 to 19 shall be in addition to, and not in derogation of, any liability in respect of the payment of compensation which the offender may have incurred and no time bar shall apply in respect to either granting compensation or ordering recovery of arrears of dues of any kind or in respect to initiating proceedings" }

/-- s. 9(1)–(2): the Gas Utility Court *may* require the defendant to furnish security if suit
proceedings continue beyond 90 days from grant of leave, EXCEPT that s. 9(2) mandates dispensing
with security whenever the delay is not attributable to the defendant's conduct. -/
def gasPost90DaySecurityPermitted (leaveDay currentDay : Nat)
    (delayAttributableToDefendant : Bool) : Bool :=
  decide (leaveDay + gasSuitDisposalDays < currentDay) && delayAttributableToDefendant

/-- s. 20: statutory abolition of limitation bars for gas compensation / arrears recovery. -/
def gasArrearsRecoveryTimeBarred (_elapsedDays : Nat) : Bool := false

theorem gas_s9_security_and_s20_no_time_bar (leaveDay elapsed : Nat) :
    gasPost90DaySecurityPermitted leaveDay (leaveDay + 90) true = false ∧
    gasPost90DaySecurityPermitted leaveDay (leaveDay + 91) true = true ∧
    gasPost90DaySecurityPermitted leaveDay (leaveDay + 91) false = false ∧
    gasArrearsRecoveryTimeBarred elapsed = false := by
  dsimp only [gasPost90DaySecurityPermitted, gasSuitDisposalDays, gasArrearsRecoveryTimeBarred]
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [decide_eq_false (Nat.lt_irrefl (leaveDay + 90))]; rfl
  · rw [decide_eq_true (Nat.lt_succ_self (leaveDay + 90))]; rfl
  · exact Bool.and_false _

def gasS14S15PenaltiesText : StatutoryText :=
  { act := "Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)"
    citation := "Sections 14(2), 15(2), and 16 (opening)"
    pdfFile := gasPdf
    pdfPage := 11
    verbatim := "shall he punished with rigorous imprisonment which may extend to fourteen years but shall not be less than seven years and with fine which may extend to ten million rupees. | shall be punished with rigorous imprisonment which may extend to ten years but shall not be less than five years and with fine which may extend to three million rupees. | 16. Tampering with gas meter by domestic consumer, etc.-Any person being the domestic consumer who does tampering or abets in tampering with any gas meter, regulator, meter index or gas" }

def gasS16ToS21PenaltiesText : StatutoryText :=
  { act := "Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)"
    citation := "Sections 16 (penalty), 17, 18, 19, and 21(1)"
    pdfFile := gasPdf
    pdfPage := 12
    verbatim := "shall be punished with imprisonment for a term which may extend to six months, or with fine which may extend to one hundred thousand rupees, or with both. | 17. Tampering with gas meter by industrial or commercial consumer, etc.-Any person, being industrial or commercial consumer, who does tampering or abets in tampering with any gas meter, regulator, meter index or gas connection or any other related system and equipment, whether to commit theft of gas or for the purpose of unauthorized distribution or supply of gas shall be punished with imprisonment which may extend to ten years but shall not be less than five years, or with fine which may extend to five million rupees, or with both. | shall be punished with rigorous imprisonment which may extend to fourteen years but shall not be less than seven years and with fine which shall not be less than one million rupees. | shall be punishable with imprisonment for a term which may extend to seven years or with a fine which may extend to five million rupees, or with both. | shall be punishable with fine which may extend to five million rupees and, in the case of a continuing default, with a daily fine which may extend to one hundred thousand rupees." }

/-- Offences punishable under the Gas (Theft Control and Recovery) Act, 2016. -/
inductive GasOffence where
  /-- s. 14(2): tampering with main transmission/transportation pipeline. -/
  | mainPipelineTampering
  /-- s. 15(2): tampering with auxiliary or distribution pipeline. -/
  | auxOrDistPipelineTampering
  /-- s. 16: gas meter tampering by domestic consumer. -/
  | domesticMeterTampering
  /-- s. 17: gas meter tampering by industrial or commercial consumer. -/
  | industrialCommercialMeterTampering
  /-- s. 18: damaging/destroying transmission/transportation lines by subversion. -/
  | transmissionSubversion
  /-- s. 19: maliciously wasting gas or injuring pipeline/works. -/
  | maliciousWasteOrInjury
  /-- s. 21(1): residual offence or default (base fine; see `gasResidualMaxFine` for daily). -/
  | residualDefault
  deriving DecidableEq, Repr

/-- Exact statutory punishment bands under ss. 14–19 and 21(1). -/
def gasPenalty : GasOffence → Penalty
  | .mainPipelineTampering =>
      { minMonths := years 7, maxMonths := years 14, imprisonmentKind := .rigorous,
        fineCap := some 10_000_000, mode := .andFine }
  | .auxOrDistPipelineTampering =>
      { minMonths := years 5, maxMonths := years 10, imprisonmentKind := .rigorous,
        fineCap := some 3_000_000, mode := .andFine }
  | .domesticMeterTampering =>
      { minMonths := 0, maxMonths := 6, imprisonmentKind := .unspecified,
        fineCap := some 100_000, mode := .orBoth }
  | .industrialCommercialMeterTampering =>
      { minMonths := years 5, maxMonths := years 10, imprisonmentKind := .unspecified,
        fineCap := some 5_000_000, mode := .orBoth }
  | .transmissionSubversion =>
      { minMonths := years 7, maxMonths := years 14, imprisonmentKind := .rigorous,
        fineFloor := 1_000_000, fineCap := none, mode := .andFine }
  | .maliciousWasteOrInjury =>
      { minMonths := 0, maxMonths := years 7, imprisonmentKind := .unspecified,
        fineCap := some 5_000_000, mode := .orBoth }
  | .residualDefault =>
      { minMonths := 0, maxMonths := 0, imprisonmentKind := .none,
        fineCap := some 5_000_000, mode := .fineOnly }

/-- s. 21(1): maximum total fine for a residual offence with `continuingDays` days of
continuing default (`Rs. 5,000,000 + Rs. 100,000 * continuingDays`). -/
def gasResidualMaxFine (continuingDays : Nat) : Nat :=
  5_000_000 + 100_000 * continuingDays

/-- **Domestic vs. industrial/commercial & pipeline comparison:**
- Industrial/commercial meter tampering (s. 17) carries 20× the prison cap (120 vs. 6 months)
  and 50× the fine cap (Rs. 5M vs. Rs. 100k) of domestic meter tampering (s. 16).
- Yet s. 17 permits a fine alone (`.orBoth`), whereas s. 15(2) auxiliary/distribution pipeline
  tampering requires *both* 5–10 years rigorous imprisonment and fine (`.andFine`) while
  capping the fine lower (Rs. 3M vs. Rs. 5M).
- s. 18 subversion is the sole band with a statutory fine *floor* (Rs. 1M) and no ceiling. -/
theorem gas_penalty_bands_and_contrasts :
    (gasPenalty .domesticMeterTampering).maxMonths * 20 =
      (gasPenalty .industrialCommercialMeterTampering).maxMonths ∧
    (gasPenalty .domesticMeterTampering).fineCap = some 100_000 ∧
    (gasPenalty .industrialCommercialMeterTampering).fineCap = some 5_000_000 ∧
    (gasPenalty .industrialCommercialMeterTampering).fineAloneLawful = true ∧
    (gasPenalty .auxOrDistPipelineTampering).fineAloneLawful = false ∧
    (gasPenalty .auxOrDistPipelineTampering).fineCap = some 3_000_000 ∧
    (gasPenalty .transmissionSubversion).fineFloor = 1_000_000 ∧
    (gasPenalty .transmissionSubversion).fineCap = none ∧
    (gasPenalty .transmissionSubversion).fineWithinBand 999_999 = false ∧
    (gasPenalty .transmissionSubversion).fineWithinBand 1_000_000 = true ∧
    (gasPenalty .residualDefault).hasImprisonment = false ∧
    gasResidualMaxFine 10 = 6_000_000 := by decide +kernel

def gasS22SuspensionText : StatutoryText :=
  { act := "Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)"
    citation := "Section 22"
    pdfFile := gasPdf
    pdfPage := 12
    verbatim := "22. Suspension of supply of gas.-The supply of gas to any person found guilty and convicted by a Gas Utility Court of any offence mentioned in sections 14 to 19 shall remain suspended by the Gas Utility Company for a period of one year:" }

def gasS23S24S25PowersAndRewardText : StatutoryText :=
  { act := "Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)"
    citation := "Sections 23, 24, and 25(1)–(3)"
    pdfFile := gasPdf
    pdfPage := 13
    verbatim := "any officer or employee of a Gas Utility Company not below BPS 17 or equivalent authorized, in this behalf by the Gas Utility Company, may search any premises | all offences under this Act if committed by any person other than a domestic consumer shall be cognizable and non-bailable. | conduct an inquiry thereon within a period of fifteen days. | Provided that the informer shall not be entitled to receive any reward if such information does not result in any recovery by a Gas Utility Company: Provided further that the reward shall not be applicable to any fine, security or costs imposed under section 12. (3) The amount of reward to a person who gives information to a Gas Utility Company under sub-section (1) shall be five percent of any recovered amount." }

def gasS29DepositClockText : StatutoryText :=
  { act := "Gas (Theft Control and Recovery) Act, 2016 (Act XI of 2016)"
    citation := "Section 29(1), proviso"
    pdfFile := gasPdf
    pdfPage := 14
    verbatim := "within a period of thirty days of the aforesaid date or at the time of filing the suit, application or appeal, as the case may be, deposits with the Gas Utility Court the amount assessed against him by the Gas Utility Company" }

/-- s. 22: statutory suspension period on conviction under ss. 14–19 (`1 year` = `12 months`,
subject to proviso allowing earlier resumption by Court order). -/
def gasSuspensionMonths : Nat := years 1

/-- s. 23: minimum search officer rank (`BPS-17`). -/
def gasSearchMinBps : Nat := 17

/-- s. 24: one-way statutory override notwithstanding the Code of Criminal Procedure, 1898 —
all offences under this Act committed by any person *other than a domestic consumer* are
forcibly cognizable and non-bailable.
Important scope note: `false` for a domestic consumer means ONLY that s. 24 does not trigger
its special override; it does NOT render serious offences (such as s. 14(2) 7–14-year main
pipeline tampering or s. 18 subversion) bailable or non-cognizable under the CrPC 1898 Second
Schedule ("Offences against other laws"). -/
def gasS24OverridesToCognizableNonBailable (isDomesticConsumer : Bool) : Bool :=
  !isDomesticConsumer

/-- s. 25(1): inquiry clock on written informer report (`15 days`). -/
def gasInformerInquiryDays : Nat := 15

/-- s. 25(2)–(3): exact informer reward in **paisas** (`5%` of `eligibleRecoveredRs` rupees =
`5 * eligibleRecoveredRs` paisas, excluding s. 12 fine/security/costs; exact with zero rounding
for every whole-rupee recovery, e.g. Rs. 10 → 50 paisas, Rs. 2,000,000 → 10,000,000 paisas =
Rs. 100,000). -/
def gasInformerRewardPaisas (eligibleRecoveredRs : Nat) : Nat := 5 * eligibleRecoveredRs

/-- s. 25(2)–(3): whole-rupee floor of the informer reward (`(5 * eligibleRecoveredRs) / 100`;
exact when `20 ∣ eligibleRecoveredRs`, floors fractional paisas otherwise). -/
def gasInformerRewardRs (eligibleRecoveredRs : Nat) : Nat :=
  gasInformerRewardPaisas eligibleRecoveredRs / 100

/-- Exact cross-multiplied 5% identity (`20 * reward = eligibleRecovered` in any common unit,
such as paisas where `20 * gasInformerRewardPaisas r = 100 * r` holds for every whole-rupee
recovery `r`, or whole rupees when `20 ∣ eligibleRecovered`). -/
def gasInformerRewardExact (eligibleRecovered reward : Nat) : Prop :=
  20 * reward = eligibleRecovered

/-- s. 29(1) proviso: 30-day deposit window for pre-commencement disconnection injunctions. -/
def gasDisconnectionDepositDays : Nat := 30

theorem gas_powers_arrest_and_reward (r : Nat) :
    gasSuspensionMonths = 12 ∧
    gasSearchMinBps = 17 ∧
    gasS24OverridesToCognizableNonBailable true = false ∧
    gasS24OverridesToCognizableNonBailable false = true ∧
    gasInformerInquiryDays = 15 ∧
    gasInformerRewardPaisas 0 = 0 ∧
    gasInformerRewardPaisas 10 = 50 ∧
    gasInformerRewardRs 2_000_000 = 100_000 ∧
    gasInformerRewardExact (100 * r) (gasInformerRewardPaisas r) ∧
    gasInformerRewardExact (20 * r) r ∧
    gasDisconnectionDepositDays = 30 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  dsimp only [gasInformerRewardExact, gasInformerRewardPaisas]
  rw [← z_mul_assoc]


/-! ## 3. Intellectual Property Organization of Pakistan Act, 2012 (Act XXII of 2012) -/

def ipoS4BoardCompText : StatutoryText :=
  { act := "Intellectual Property Organization of Pakistan Act, 2012 (Act XXII of 2012)"
    citation := "Section 4(1)–(2)(a)"
    pdfFile := ipoPdf
    pdfPage := 4
    verbatim := "constitute a Policy Board of the Organization consisting of the Chairman and fourteen other Members as specified in sub-section (2). (2) The Board shall consist of the following, namely:(a) five Member from the public sector" }

def ipoS4MembersProxyTenureText : StatutoryText :=
  { act := "Intellectual Property Organization of Pakistan Act, 2012 (Act XXII of 2012)"
    citation := "Section 4(2)(b)–(c), (5), (6), (7), (8) and Section 5"
    pdfFile := ipoPdf
    pdfPage := 5
    verbatim := "(b) five Members to be appointed by the Federal Government from private sector; and (c) four Members from the provinces, as recommended by the Provincial Governments to be appointed by the Federal Government. | authorize an officer, not below the rank an officer of BPS-20 of his Division. (6) The Chairman shall, in the event of a tie, have a casting vote. (7) The Members from private sector shall be appointed by the Federal Government for a term of three years and shall be eligible for re-appointment for a second term of three years. (8) In case of death, resignation or removal of a Member another person may be appointed as a Member for the term specified at sub-section (7). | increase or decrease the number of Members of the Board" }

/-- Default statutory Policy Board composition under s. 4(1)–(2) (subject to s. 5 variation). -/
def ipoBoardChairman : Nat := 1
def ipoBoardPublicMembers : Nat := 5
def ipoBoardPrivateMembers : Nat := 5
def ipoBoardProvincialMembers : Nat := 4
def ipoBoardDefaultTotal : Nat :=
  ipoBoardChairman + ipoBoardPublicMembers + ipoBoardPrivateMembers + ipoBoardProvincialMembers

/-- s. 4(5): minimum rank of officer authorized to represent an absent ex-officio member. -/
def ipoProxyMinBps : Nat := 20

/-- s. 4(7)–(8): private-sector member term (`3 years`) and maximum consecutive terms (`2`).
(Drafting anomaly: s. 4(7) prints no initial term length for the 4 provincial members under
s. 4(2)(c), yet s. 4(8) appoints a replacement for *any* Member upon death, resignation, or
removal `"for the term specified at sub-section (7)"` — thus applying the 3-year term to
replacement provincial seats by cross-reference.) -/
def ipoPrivateMemberTermYears : Nat := 3
def ipoPrivateMemberMaxTerms : Nat := 2
def ipoPrivateMemberMaxYears : Nat := ipoPrivateMemberTermYears * ipoPrivateMemberMaxTerms

theorem ipo_board_composition_and_private_tenure :
    ipoBoardDefaultTotal = 15 ∧
    ipoBoardPublicMembers + ipoBoardPrivateMembers + ipoBoardProvincialMembers = 14 ∧
    ipoProxyMinBps = 20 ∧
    ipoPrivateMemberMaxYears = 6 := by decide +kernel

def ipoS8S9S12Text : StatutoryText :=
  { act := "Intellectual Property Organization of Pakistan Act, 2012 (Act XXII of 2012)"
    citation := "Sections 8(2)–(3), 9(1), 9(4), and 12(2)"
    pdfFile := ipoPdf
    pdfPage := 7
    verbatim := "(2) The Board shall meet as often as may be necessary for the performance of its functions but it shall meet not less than two times in a calendar year. (3) A simple majority of the total membership shall constitute the quorum for a meeting of the Board. Agenda of the meeting shall be presented only once the quorum is complete. The decision in the Board shall be adopted by simple majority of the Members present and voting. | appointed by the Federal Government for a term of three years. | (4) A vacancy in the Organization caused by the death or resignation of the Chairman shall be filled by the Federal Government within ninety days of the occurrence of such vacancy. | unless he is a Federal Government officer of not below the rank of BPS 21." }

/-- s. 8(2): minimum Board meetings per calendar year. -/
def ipoBoardMinMeetingsPerYear : Nat := 2

/-- s. 8(3): simple majority of positive total membership (`0 < total ∧ present ≤ total ∧ total < 2 * present`). -/
def ipoQuorumMet (totalMembership present : Nat) : Bool :=
  decide (0 < totalMembership) &&
    decide (present ≤ totalMembership) &&
    decide (totalMembership < 2 * present)

/-- s. 8(3) + s. 4(6): Board resolution passes ONLY when quorum is complete (s. 8(3) expressly
bars even presenting the agenda until quorum is complete, and votes cast cannot exceed `present`),
and either `votesAgainst < votesFor` or an exact positive tie is broken by the Chairman's
casting vote. -/
def ipoResolutionCarried (totalMembership present votesFor votesAgainst : Nat)
    (chairmanCastingVoteFor : Bool) : Bool :=
  ipoQuorumMet totalMembership present &&
    decide (votesFor + votesAgainst ≤ present) &&
    (decide (votesAgainst < votesFor) ||
      (decide (0 < votesFor) && decide (votesFor = votesAgainst) && chairmanCastingVoteFor))

/-- s. 9(1) & (4): Chairman term (`3 years`) and 90-day vacancy-filling clock specifically for a
vacancy caused by **death or resignation** of the Chairman. -/
def ipoChairmanTermYears : Nat := 3
def ipoChairmanVacancyFillDays : Nat := 90

/-- s. 12(2): minimum rank of Director-General (`BPS-21`). -/
def ipoDirectorGeneralMinBps : Nat := 21

/-- **s. 8(3) + s. 4(6) exact quorum & tie-break:** on the default 15-member Board, quorum
requires at least 8 members (7 fails — and blocks carrying even a unanimous 7–0 vote because
s. 8(3) bars presenting the agenda without quorum), while once quorum is complete any positive
tie is broken strictly by the Chairman's casting vote. -/
theorem ipo_quorum_voting_and_officers (k : Nat) (hk : 0 < k) :
    ipoBoardMinMeetingsPerYear = 2 ∧
    ipoQuorumMet 0 0 = false ∧
    ipoQuorumMet ipoBoardDefaultTotal 7 = false ∧
    ipoQuorumMet ipoBoardDefaultTotal 8 = true ∧
    ipoResolutionCarried ipoBoardDefaultTotal 7 7 0 true = false ∧
    ipoResolutionCarried (2 * k) (2 * k) k k false = false ∧
    ipoResolutionCarried (2 * k) (2 * k) k k true = true ∧
    ipoChairmanTermYears = 3 ∧
    ipoChairmanVacancyFillDays = 90 ∧
    ipoDirectorGeneralMinBps = 21 := by
  have h2k_pos : 0 < 2 * k := Nat.lt_of_lt_of_le hk (Nat.le_mul_of_pos_left k (by decide +kernel))
  have h2k_lt_4k : 2 * k < 2 * (2 * k) := by
    have h1 : 2 * (2 * k) = 2 * k + 2 * k := Nat.two_mul (2 * k)
    rw [h1]
    exact Nat.lt_add_of_pos_right h2k_pos
  have hq : ipoQuorumMet (2 * k) (2 * k) = true := by
    dsimp only [ipoQuorumMet]
    rw [decide_eq_true h2k_pos, decide_eq_true (Nat.le_refl (2 * k)), decide_eq_true h2k_lt_4k]
    rfl
  have hsum : k + k ≤ 2 * k := Nat.le_of_eq (Nat.two_mul k).symm
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩
  · dsimp only [ipoResolutionCarried]
    rw [hq, decide_eq_true hsum, decide_eq_false (Nat.lt_irrefl k),
        decide_eq_true hk, decide_eq_true rfl]
    rfl
  · dsimp only [ipoResolutionCarried]
    rw [hq, decide_eq_true hsum, decide_eq_false (Nat.lt_irrefl k),
        decide_eq_true hk, decide_eq_true rfl]
    rfl

/-- **s. 5 + s. 8(3) general simple-majority quorum law:** even when the Federal Government
alters Board size under s. 5 to any positive even size `2 * k` or odd size `2 * k + 1`,
attendance of `k` fails quorum while attendance of `k + 1` satisfies quorum. -/
theorem ipo_quorum_general (k : Nat) (hk : 0 < k) :
    ipoQuorumMet (2 * k) k = false ∧
    ipoQuorumMet (2 * k) (k + 1) = true ∧
    ipoQuorumMet (2 * k + 1) k = false ∧
    ipoQuorumMet (2 * k + 1) (k + 1) = true := by
  dsimp only [ipoQuorumMet]
  have h2k_pos : 0 < 2 * k := Nat.lt_of_lt_of_le hk (Nat.le_mul_of_pos_left k (by decide +kernel))
  have h2k1_pos : 0 < 2 * k + 1 := Nat.zero_lt_succ (2 * k)
  have hk_le_2k : k ≤ 2 * k := Nat.le_mul_of_pos_left k (by decide +kernel)
  have hk1_le_2k : k + 1 ≤ 2 * k := by
    have h2 : 2 * k = k + k := by rw [Nat.two_mul]
    rw [h2]
    exact Nat.add_le_add_left hk k
  have hk_le_2k1 : k ≤ 2 * k + 1 := Nat.le_trans hk_le_2k (Nat.le_succ (2 * k))
  have hk1_le_2k1 : k + 1 ≤ 2 * k + 1 := Nat.le_trans hk1_le_2k (Nat.le_succ (2 * k))
  have h2k_lt : 2 * k < 2 * (k + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.lt_add_of_pos_right (by decide +kernel)
  have h2k1_lt : 2 * k + 1 < 2 * (k + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_lt_add_left (by decide +kernel) (2 * k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [decide_eq_true h2k_pos, decide_eq_true hk_le_2k, decide_eq_false (Nat.lt_irrefl (2 * k))]
    rfl
  · rw [decide_eq_true h2k_pos, decide_eq_true hk1_le_2k, decide_eq_true h2k_lt]
    rfl
  · rw [decide_eq_true h2k1_pos, decide_eq_true hk_le_2k1,
        decide_eq_false (Nat.not_lt_of_ge (Nat.le_succ (2 * k)))]
    rfl
  · rw [decide_eq_true h2k1_pos, decide_eq_true hk1_le_2k1, decide_eq_true h2k1_lt]
    rfl

def ipoS15TrialClockText : StatutoryText :=
  { act := "Intellectual Property Organization of Pakistan Act, 2012 (Act XXII of 2012)"
    citation := "Section 15"
    pdfFile := ipoPdf
    pdfPage := 10
    verbatim := "an accused shall be tried and prosecuted for an offence in the Tribunal and the case shall be heard from day to day and shall be disposed of within ninety days." }

def ipoS16TribunalQualTenureText : StatutoryText :=
  { act := "Intellectual Property Organization of Pakistan Act, 2012 (Act XXII of 2012)"
    citation := "Section 16(4), (6) and (10)"
    pdfFile := ipoPdf
    pdfPage := 11
    verbatim := "no person shall be appointed a Presiding Officer of a Tribunal unless he,- (a) has been a judge of High Court; or (b) is or has been a District and Sessions Judge; or (c) is an advocate qualified for an appointment as a Judge of the High Court. | (6) A Presiding Officer of a Tribunal, not being a District and Sessions Judge, shall be appointed for a term of three years from the date on which he enters upon his office. | (10) A Presiding Officer shall be eligible for re-appointment for a similar term and shall cease to hold office on attaining the age of sixty five years or the expiry of term, whichever is earlier." }

def ipoS19AppealAndS17TensionText : StatutoryText :=
  { act := "Intellectual Property Organization of Pakistan Act, 2012 (Act XXII of 2012)"
    citation := "Section 17(5)–(6) and Section 19"
    pdfFile := ipoPdf
    pdfPage := 12
    verbatim := "(5) Nothing in sub-section (4) shall be deemed to affect any proceedings pending before such Court immediately before the coming into force of this Act. (6) All suits and proceedings pending in any Court instituted under intellectual property laws shall stand transferred to, and be heard und disposed of by, the Tribunal having jurisdiction under this Act. | 19. Appeals from Court.-Any person aggrieved by the final judgment and order of the Tribunal under this Act may, within thirty days of the final judgment or order of the Tribunal, prefer an appeal to the High Court having territorial jurisdiction over the Tribunal." }

def ipoS30AnnualReportText : StatutoryText :=
  { act := "Intellectual Property Organization of Pakistan Act, 2012 (Act XXII of 2012)"
    citation := "Section 30(1)"
    pdfFile := ipoPdf
    pdfPage := 14
    verbatim := "(1) Within three months of the conclusion of each financial year, the Board shall submit an Annual Report together with a copy of statement of accounts of the Organization certified by the auditors and a copy of the auditors' report to the Federal Government" }

def ipoScheduleText : StatutoryText :=
  { act := "Intellectual Property Organization of Pakistan Act, 2012 (Act XXII of 2012)"
    citation := "The Schedule [see Section 2(h)]"
    pdfFile := ipoPdf
    pdfPage := 16
    verbatim := "(1) The Trade Marks Ordinance, 2001 (XIX of 2001). (2) The Copyright Ordinance, 1962 (XXXIV of 1962). (3) The Patents Ordinance, 2000 (LXI of 2000). (4) The Registered Designs Ordinance, 2000 (XLV of 2000). (5) The Registered Layout-Designs of Integrated Circuits Ordinance, 2000 (XLIX of 2000). (6) Sections 478, 479, 480, 481, 482, 483, 485, 486, 487, 488 and 489 of Pakistan Penal Code (Act XLV of 1860)." }

/-- s. 15: criminal trial disposal clock in IP Tribunal (`90 days`). -/
def ipoTribunalTrialDays : Nat := 90

/-- s. 16(4): eligibility paths for IP Tribunal Presiding Officer.
Note: s. 16(4)(b) covers anyone who *"is or has been"* a District and Sessions Judge, whereas
s. 16(6) excludes *"a District and Sessions Judge"* (distinguishing a serving D&SJ posted to
the Tribunal from fixed 3-year appointees such as a former D&SJ, former High Court Judge, or
qualified advocate). -/
inductive IpoPresidingOfficerQual where
  | formerHighCourtJudge
  | servingDistrictAndSessionsJudge
  | formerDistrictAndSessionsJudge
  | advocateQualifiedForHighCourt
  deriving DecidableEq, Repr

/-- s. 16(6) & (10): Presiding Officer term (`3 years`) for appointees subject to s. 16(6)
(i.e. not a serving District and Sessions Judge), re-appointment for a similar term, and
mandatory retirement age (`65 years`). -/
def ipoTribunalTermYears : Nat := 3
def ipoTribunalRetirementAge : Nat := 65

/-- Age at which a fixed-term Presiding Officer under s. 16(6) & (10) appointed at `startAge`
ceases to hold office for a single 3-year term: `min (startAge + 3) 65` (when `startAge ≤ 65`). -/
def ipoPresidingOfficerExitAge (startAge : Nat) : Nat :=
  min (startAge + ipoTribunalTermYears) ipoTribunalRetirementAge

/-- s. 19: nominal High Court appeal clock (`30 days` from final judgment or order of the
Tribunal; subject to general Limitation Act, 1908 computation rules such as s. 4 court-closed
extensions and s. 12(2) certified-copy exclusions where applicable under Limitation Act s. 29(2)). -/
def ipoTribunalAppealDays : Nat := 30

/-- s. 30(1): Annual Report submission clock (`3 months` from end of financial year). -/
def ipoAnnualReportMonths : Nat := 3

/-- The Schedule: 6 scheduled IP enactments/provisions (PPC item (6) skips s. 484). -/
def ipoScheduledLawsCount : Nat := 6
def ipoScheduledPpcSections : List Nat :=
  [478, 479, 480, 481, 482, 483, 485, 486, 487, 488, 489]

/-- **IP Tribunal age cap & clocks:** a Presiding Officer appointed at 63 serves at most 2 years
(ceasing at 65), whereas one appointed at 60 serves the full 3 years; exit age never exceeds 65. -/
theorem ipo_tribunal_tenure_clocks_and_schedule (startAge orderDay : Nat) :
    ipoPresidingOfficerExitAge startAge ≤ ipoTribunalRetirementAge ∧
    ipoPresidingOfficerExitAge 60 = 63 ∧
    ipoPresidingOfficerExitAge 63 = 65 ∧
    ipoTribunalTrialDays = 90 ∧
    withinDays ipoTribunalAppealDays orderDay (orderDay + 30) = true ∧
    withinDays ipoTribunalAppealDays orderDay (orderDay + 31) = false ∧
    ipoAnnualReportMonths = 3 ∧
    ipoScheduledLawsCount = 6 ∧
    ipoScheduledPpcSections.contains 484 = false :=
  ⟨z_min_le_right _ _, rfl, rfl, rfl,
   withinDays_last_day 30 orderDay, withinDays_day_after 30 orderDay,
   rfl, rfl, rfl⟩


/-! ## 4. Registered Designs Ordinance, 2000 (Ord. XLV of 2000) -/

def rdoS3NoveltyGraceText : StatutoryText :=
  { act := "Registered Designs Ordinance, 2000 (Ord. XLV of 2000)"
    citation := "Section 3(3)"
    pdfFile := designsPdf
    pdfPage := 6
    verbatim := "(3) For the purposes of novelty, any disclosure to the public of the industrial design shall not be taken into consideration if it occurred within twelve months preceding the filing date or, where applicable, the priority date, of the application and if it was by reason or in consequence of acts committed by the applicant or his predecessor in title or of an abuse committed by a third party with regard to the applicant or his predecessor in title." }

/-- s. 3(3): 12-month novelty grace period preceding filing or priority date. -/
def rdoNoveltyGraceMonths : Nat := 12

def rdoDisclosureExcused (disclosureMonth refMonth : Nat) (byApplicantOrAbuse : Bool) : Bool :=
  byApplicantOrAbuse && withinMonths rdoNoveltyGraceMonths disclosureMonth refMonth

theorem rdo_s3_novelty_grace (m : Nat) :
    rdoDisclosureExcused m (m + 12) true = true ∧
    rdoDisclosureExcused m (m + 13) true = false ∧
    rdoDisclosureExcused m (m + 1) false = false := by
  dsimp only [rdoDisclosureExcused, rdoNoveltyGraceMonths]
  have h12 : withinMonths 12 m (m + 12) = true := withinMonths_last_month 12 m
  have h13 : withinMonths 12 m (m + 13) = false := withinMonths_month_after 12 m
  exact ⟨by rw [h12]; rfl, by rw [h13]; rfl, rfl⟩

def rdoS5AndS6Text : StatutoryText :=
  { act := "Registered Designs Ordinance, 2000 (Ord. XLV of 2000)"
    citation := "Section 5(5) & proviso, Section 5(6), and Section 6(1) proviso"
    pdfFile := designsPdf
    pdfPage := 7
    verbatim := "(5) Except as otherwise expressly provided in this Ordinance, a design when registered shall be registered as of the date on which the application for registration was made, or such other, date, whether earlier or later than that date, as the Registrar may in any particular case direct: Provided that no proceedings shall be taken in respect of any infringement committed before the date on which the certificate of registration of the design under this Ordinance is issued. (6) An appeal shall lie to the High Court from any decision of the Registrar under sub-section (3). | Provided that the period of registration of a design registered by virtue of this section shall not extend beyond the expiration of the original and any extended period of registration in the original registered design." }

def rdoS7TermAndS9InnocentText : StatutoryText :=
  { act := "Registered Designs Ordinance, 2000 (Ord. XLV of 2000)"
    citation := "Section 7(1), (3) and Section 9"
    pdfFile := designsPdf
    pdfPage := 8
    verbatim := "(1) The registration of a design under this Ordinance shall give to the registered proprietor the registration in the registered design for a period of ten years from the date of registration. | (3) The Registrar shall extend the period of registration for a second period of ten years from the expiration of the original period and for a third period of ten years from the expiration of the second period if an application for extension of the period oi' registration for the second or third period is made in the prescribed form before the expiration of the original period or the second period, as the case may be, and if the prescribed fee is paid before the expiration of the relevant period or if such application is made and the said fee is paid within such further period, not exceeding six months, as may be, specified in a request made to the Registrar and accompanied by the prescribed additional fee. | a person shall not be deemed to have been aware or to have had reasonable grounds for supposing as aforesaid by, reason only of the marking of an article with word “registered” or any abbreviation thereof, or any word or words expressing or implying that the design applied to the article has been registered, unless the number of the design accompanied the word or words or the abbreviation in question: Provided that nothing in this section shall affect the power of the Court to grant an injunction" }

/-- s. 7(1) & (3): 10-year initial period + up to 2 ten-year extensions = 30 years maximum;
up to `6 months` maximum *requested* late-renewal period (accompanied by additional fee).
(Modeling note: month indices throughout this section approximate calendar months.) -/
def rdoPeriodYears : Nat := 10
def rdoMaxExtensions : Nat := 2
def rdoRenewalGraceMonths : Nat := 6

/-- Total design protection term in years for `extensions` granted (capped at `2`). -/
def rdoTotalTermYears (extensions : Nat) : Nat :=
  rdoPeriodYears * (min extensions rdoMaxExtensions + 1)

/-- End month of design registration from `regMonth` with `extensions` ten-year renewals. -/
def rdoProtectionEndMonth (regMonth extensions : Nat) : Nat :=
  regMonth + years (rdoTotalTermYears extensions)

/-- s. 7(3): late extension application + prescribed fee is valid ONLY within a requested further
period `requestedFurtherMonths ≤ 6` specified in a request to the Registrar accompanied by the
prescribed additional fee (`6 months` is an upper bound on the requested period, not an automatic
fee-free grace period). -/
def rdoLateRenewalTimely (expiryMonth paidMonth requestedFurtherMonths : Nat)
    (additionalFeePaid : Bool) : Bool :=
  additionalFeePaid &&
    decide (requestedFurtherMonths ≤ rdoRenewalGraceMonths) &&
    withinMonths requestedFurtherMonths expiryMonth paidMonth

/-- s. 6(1) proviso: a design registered for another article expires no later than the original
design's current expiry month. -/
def rdoAssociatedExpiryMonth (ownEnd origEnd : Nat) : Nat := min ownEnd origEnd

/-- **s. 7(1) & (3) exact term arithmetic:** 10 + 10 + 10 = 30 years (360 months) hard cap;
further extensions beyond the third period do not increase protection; and late renewal requires
both the prescribed additional fee and payment within the requested period (at most 6 months). -/
theorem rdo_s7_term_and_renewal_cap (regMonth ext : Nat) :
    rdoTotalTermYears 0 = 10 ∧
    rdoTotalTermYears 1 = 20 ∧
    rdoTotalTermYears 2 = 30 ∧
    rdoTotalTermYears ext ≤ 30 ∧
    rdoProtectionEndMonth regMonth 2 = regMonth + 360 ∧
    rdoLateRenewalTimely regMonth (regMonth + 6) 6 true = true ∧
    rdoLateRenewalTimely regMonth (regMonth + 6) 6 false = false ∧
    rdoLateRenewalTimely regMonth (regMonth + 4) 3 true = false ∧
    rdoLateRenewalTimely regMonth (regMonth + 7) 7 true = false ∧
    rdoAssociatedExpiryMonth (regMonth + 240) (regMonth + 120) ≤ regMonth + 120 := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, ?_, rfl, ?_, rfl, z_min_le_right _ _⟩
  · dsimp only [rdoTotalTermYears, rdoPeriodYears, rdoMaxExtensions]
    exact Nat.mul_le_mul_left 10 (Nat.add_le_add_right (z_min_le_right ext 2) 1)
  · dsimp only [rdoLateRenewalTimely, rdoRenewalGraceMonths]
    rw [withinMonths_last_month 6 regMonth]; rfl
  · dsimp only [rdoLateRenewalTimely, rdoRenewalGraceMonths]
    rw [withinMonths_month_after 3 regMonth]; rfl

/-- s. 9: **one-way** statutory non-deeming bar — marking an article `"registered"` without the
design number bars deeming awareness by reason of the marking alone. Accompanying `"registered"`
with the design number removes that statutory non-deeming bar; it does NOT conclusively establish
awareness (the defendant may still prove lack of awareness or reasonable ground, and injunctions
remain unaffected by s. 9's proviso). -/
def rdoMarkingClearsNonDeemingBar (markedRegistered hasDesignNumber : Bool) : Bool :=
  markedRegistered && hasDesignNumber

theorem rdo_s9_innocent_infringer :
    rdoMarkingClearsNonDeemingBar true false = false ∧
    rdoMarkingClearsNonDeemingBar true true = true := ⟨rfl, rfl⟩

def rdoS10CancellationAndS12PriorityText : StatutoryText :=
  { act := "Registered Designs Ordinance, 2000 (Ord. XLV of 2000)"
    citation := "Section 12(1)–(2)"
    pdfFile := designsPdf
    pdfPage := 9
    verbatim := "Provided that no application shall be made under this section after the expiration of six months from the date of the application for protection in a convention country or, where more than one such application for protection has been made, from the date of the first application. (2) A design registered on an application made under this section shall be registered as of the date of the application for protection in the convention country or, where more than one such application for protection has been made, the date of the first such application: Provided that no proceedings shall be taken in respect of any infringement committed before the date on which the certificate of registration of the design under this Ordinance is issued." }

def rdoS10CancellationOpeningText : StatutoryText :=
  { act := "Registered Designs Ordinance, 2000 (Ord. XLV of 2000)"
    citation := "Section 10(1)"
    pdfFile := designsPdf
    pdfPage := 8
    verbatim := "10. Cancellation of registration.___ (1) Any person interested may by a petition made at any time after the registration of a design to the High Court or within two years of the registration of a" }

/-- s. 10(1): cancellation forum clocks (`2 years` = `24 months` before Registrar; unbounded
after registration before High Court). Note: ss. 5(6), 10(2), and 16 print NO statutory appeal
or rectification time limits. -/
inductive RdoCancellationForum where
  | registrar
  | highCourt
  deriving DecidableEq, Repr

def rdoRegistrarCancelMonths : Nat := years 2

def rdoCancellationTimely (forum : RdoCancellationForum) (regMonth petitionMonth : Nat) : Bool :=
  match forum with
  | .registrar => withinMonths rdoRegistrarCancelMonths regMonth petitionMonth
  | .highCourt => decide (regMonth ≤ petitionMonth)

/-- s. 12(1) proviso: Paris/WTO convention priority clock (`6 months` from first application). -/
def rdoConventionPriorityMonths : Nat := 6

def rdoConventionPriorityTimely (firstAppMonth pkAppMonth : Nat) : Bool :=
  withinMonths rdoConventionPriorityMonths firstAppMonth pkAppMonth

/-- s. 5(5) proviso & s. 12(2) proviso (scoped to the temporal pre-certificate bar within an
active registration term): infringement proceedings are barred for any act committed before
`certIssueDay` (`certIssueDay ≤ infringeDay` required) and outside the active registration term
(`infringeDay ≤ termEndDay`), even though registration dates back to the application/priority
date — or, under s. 5(5), such earlier or later date as the Registrar directs.
(Substantive infringement elements under ss. 7(2) & 8(1), such as commercial purpose and design
validity, are separate prerequisites.) -/
def rdoClearsPreCertificateInfringementBar (certIssueDay termEndDay infringeDay : Nat) : Bool :=
  decide (certIssueDay ≤ infringeDay) && decide (infringeDay ≤ termEndDay)

/-- **Cancellation forums, convention priority & back-dated gap:**
1. Registrar cancellation closes after 24 months, while High Court cancellation stays open
   (month indices approximate calendar months).
2. Convention priority expires after 6 months from the *first* convention filing.
3. An act strictly before certificate issue date (`actDay < certDay`) is barred under the
   s. 5(5)/12(2) provisos, as is an act after `termEndDay`, while an act on `certDay` (within an
   active term `certDay ≤ termEndDay`) clears the pre-certificate bar. -/
theorem rdo_cancellation_priority_and_precertificate_gap (m certDay termEndDay actDay : Nat)
    (hgap : actDay < certDay) (hactive : certDay ≤ termEndDay) :
    rdoCancellationTimely .registrar m (m + 24) = true ∧
    rdoCancellationTimely .registrar m (m + 25) = false ∧
    rdoCancellationTimely .highCourt m (m + 25) = true ∧
    rdoConventionPriorityTimely m (m + 6) = true ∧
    rdoConventionPriorityTimely m (m + 7) = false ∧
    rdoClearsPreCertificateInfringementBar certDay termEndDay actDay = false ∧
    rdoClearsPreCertificateInfringementBar certDay termEndDay certDay = true ∧
    rdoClearsPreCertificateInfringementBar certDay termEndDay (termEndDay + 1) = false := by
  refine ⟨withinMonths_last_month 24 m,
          withinMonths_month_after 24 m,
          decide_eq_true (Nat.le_add_right m 25),
          withinMonths_last_month 6 m,
          withinMonths_month_after 6 m, ?_, ?_, ?_⟩
  · dsimp only [rdoClearsPreCertificateInfringementBar]
    rw [decide_eq_false (Nat.not_le_of_gt hgap)]; rfl
  · dsimp only [rdoClearsPreCertificateInfringementBar]
    rw [decide_eq_true (Nat.le_refl certDay), decide_eq_true hactive]; rfl
  · dsimp only [rdoClearsPreCertificateInfringementBar]
    rw [decide_eq_false (Nat.not_succ_le_self termEndDay)]
    exact Bool.and_false _

def rdoS27S28S29PenaltiesText : StatutoryText :=
  { act := "Registered Designs Ordinance, 2000 (Ord. XLV of 2000)"
    citation := "Sections 27, 28, 29(1) and 29(3)"
    pdfFile := designsPdf
    pdfPage := 14
    verbatim := "27. Offence and penalties.___ If any person fails to comply with any direction given under section 7 or makes or causes to be made an application for the registration of a design in contravention of that section,' he shall be punishable with imprisonment for a term which may extend to two years, or with fine which may extend to twenty thousand rupees, or with both. | 28. Falsification of register, etc.___ | punishable with imprisonment for a term which may extend to two years, or with fine which may extend to twenty thousand rupees, or with both. | 29. Falsely representing design as registered.___ (1) | punishable with fine which may extend to one thousand rupees. | (3) If any person, after the registration of a registered design has expired, marks any article to which the design has been applied with the word “registered”, or any word or words implying that there is a subsisting registration of the design, or causes any such article to be so marked, he shall be punishable with fine which may extend to two hundred rupees." }

/-- Offences under Chapter VIII of the Registered Designs Ordinance, 2000.
(Note: s. 27 contains a broken statutory cross-reference to `"any direction given under
section 7"` — s. 7 deals only with registration terms/extensions and contains no secrecy
direction power. Design infringement itself has no criminal penalty in this Ordinance.) -/
inductive RdoOffence where
  | s27Section7DirectionContravention
  | s28FalsificationOfRegister
  | s29FalseRepresentationOnSale
  | s29MarkingAfterExpiry
  deriving DecidableEq, Repr

def rdoPenalty : RdoOffence → Penalty
  | .s27Section7DirectionContravention =>
      { maxMonths := years 2, fineCap := some 20_000, mode := .orBoth }
  | .s28FalsificationOfRegister =>
      { maxMonths := years 2, fineCap := some 20_000, mode := .orBoth }
  | .s29FalseRepresentationOnSale =>
      { maxMonths := 0, imprisonmentKind := .none, fineCap := some 1_000, mode := .fineOnly }
  | .s29MarkingAfterExpiry =>
      { maxMonths := 0, imprisonmentKind := .none, fineCap := some 200, mode := .fineOnly }

theorem rdo_penalty_bands :
    (rdoPenalty .s27Section7DirectionContravention).maxMonths = 24 ∧
    (rdoPenalty .s28FalsificationOfRegister).fineCap = some 20_000 ∧
    (rdoPenalty .s29FalseRepresentationOnSale).hasImprisonment = false ∧
    (rdoPenalty .s29FalseRepresentationOnSale).fineCap = some 1_000 ∧
    (rdoPenalty .s29MarkingAfterExpiry).hasImprisonment = false ∧
    (rdoPenalty .s29MarkingAfterExpiry).fineCap = some 200 := by decide +kernel


/-! ## 5. Prevention of Smuggling Act, 1977 (Act XXII of 1977) -/

def posaS2ThresholdAndScopeText : StatutoryText :=
  { act := "Prevention of Smuggling Act, 1977 (Act XXII of 1977)"
    citation := "Section 2(1)(d) & Explanation, and Section 2(1)(f)"
    pdfFile := smugglingPdf
    pdfPage := 5
    verbatim := "“property acquired by smuggling” means property acquired, whether before or after the commencement of this Act, by any person the aggregate value of the property held by whom exceeds one lac rupees, either wholly or partly. Explanation.___In this clause, “value” means the market-value at the time the property in question was acquired; | “smuggling” has the same meaning as in clause (s) of section 2 of the Customs Act, 1969 (IV of 1969), but, in Chapter II, relates only to the taking of goods out of Pakistan;" }

/-- s. 2(1)(d) & Explanation: aggregate property threshold for Chapter IV forfeiture (`> Rs. 100,000`,
strictly greater than one lac rupees), where `"value"` is specifically the **market value at the
time the property in question was acquired** (contrast s. 34(1), which uses market value
prevalent at the time of forfeiture). -/
def posaForfeitureThresholdRs : Nat := 100_000

def posaMeetsPropertyThreshold (aggregateMarketValueAtAcquisitionRs : Nat) : Bool :=
  decide (posaForfeitureThresholdRs < aggregateMarketValueAtAcquisitionRs)

theorem posa_s2_property_threshold :
    posaMeetsPropertyThreshold 100_000 = false ∧
    posaMeetsPropertyThreshold 100_001 = true := ⟨rfl, rfl⟩

def posaS3GroundsText : StatutoryText :=
  { act := "Prevention of Smuggling Act, 1977 (Act XXII of 1977)"
    citation := "Section 3(6)"
    pdfFile := smugglingPdf
    pdfPage := 6
    verbatim := "(6) Where a detention order has been made under subsection (1) against any person, the Government making the order shall, as soon as may be, but not later than fifteen days from the date of detention, communicate to such person the grounds on which the order has been made and shall afford him the earliest opportunity of making a representation against the order:" }

def posaS4AbsconderAndS5BoardText : StatutoryText :=
  { act := "Prevention of Smuggling Act, 1977 (Act XXII of 1977)"
    citation := "Section 4(1)(b), Section 5(1)–(4), (6)–(7)"
    pdfFile := smugglingPdf
    pdfPage := 7
    verbatim := "be punishable with imprisonment for a term which may extend to two years, or with fine, or with both. | constitute one or more Review Boards, each consisting of a Chairman and two other persons, each of whom is or has been a Judge of the Supreme Court or a High Court to be appointed by the Chief Justice of Pakistan. (2) The opinion of the Review Board shall be expressed in terms of the views of the majority of its members, including the Chairman. (3) A person shall not be detained under an order made under section 3 for a period exceeding three months unless the Review Board, to which a reference shall be made by the Government making such order, has reported, before the expiration of the said period, that there is, in its opinion, sufficient cause for such detention, and, if the detention is continued after the said period of three months, unless the Review Board has again reviewed his case and reported, before the expiration of each period of three months, that there is, in its opinion, sufficient cause for such detention. (4) For the purpose of the proviso to clause (7) of Article 10 of the Constitution, smuggling shall be an anti-national activity. | (6) The Review Board shall, after affording the person detained an opportunity of being heard in person and considering the material placed before it, including the representation, if any, made by such person and, if necessary, calling for any further information from the Government, submit its report, before the expiration of the period of three months mentioned in sub-section (3), to the Government. (7) If, in any case, the Review Board reports that there is, in its opinion, no sufficient cause for further detention of the person whose case has been referred to it, the Government concerned shall" }

def posaS6SuccessiveAndS7DelegationText : StatutoryText :=
  { act := "Prevention of Smuggling Act, 1977 (Act XXII of 1977)"
    citation := "Section 5(7)–(8), Section 6(2) with proviso & Explanation, and Section 7"
    pdfFile := smugglingPdf
    pdfPage := 8
    verbatim := "revoke the detention order and direct that such person be released immediately or on the expiry of' the period of detention. (8) If the Board reports that there is, in its opinion, sufficient cause for the detention of such person, the Government concerned may, subject to the provisions of sub-section (3), continue to detain him for such period as it may deem fit. | (2) The revocation, otherwise than on the recommendation of the Review Board, of a detention order against any person, or the expiry of any such order, shall not bar the making, against the same person and on the same grounds, of a fresh detention order: Provided that a person shall not be detained under successive orders on the same grounds for a period-exceeding three months in the aggregate unless the Review Board has reported before the expiration of the said period that there is, in its opinion, sufficient cause for such detention. Explanation.___ In computing the aggregate period of three months, there shall be excluded any period for which the person concerned has been detained with the authority of the Review Board under section 5. | not below the rank of a Joint Secretary, in case the delegation is to be made by the Federal Government, and, not below the rank of a Secretary, if the delegation is to be made by a Provincial Government." }

/-- s. 3(6): preventive-detention grounds outer limit (`15 days`). -/
def posaGroundsMaxDays : Nat := 15

/-- s. 5(1)–(3): 3-judge Review Board, majority `2` (which MUST include the Chairman under
s. 5(2)), and repeated `3-month` review cycle. -/
def posaReviewBoardMembers : Nat := 1 + 2
def posaReviewBoardMajority : Nat := 2
def posaDetentionReviewMonths : Nat := 3

/-- s. 5(2): `"The opinion of the Review Board shall be expressed in terms of the views of the
majority of its members, including the Chairman."` Two non-Chairman members agreeing without the
Chairman (`false, true, true`) do NOT form a valid s. 5(2) Board majority. -/
def posaReviewBoardOpinionValid (chairmanConcurs member1Concurs member2Concurs : Bool) : Bool :=
  chairmanConcurs && (member1Concurs || member2Concurs)

/-- s. 5(3), (6)–(8) & s. 6(2) with proviso + Explanation: lawfulness of detention under
successive orders on the same grounds.
1. If a prior detention order was revoked on the recommendation of the Review Board, s. 6(2)
   bars making a fresh detention order on the same grounds (`!priorRevokedOnBoardRec`).
2. `boardAuthorizedMonths ≤ totalMonths`; any Board-authorized detention requires completed
   periodic 3-month favorable reviews before expiry under s. 5(3), (6)–(8)
   (`periodic3MonthReviewsCompleted`).
3. If the non-Board aggregate `totalMonths - boardAuthorizedMonths` exceeds 3 months, the
   Review Board must have reported sufficient cause *before* expiry of the 3-month period
   (`favorableBoardReportBeforeExpiry`) AND continued detention requires periodic 3-month
   favorable reviews (`periodic3MonthReviewsCompleted`). -/
def posaSuccessiveDetentionLawful (totalMonths boardAuthorizedMonths : Nat)
    (priorRevokedOnBoardRec favorableBoardReportBeforeExpiry periodic3MonthReviewsCompleted : Bool) : Bool :=
  !priorRevokedOnBoardRec &&
    decide (boardAuthorizedMonths ≤ totalMonths) &&
    (decide (totalMonths - boardAuthorizedMonths ≤ posaDetentionReviewMonths) ||
      (favorableBoardReportBeforeExpiry && periodic3MonthReviewsCompleted)) &&
    (decide (boardAuthorizedMonths = 0) || periodic3MonthReviewsCompleted)

theorem posa_preventive_detention_rules (detDay : Nat) :
    withinDays posaGroundsMaxDays detDay (detDay + 15) = true ∧
    withinDays posaGroundsMaxDays detDay (detDay + 16) = false ∧
    posaReviewBoardMembers = 3 ∧
    posaReviewBoardOpinionValid false true true = false ∧
    posaReviewBoardOpinionValid true false false = false ∧
    posaReviewBoardOpinionValid true true false = true ∧
    posaReviewBoardOpinionValid true true true = true ∧
    posaSuccessiveDetentionLawful 3 0 false false false = true ∧
    posaSuccessiveDetentionLawful 3 0 true true true = false ∧
    posaSuccessiveDetentionLawful 4 0 false false true = false ∧
    posaSuccessiveDetentionLawful 4 0 false true false = false ∧
    posaSuccessiveDetentionLawful 4 0 false true true = true ∧
    posaSuccessiveDetentionLawful 7 4 false false true = true ∧
    posaSuccessiveDetentionLawful 7 4 false false false = false :=
  ⟨withinDays_last_day 15 detDay, withinDays_day_after 15 detDay,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def posaS14S15SecurityClocksText : StatutoryText :=
  { act := "Prevention of Smuggling Act, 1977 (Act XXII of 1977)"
    citation := "Section 14(4) & proviso and Section 15(1)"
    pdfFile := smugglingPdf
    pdfPage := 10
    verbatim := "(4) Pending the completion of the inquiry under sub-section (1), the Special Judge may direct the person against whom the inquiry is pending to execute a bond, with or without sureties, undertaking therein to desist from indulging in smuggling until the conclusion of the inquiry and to appear before the Special Judge on every date of hearing, and may detain him in custody until such bond is executed or, in default of execution, until the inquiry is concluded: Provided that the Special Judge may, for reasons to be recorded, instead of taking a bond as aforesaid, of der the detention of such person in such prison as the Special Judge thinks suitable, but such detention shall not exceed three months. | execute a bond with sureties for a period not exceeding three years" }

def posaS17HabitualText : StatutoryText :=
  { act := "Prevention of Smuggling Act, 1977 (Act XXII of 1977)"
    citation := "Section 17(2)–(4)"
    pdfFile := smugglingPdf
    pdfPage := 11
    verbatim := "(2) No order made under sub-section (1) shall be operative for a period exceeding three years. (3) If a person against whom an order has been made under sub-section (1) fails, without reasonable, cause, to comply with such order, he shall be punished with imprisonment for a term which may extend to three years, or with fine, or with both. (4) An offence under sub-section (3) shall be cognizable and non-bailable." }

def posaS21SecurityDefaultText : StatutoryText :=
  { act := "Prevention of Smuggling Act, 1977 (Act XXII of 1977)"
    citation := "Section 21(1), proviso"
    pdfFile := smugglingPdf
    pdfPage := 12
    verbatim := "Provided that the period for which any person is imprisoned for failure to give security shall not exceed three years." }

def posaS25AndS29AppealText : StatutoryText :=
  { act := "Prevention of Smuggling Act, 1977 (Act XXII of 1977)"
    citation := "Section 25(4) and Section 29(1), (3)"
    pdfFile := smugglingPdf
    pdfPage := 14
    verbatim := "to imprisonment for a term which may extend to one year; and such imprisonment may either be simple or rigorous, as the judge may direct. | 29. Appeal.-(1) An appeal Against an order made by a Special Judge under sub-section (4) of section 14, section 15, section 17, sub-section (3) of section 20, section 21 or subsection (2) of section 25 shall lie to the Special Appellate Court, within thirty days from the date of the order. | (3) The provisions of the Limitation Act, 1908 (IX of 1908), shall apply to an appeal under sub-section (1)." }

/-- s. 14(4): distinguishes the two interim-custody tracks pending a Chapter III inquiry:
1. Main clause (`pendingBondOrInquiryConclusion`): detention in custody until the directed
   bond is executed or, in default of execution, until the inquiry concludes (no express
   3-month numerical cap printed in the main clause);
2. Proviso (`reasonedPrisonInsteadOfBond`): prison detention *instead of* taking a bond,
   requiring recorded reasons and expressly capped at `3 months`. -/
inductive PosaS14InterimMode where
  | pendingBondOrInquiryConclusion
  | reasonedPrisonInsteadOfBond
  deriving DecidableEq, Repr

/-- Chapter III Special Judge clocks & caps (in months/days).
Note: `posaCh3AppealDays` (`30 days`) is the **nominal** statutory period; s. 29(3) expressly
applies the Limitation Act, 1908 (including s. 4 court-closed extension and s. 12(2) certified-
copy exclusion). -/
def posaInterimDetentionMaxMonths : Nat := 3
def posaSecurityBondMaxMonths : Nat := years 3
def posaHabitualOrderMaxMonths : Nat := years 3
def posaDefaultSecurityPrisonMaxMonths : Nat := years 3
def posaForfeitedBondPrisonMaxMonths : Nat := years 1
def posaCh3AppealDays : Nat := 30

/-- Express numerical month ceiling printed in s. 14(4): `some 3` ONLY for reasoned prison
detention instead of taking a bond (proviso); `none` printed for main-clause custody pending
bond execution or inquiry conclusion. -/
def posaS14ExpressMaxMonths : PosaS14InterimMode → Option Nat
  | .pendingBondOrInquiryConclusion => none
  | .reasonedPrisonInsteadOfBond    => some posaInterimDetentionMaxMonths

/-- s. 14(4) proviso: prison detention instead of a bond is lawful iff reasons are recorded and
the duration does not exceed 3 months. -/
def posaS14ProvisoDetentionLawful (reasonsRecorded : Bool) (months : Nat) : Bool :=
  reasonsRecorded && decide (months ≤ posaInterimDetentionMaxMonths)

/-- s. 29(1): enumerated appealable Chapter III orders (notably listing s. 25(2) attachment/sale
but omitting s. 25(4) default imprisonment!). -/
inductive PosaCh3Order where
  | s14_4_interimDetentionOrBond
  | s15_securityBond
  | s17_habitualRestriction
  | s20_3_suretyRejection
  | s21_securityDefaultPrison
  | s25_2_bondAttachmentSale
  | s25_4_bondPenaltyDefaultPrison
  deriving DecidableEq, Repr

def posaCh3OrderAppealable : PosaCh3Order → Bool
  | .s25_4_bondPenaltyDefaultPrison => false
  | _ => true

theorem posa_chapter3_clocks_and_appeal_anomaly (d : Nat) :
    posaS14ExpressMaxMonths .pendingBondOrInquiryConclusion = none ∧
    posaS14ExpressMaxMonths .reasonedPrisonInsteadOfBond = some 3 ∧
    posaS14ProvisoDetentionLawful true 3 = true ∧
    posaS14ProvisoDetentionLawful false 3 = false ∧
    posaS14ProvisoDetentionLawful true 4 = false ∧
    posaSecurityBondMaxMonths = 36 ∧
    posaHabitualOrderMaxMonths = 36 ∧
    posaDefaultSecurityPrisonMaxMonths = 36 ∧
    posaForfeitedBondPrisonMaxMonths = 12 ∧
    withinDays posaCh3AppealDays d (d + 30) = true ∧
    withinDays posaCh3AppealDays d (d + 31) = false ∧
    posaCh3OrderAppealable .s25_2_bondAttachmentSale = true ∧
    posaCh3OrderAppealable .s25_4_bondPenaltyDefaultPrison = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   withinDays_last_day 30 d, withinDays_day_after 30 d, rfl, rfl⟩

def posaS31NoticeFloorText : StatutoryText :=
  { act := "Prevention of Smuggling Act, 1977 (Act XXII of 1977)"
    citation := "Section 31(1) and proviso"
    pdfFile := smugglingPdf
    pdfPage := 15
    verbatim := "calling upon him to show cause, within such time as may be specified in the notice, which shall not be less than thirty days, why the whole or any part of such property should not be declared to be property acquired by smuggling and to be forfeited to the Federal Government: Provided that no such notice shall be issued unless | the Special Judge has reason to believe (which reason he shall record in writing) that there is sufficient ground for proceeding against such person." }

def posaS34FineInLieuAndS35Text : StatutoryText :=
  { act := "Prevention of Smuggling Act, 1977 (Act XXII of 1977)"
    citation := "Section 34(1) and Section 35(2)"
    pdfFile := smugglingPdf
    pdfPage := 16
    verbatim := "only less than half of any property stands forfeited to the Federal Government and such property is indivisible or cannot be easily separated from the rest without substantially imparing the value of the property, the person holding it prior to such declaration shall be given by the Special Judge an option to pay in lieu of forfeiture of that part of the property a fine equal to the market value of the property prevalent at the time of its forfeiture. | (2) Any person who transfers any property, or creates a charge thereon, in contravention of sub-section (1) shall be punishable with imprisonment for a term which may extend to three years and shall also be liable to fine." }

def posaS39SurrenderClockText : StatutoryText :=
  { act := "Prevention of Smuggling Act, 1977 (Act XXII of 1977)"
    citation := "Section 39(1)"
    pdfFile := smugglingPdf
    pdfPage := 17
    verbatim := "direct such person or any other person who is in possession of such property to surrender or deliver possession thereof to any person authorised in this behalf by the Federal Government within thirty days of the service of such direction, or, where the property is held outside Pakistan, to repatriate the value of such property and the income derived there from within such time as may be specified by the Special Judge and surrender it to the Federal Government." }

def posaS39PenaltyAndS43AppealText : StatutoryText :=
  { act := "Prevention of Smuggling Act, 1977 (Act XXII of 1977)"
    citation := "Section 39(5), Section 43(1)–(2), and Section 44(1)–(2)"
    pdfFile := smugglingPdf
    pdfPage := 18
    verbatim := "(5) Whoever fails to comply with a direction issued under sub-section (1) shall be punishable with imprisonment for a term which may extend to three years and shall also be liable to fine. | 43. Appeal.-(1) Any person aggrieved by an order of the Special Judge passed under section 31, section 32 or section 34 may, within thirty days from the date of such order, prefer an appeal before the Special Appellate Court whose decision thereon shall be final. (2) The provisions of the Limitation Act, 1908 (IX of 1908), shall apply to an appeal field under sub-section (1). | 44. Appointment of Special Judges.___ (1) The Federal Government may, by notification in the official Gazette, appoint as many Special Judges as it considers necessary and, where it appoints more than one Special Judge, shall specify in the notification the headquarters of each Special Judge and the territorial limits within which he shall exercise jurisdiction under this Act. (2) No person shall be appointed to be a Special Judge unless he is or has been a Sessions Judge." }

def posaS45AndS47Text : StatutoryText :=
  { act := "Prevention of Smuggling Act, 1977 (Act XXII of 1977)"
    citation := "Section 45(1) and Section 47(1)"
    pdfFile := smugglingPdf
    pdfPage := 19
    verbatim := "direct the transfer, at any stage of the trial, of any case from the court of one Special Judge to the Court of another Special Judge for disposal | appoint persons who have been advocates of a High Court for a period of not less than five years to be Special Prosecutors" }

/-- s. 31(1): show-cause notice period is a MINIMUM duration floor (`≥ 30 days`).
Scope note: this predicate tests ONLY the statutory notice-duration floor; the s. 31(1) proviso
independently forbids issuing any notice unless the Special Judge has reason to believe (recorded
in writing) that there is sufficient ground to proceed. -/
def posaNoticeMinDays : Nat := 30
def posaShowCauseNoticeDurationValid (specifiedDays : Nat) : Bool :=
  decide (posaNoticeMinDays ≤ specifiedDays)

/-- s. 34(1): option to pay a fine equal to market value prevalent at forfeiture in lieu of
forfeiture applies ONLY when a positive part strictly less than half stands forfeited
(`0 < forfeitedVal ∧ 2 * forfeitedVal < totalVal`, since zero forfeited triggers no fine-in-lieu)
AND the property is either indivisible OR cannot be easily separated from the rest without
substantially impairing its value. -/
def posaFineInLieuAvailable (totalVal forfeitedVal : Nat)
    (indivisible separationSubstantiallyImpairsValue : Bool) : Bool :=
  (indivisible || separationSubstantiallyImpairsValue) &&
    decide (0 < forfeitedVal) &&
    decide (2 * forfeitedVal < totalVal)

/-- s. 39(1): domestic surrender clock (`30 days` from service of the Special Judge's direction);
where forfeited property is held outside Pakistan, repatriation uses the time specified by the
Special Judge. -/
def posaSurrenderDays : Nat := 30

inductive PosaForfeitedPropertyLocation where
  | domestic
  | outsidePakistan (judgeSpecifiedDays : Nat)
  deriving DecidableEq, Repr

def posaSurrenderDeadlineDays : PosaForfeitedPropertyLocation → Nat
  | .domestic => posaSurrenderDays
  | .outsidePakistan judgeDays => judgeDays

/-- s. 43(1)–(2): **nominal** 30-day Chapter IV appeal clock (subject to the Limitation Act,
1908 under s. 43(2), including s. 4 court-closed extension and s. 12(2) certified-copy exclusion). -/
def posaCh4AppealDays : Nat := 30

/-- s. 47(1): Special Prosecutor minimum High Court standing (`5 years`). -/
def posaSpecialProsecutorMinYears : Nat := 5

/-- **Chapter IV forfeiture arithmetic:**
1. A 29-day show-cause notice violates s. 31(1)'s duration floor; 30 days is the minimum floor
   (assuming the s. 31(1) proviso's recorded written reasons are satisfied).
2. Under s. 34(1), zero forfeited (`0`) and exactly half (`half` of `2 * half`) do NOT trigger
   the fine-in-lieu option, whereas any positive share `< 1/2` (e.g., `half - 1` of `2 * half`
   for `2 ≤ half`) DOES — both for indivisible property and for divisible property whose
   separation substantially impairs its value!
3. Under s. 39(1), domestic surrender runs 30 days from service, while overseas property
   repatriation uses the Special Judge's specified deadline. -/
theorem posa_chapter4_forfeiture_rules (half : Nat) (h2 : 2 ≤ half) (d judgeDays : Nat) :
    posaShowCauseNoticeDurationValid 29 = false ∧
    posaShowCauseNoticeDurationValid 30 = true ∧
    posaFineInLieuAvailable (2 * half) 0 true false = false ∧
    posaFineInLieuAvailable (2 * half) half true false = false ∧
    posaFineInLieuAvailable (2 * half) (half - 1) true false = true ∧
    posaFineInLieuAvailable (2 * half) (half - 1) false true = true ∧
    posaFineInLieuAvailable (2 * half) (half - 1) false false = false ∧
    withinDays (posaSurrenderDeadlineDays .domestic) d (d + 30) = true ∧
    posaSurrenderDeadlineDays (.outsidePakistan judgeDays) = judgeDays ∧
    withinDays posaCh4AppealDays d (d + 30) = true ∧
    posaSpecialProsecutorMinYears = 5 := by
  have hh : 0 < half := Nat.lt_of_lt_of_le (by decide +kernel) h2
  have hsubPos : 0 < half - 1 := by
    have h1 : 1 ≤ half - 1 := z_le_sub_of_add_le h2
    exact h1
  have hlt : 2 * (half - 1) < 2 * half :=
    z_mul_lt_mul_left (by decide +kernel) (Nat.sub_lt hh (by decide +kernel))
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, rfl, withinDays_last_day 30 d, rfl,
          withinDays_last_day 30 d, rfl⟩
  · dsimp only [posaFineInLieuAvailable]
    rw [decide_eq_true hh, decide_eq_false (Nat.lt_irrefl (2 * half))]
    rfl
  · dsimp only [posaFineInLieuAvailable]
    rw [decide_eq_true hsubPos, decide_eq_true hlt]
    rfl
  · dsimp only [posaFineInLieuAvailable]
    rw [decide_eq_true hsubPos, decide_eq_true hlt]
    rfl

/-- Penal offences under the Prevention of Smuggling Act, 1977 (all fines uncapped). -/
inductive PosaOffence where
  | s4_1b_absconderFailureToAppear
  | s17_3_habitualOrderBreach
  | s35_2_transferAfterForfeitureNotice
  | s39_5_failureToSurrenderProperty
  deriving DecidableEq, Repr

def posaPenalty : PosaOffence → Penalty
  | .s4_1b_absconderFailureToAppear =>
      { maxMonths := years 2, fineCap := none, mode := .orBoth }
  | .s17_3_habitualOrderBreach =>
      { maxMonths := years 3, fineCap := none, mode := .orBoth }
  | .s35_2_transferAfterForfeitureNotice =>
      { maxMonths := years 3, fineCap := none, mode := .alsoLiableToFine }
  | .s39_5_failureToSurrenderProperty =>
      { maxMonths := years 3, fineCap := none, mode := .alsoLiableToFine }

theorem posa_penalty_bands :
    (posaPenalty .s4_1b_absconderFailureToAppear).maxMonths = 24 ∧
    (posaPenalty .s4_1b_absconderFailureToAppear).fineAloneLawful = true ∧
    (posaPenalty .s17_3_habitualOrderBreach).maxMonths = 36 ∧
    (posaPenalty .s17_3_habitualOrderBreach).fineAloneLawful = true ∧
    (posaPenalty .s35_2_transferAfterForfeitureNotice).fineAloneLawful = false ∧
    (posaPenalty .s39_5_failureToSurrenderProperty).fineAloneLawful = false ∧
    (posaPenalty .s39_5_failureToSurrenderProperty).fineCap = none := by decide +kernel


/-! ## 6. West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960), with the Constitution Article 10 Overlay

**Provincial origin, territorial scope & constitutional overlay notes:**
- **Provincial ordinance by origin:** Promulgated by the Governor of West Pakistan (NOT a
  federal statute by origin), s. 1(2) of this official Pakistan Code PDF preserves the pre-1970
  text extending to `"the whole of the Province of West Pakistan, except Tribal Areas"`
  (continued in force in Islamabad Capital Territory and the Provinces subject to adaptation
  and separate provincial amendments; later provincial 30-day District Magistrate caps are NOT
  printed in this PDF).
- Because this PDF preserves the 1964-amended pre-1973 text, its preventive-detention rules
  diverge from **Article 10(4), (5), (7), and (9) of the Constitution of Pakistan, 1973** on
  four explicit quantitative points formalized below: (i) 2-member Judge+officer Board vs.
  3-Judge Review Board, (ii) 6-month extensions without repeated 3-month reviews vs. mandatory
  review before each 3 months, (iii) `"as soon as may be"` with no day cap vs. 15-day grounds
  clock, and (iv) no 24-month aggregate ceiling vs. 8 months within a 24-month period
  commencing on the day of first detention for non-excepted public-order detainees (excluding
  Art. 10(7) proviso categories and Art. 10(9) enemy aliens). -/

def mpoS1ScopeAndS3ExtensionText : StatutoryText :=
  { act := "West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960)"
    citation := "Section 1(2) and Section 3(1)"
    pdfFile := mpoPdf
    pdfPage := 3
    verbatim := "(2) It extends to the whole of the Province of West Pakistan, except * * * Tribal Areas. | extend from time to time the period of such detention for a period not exceeding six months at a time." }

def mpoS3Expl2Text : StatutoryText :=
  { act := "West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960)"
    citation := "Section 3, Explanation II"
    pdfFile := mpoPdf
    pdfPage := 4
    verbatim := "during the period of seven days immediately before it was so declared to be unlawful, or remains or becomes a member of such an association or is on the Executive Committee thereof after it has been so declared to be unlawful shall be deemed to be acting in a manner prejudicial to public safety and maintenance of public order for the purposes of this section." }

def mpoS3BoardReviewAndGroundsText : StatutoryText :=
  { act := "West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960)"
    citation := "Section 3(5), (5-a), (5-b), (5-c), (5-f), and (6)"
    pdfFile := mpoPdf
    pdfPage := 5
    verbatim := "(5) Government shall constitute a Board consisting of a Judge of the High Court of West Pakistan, who shall be nominated by the Chief Justice of that Court, and a senior officer in the Service of Pakistan, who shall be nominated by the Governor of the West Pakistan. (5-a) No person shall be detained for a period exceeding three months unless the Board has reported, before the expiration of the said period of three months, that there is, in its opinion, sufficient cause for such detention. (5-b) Where a person is to be detained for a period exceeding three months, Government shall, before the expiration of the said period of three months, refer his case to the Board. (5-c) A person whose case has been referred to the Board under the provisions of sub-section (5-b), shall not be entitled to appear by any legal practitioner in any matter connected with the case referred to the Board. | (5-f) If in any case the Board reports that there is, in its opinion, no sufficient cause for the detention of the person whose case has been referred to it, for a period exceeding three months, Government shall rescind the detention order and direct such person to be released on the expiry of the said period of three months. In case the Board reports that there is, in its opinion, sufficient cause for the detention of such person, Government may, subject to the provisions of sub-section (1), continue to detain him for such period as it may deem fit. (6) Where a detention order has been made under this section the authority making the order shall, as soon as may be, * * * * * * * communicate to such person the grounds on which the order has been made, inform him that he is at liberty to make a representation to Government against the order and afford him the earliest opportunity of doing so:" }

def constArt10ReviewAndGroundsText : StatutoryText :=
  { act := "Constitution of the Islamic Republic of Pakistan, 1973"
    citation := "Article 10(4), Explanation I, and Article 10(5)"
    pdfFile := constitutionPdf
    pdfPage := 31
    verbatim := "no such law shall authorize the detention of a person for a period exceeding three months unless the appropriate Review Board has, after affording him an opportunity of being heard in person, reviewed his case and reported, before the expiration of the said period, that there is, in its opinion, sufficient cause for such detention, and, if the detention is continued after the said period of three months, unless the appropriate Review Board has reviewed his case and reported, before the expiration of each period of three months, that there is, in its opinion, sufficient cause for such detention. | consisting of a Chairman and two other persons, each of whom is or has been a Judge of a High Court. | within fifteen days from such detention, communicate to such person the grounds on which the order has been made" }

def constArt10CapText : StatutoryText :=
  { act := "Constitution of the Islamic Republic of Pakistan, 1973"
    citation := "Article 10(7) and Article 10(9)"
    pdfFile := constitutionPdf
    pdfPage := 32
    verbatim := "(7) Within a period of twenty-four months commencing on the day of his first detention in pursuance of an order made under a law providing for preventive detention, no person shall be detained in pursuance of any such order for more than a total period of eight months in the case of a person detained for acting in a manner prejudicial to public order and twelve months in any other case : | (9) Nothing in this Article shall apply to any person who for the time being is an enemy alien." }

/-- Preventive-detention regime parameters, allowing exact formal comparison between the printed
text of MPO 1960 (this PDF) and Constitution Art. 10(4), (5), (7), (9). -/
structure DetentionGuardrails where
  boardTotalMembers       : Nat
  boardExecutiveMembers   : Nat
  initialMaxNoBoardMonths : Nat
  extensionCycleMonths    : Nat
  groundsMaxDays          : Option Nat
  publicOrderCapIn24Mo    : Option Nat
  deriving DecidableEq, Repr

/-- MPO 1960 s. 3 as literally printed in the official Pakistan Code PDF (1964 text). -/
def mpoPrintedGuardrails : DetentionGuardrails :=
  { boardTotalMembers := 2
    boardExecutiveMembers := 1
    initialMaxNoBoardMonths := 3
    extensionCycleMonths := 6
    groundsMaxDays := none
    publicOrderCapIn24Mo := none }

/-- Constitution of Pakistan, 1973, Article 10(4), (5), (7), (9) for public-order preventive
detention of a **non-excepted detainee** (i.e., outside the Art. 10(7) proviso exceptions for
enemy/integrity-security-defence/anti-national activity and outside the Art. 10(9) enemy-alien
exclusion). The 24-month period in Art. 10(7) commences on the **day of first detention**. -/
def constArt10PublicOrderGuardrails : DetentionGuardrails :=
  { boardTotalMembers := 3
    boardExecutiveMembers := 0
    initialMaxNoBoardMonths := 3
    extensionCycleMonths := 3
    groundsMaxDays := some 15
    publicOrderCapIn24Mo := some 8 }

/-- s. 3 Explanation II: 7-day look-back window prior to unlawful-association declaration. -/
def mpoUnlawfulAssocLookbackDays : Nat := 7

/-- Under Constitution Art. 10(7), within the 24-month period **commencing on the day of first
detention**, a non-excepted public-order detainee (outside the Art. 10(7) proviso exceptions
and Art. 10(9) enemy-alien exclusion) cannot be detained for more than 8 months in total. -/
def constPublicOrderDetentionWithinCap (monthsIn24FromFirstDetention : Nat) : Bool :=
  decide (monthsIn24FromFirstDetention ≤ 8)

/-- **MPO 1960 vs. Constitution Art. 10 four-point constitutional divergence:**
1. Printed MPO Board has 2 members including 1 executive officer; Art. 10 requires 3 Judges
   and 0 executive officers.
2. Printed MPO permits 6-month extensions after initial review; Art. 10 mandates fresh review
   every 3 months.
3. Printed MPO prints no day ceiling on grounds communication; Art. 10(5) imposes 15 days.
4. Printed MPO prints no 24-month aggregate ceiling; Art. 10(7) caps public-order detention at
   8 months in 24 months (a 9-month detention violates Art. 10(7) even if extended in 6-month
   increments under MPO s. 3(1)). -/
theorem mpo_vs_constitution_art10_overlay :
    mpoPrintedGuardrails.boardTotalMembers = 2 ∧
    constArt10PublicOrderGuardrails.boardTotalMembers = 3 ∧
    mpoPrintedGuardrails.boardExecutiveMembers = 1 ∧
    constArt10PublicOrderGuardrails.boardExecutiveMembers = 0 ∧
    mpoPrintedGuardrails.extensionCycleMonths = 6 ∧
    constArt10PublicOrderGuardrails.extensionCycleMonths = 3 ∧
    mpoPrintedGuardrails.groundsMaxDays = none ∧
    constArt10PublicOrderGuardrails.groundsMaxDays = some 15 ∧
    mpoPrintedGuardrails.publicOrderCapIn24Mo = none ∧
    constArt10PublicOrderGuardrails.publicOrderCapIn24Mo = some 8 ∧
    constPublicOrderDetentionWithinCap 8 = true ∧
    constPublicOrderDetentionWithinCap 9 = false ∧
    mpoUnlawfulAssocLookbackDays = 7 := by decide +kernel

def mpoS5DmAndResidenceText : StatutoryText :=
  { act := "West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960)"
    citation := "Section 5(4) & proviso, (5-b), and (6)"
    pdfFile := mpoPdf
    pdfPage := 8
    verbatim := "(4) An order under clause (a) of sub-section (1) made by Government may specify as the area to which the order relates, the whole Province or any part thereof, and an order made by the District Magistrate may specify as such area the whole district or any part thereof : Provided that no such order made by Government shall direct the exclusion or removal from the Province of any person ordinarily resident in the Province and no such order made by the District Magistrate shall direct the exclusion or removal from the district of any person ordinarily resident in that district. | (5-b) No order under clause (b) of sub-section (1) shall have effect for a period exceeding three months unless the Board constituted under sub-section (5) of section 3 has reported, before the expiration of the said period, that there is, in its opinion, sufficient cause for the making of such order; | (6) An order made under sub-section (1) shall remain inforce for such period not exceeding two years as may be specified in the order." }

def mpoS5Sub2Text : StatutoryText :=
  { act := "West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960)"
    citation := "Section 5(2)"
    pdfFile := mpoPdf
    pdfPage := 7
    verbatim := "(2) An order under sub-section (1) made by the District Magistrate shall not, unless Government by special order otherwise directs, remain in force for more than three months from the making thereof." }

def mpoS6PublicationClockText : StatutoryText :=
  { act := "West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960)"
    citation := "Section 6(1), proviso (i)"
    pdfFile := mpoPdf
    pdfPage := 9
    verbatim := "Provided that when an order is made under clause (a), (c) or (d)- (i) no such order shall remain in force for more than two months from the making thereof;" }

def mpoS7EntryClockText : StatutoryText :=
  { act := "West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960)"
    citation := "Section 7(1), first and second provisos"
    pdfFile := mpoPdf
    pdfPage := 10
    verbatim := "Provided that no such order shall remain in force for more than two months from the making thereof: Provided further that the person against whom an order has been made may within ten days of the passing of the order make a representation to Government or the authority aforesaid which may on consideration thereof modify, confirm or rescind the order." }

def mpoS20AReprText : StatutoryText :=
  { act := "West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960)"
    citation := "Section 20-A(1)–(2) (note cross-reference anomaly in sub-section (2))"
    pdfFile := mpoPdf
    pdfPage := 14
    verbatim := "20-A. Representation against certain orders. (1) Where a representation is received under sub-section (5) of section 5 against an order under clause (a), clause (c), clause (d) or clause (e) of subsection (1) of section 5, Government shall, if the order represented against is not rescinded or cancelled and the order is to have effect for a period exceeding three months, forward the case, including the representation, to the Board constituted under sub-section (5) of section 3. (2) Where a representation is made to Government under the provisions of sub-section (3) of section 6 or sub-section (2) of section 7, Government shall, be as soon as may be, forward the case, including the representation, to the Board constituted under sub-section (5) of section 3." }

/-- Non-detention control clocks under MPO 1960 ss. 5, 6, 7, 20-A. -/
def mpoS5DmMaxMonths : Nat := 3
def mpoS5ResidenceNoBoardMaxMonths : Nat := 3
def mpoS5OverallMaxMonths : Nat := years 2
def mpoS6PublicationBanMaxMonths : Nat := 2
def mpoS7EntryBanMaxMonths : Nat := 2
def mpoS7RepresentationDays : Nat := 10
def mpoS20ABoardThresholdMonths : Nat := 3

/-- s. 5(2) & s. 5(6): duration lawfulness of a District Magistrate's control order under s. 5(1)
— capped at 3 months *unless* Government directs otherwise by special order, and in all cases
capped at 2 years (`24 months`) under s. 5(6). -/
def mpoS5DmOrderDurationLawful (months : Nat) (govSpecialOrder : Bool) : Bool :=
  decide (months ≤ mpoS5OverallMaxMonths) &&
    (decide (months ≤ mpoS5DmMaxMonths) || govSpecialOrder)

/-- s. 5(4) & proviso: distinguishes expulsion from the **entire** Province/district vs. a
specified **part** thereof. Under the proviso, Government cannot exclude/remove an ordinary
Province resident from the entire Province, nor can a District Magistrate exclude/remove an
ordinary district resident from the entire district; exclusion from a specified *part* is not
barred by this proviso. -/
def mpoExclusionLawful (excludesEntireJurisdiction ordinarilyResidentInJurisdiction : Bool) : Bool :=
  !(excludesEntireJurisdiction && ordinarilyResidentInJurisdiction)

/-- s. 20-A(1): duration threshold for forwarding a represented-against s. 5(1)(a),(c),(d),(e)
order to the Review Board — mandatory when a representation is received, the order is NOT
rescinded or cancelled, and the order is to have effect for strictly more than 3 months
(`3 < durationMonths`). -/
def mpoS20AReferenceRequired (representationReceived orderStands : Bool)
    (durationMonths : Nat) : Bool :=
  representationReceived && orderStands && decide (mpoS20ABoardThresholdMonths < durationMonths)

theorem mpo_control_and_publication_clocks (orderDay : Nat) :
    mpoS5DmOrderDurationLawful 3 false = true ∧
    mpoS5DmOrderDurationLawful 4 false = false ∧
    mpoS5DmOrderDurationLawful 12 true = true ∧
    mpoS5DmOrderDurationLawful 25 true = false ∧
    mpoS5ResidenceNoBoardMaxMonths = 3 ∧
    mpoS5OverallMaxMonths = 24 ∧
    mpoS6PublicationBanMaxMonths = 2 ∧
    mpoS7EntryBanMaxMonths = 2 ∧
    withinDays mpoS7RepresentationDays orderDay (orderDay + 10) = true ∧
    withinDays mpoS7RepresentationDays orderDay (orderDay + 11) = false ∧
    mpoS20AReferenceRequired true true 3 = false ∧
    mpoS20AReferenceRequired true true 4 = true ∧
    mpoS20AReferenceRequired true false 6 = false ∧
    mpoExclusionLawful true true = false ∧
    mpoExclusionLawful false true = true ∧
    mpoExclusionLawful true false = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   withinDays_last_day 10 orderDay, withinDays_day_after 10 orderDay,
   rfl, rfl, rfl, rfl, rfl, rfl⟩

def mpoS3AbscondAndS4PhotoPenaltiesText : StatutoryText :=
  { act := "West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960)"
    citation := "Section 3(8)(b)"
    pdfFile := mpoPdf
    pdfPage := 6
    verbatim := "be punishable with imprisonment for a term which may extend to three years, or with fine, or with both." }

def mpoS4PhotoPenaltyText : StatutoryText :=
  { act := "West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960)"
    citation := "Section 4(2)"
    pdfFile := mpoPdf
    pdfPage := 7
    verbatim := "(2) If any person contravenes any order made under this section, he shall be punished with imprisonment for a term which may extend to six months or with fine or with both." }

def mpoS13S16PenaltiesText : StatutoryText :=
  { act := "West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960)"
    citation := "Sections 13 and 16"
    pdfFile := mpoPdf
    pdfPage := 12
    verbatim := "13. Penalty. Whoever contravenes any provision of this Ordinance or disobeys or neglects to comply with any order made or direction given in accordance with its provisions shall, where no express provision is made by this Ordinance for the punishment of such contravention, disobedience, or negligence, be punished with imprisonment which may extend to three years, or with fine, or with both. | Shall be punished with imprisonment which may extend to three years, or with fine, or with both" }

def mpoS17ToS20PenaltiesText : StatutoryText :=
  { act := "West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960)"
    citation := "Sections 17(1)–(2), 18, 19, and 20(4)"
    pdfFile := mpoPdf
    pdfPage := 13
    verbatim := "be punished with imprisonment which may extend to one year, or with fine, or with both. | shall be punished with imprisonment which may extend to one year, or with fine, or with both, and any such uniform, flag, banner or emblem wherever found shall be forfeited to Government. | 19. Tampering with public servants. Whoever induces or attempts to induce any public servant or any servant of local authority to disregard or fail in his duties as such servant shall be punished with imprisonment which may extend to one year, or with fine, or with both. | (4) If any person contravenes or attempts to contravene any of the provisions of this section, he shall be punished with imprisonment for a term which may extend to three years, or with fine, or with both." }

def mpoS22CognizableText : StatutoryText :=
  { act := "West Pakistan Maintenance of Public Order Ordinance, 1960 (W.P. Ord. XXXI of 1960)"
    citation := "Section 22"
    pdfFile := mpoPdf
    pdfPage := 14
    verbatim := "22. Offence under Ordinance to be cognizable and non-bailable. Notwithstanding anything contained in the Code every offence punishable under this Ordinance shall be cognizable and nonbailable." }

/-- Offences punishable under the West Pakistan MPO Ordinance, 1960 (all cognizable and
non-bailable under s. 22; all fines uncapped). -/
inductive MpoOffence where
  | s3_8b_absconding
  | s4_2_photographRefusal
  | s13_residualContravention
  | s16_rumoursOrSpeeches
  | s17_prohibitedDocuments
  | s18_prohibitedUniformsEmblems
  | s19_tamperingPublicServant
  | s20_sabotage
  deriving DecidableEq, Repr

def mpoPenalty : MpoOffence → Penalty
  | .s3_8b_absconding | .s13_residualContravention | .s16_rumoursOrSpeeches | .s20_sabotage =>
      { maxMonths := years 3, fineCap := none, mode := .orBoth }
  | .s17_prohibitedDocuments | .s19_tamperingPublicServant =>
      { maxMonths := years 1, fineCap := none, mode := .orBoth }
  | .s18_prohibitedUniformsEmblems =>
      { maxMonths := years 1, fineCap := none, mode := .orBoth, forfeiture := .mandatory }
  | .s4_2_photographRefusal =>
      { maxMonths := 6, fineCap := none, mode := .orBoth }

/-- s. 22: every offence punishable under the Ordinance is cognizable and non-bailable. -/
def mpoOffenceCognizableNonBailable (_ : MpoOffence) : Bool := true

/-- **MPO 1960 penalties (universally quantified over all 8 modelled MPO offences):**
every offence is cognizable and non-bailable (s. 22), every offence allows a fine alone with
no statutory fine cap, and s. 18 alone mandates forfeiture of uniforms/flags/banners/emblems. -/
theorem mpo_penalty_structure :
    (∀ o : MpoOffence, mpoOffenceCognizableNonBailable o = true) ∧
    (∀ o : MpoOffence, (mpoPenalty o).fineCap = none) ∧
    (∀ o : MpoOffence, (mpoPenalty o).fineAloneLawful = true) ∧
    (∀ o : MpoOffence, (mpoPenalty o).forfeiture = .mandatory ↔ o = .s18_prohibitedUniformsEmblems) ∧
    (mpoPenalty .s4_2_photographRefusal).maxMonths = 6 ∧
    (mpoPenalty .s17_prohibitedDocuments).maxMonths = 12 ∧
    (mpoPenalty .s18_prohibitedUniformsEmblems).maxMonths = 12 ∧
    (mpoPenalty .s19_tamperingPublicServant).maxMonths = 12 ∧
    (mpoPenalty .s3_8b_absconding).maxMonths = 36 ∧
    (mpoPenalty .s13_residualContravention).maxMonths = 36 ∧
    (mpoPenalty .s16_rumoursOrSpeeches).maxMonths = 36 ∧
    (mpoPenalty .s20_sabotage).maxMonths = 36 := by
  refine ⟨fun o => by cases o <;> rfl,
          fun o => by cases o <;> rfl,
          fun o => by cases o <;> rfl,
          fun o => ?_,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases o with
  | s18_prohibitedUniformsEmblems => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | s3_8b_absconding | s4_2_photographRefusal | s13_residualContravention
  | s16_rumoursOrSpeeches | s17_prohibitedDocuments | s19_tamperingPublicServant
  | s20_sabotage =>
      exact ⟨fun h => ForfeitureKind.noConfusion h, fun h => MpoOffence.noConfusion h⟩


/-! ## 7. Press, Newspapers, News Agencies and Books Registration Ordinance, 2002 (Ord. XCVIII of 2002) -/

def pressS4ClocksText : StatutoryText :=
  { act := "Press, Newspapers, News Agencies and Books Registration Ordinance, 2002 (Ord. XCVIII of 2002)"
    citation := "Section 4(3)(b), (5), and (6)"
    pdfFile := pressPdf
    pdfPage := 6
    verbatim := "(b) the printer was convicted of an offence involving moral turpitude within five years before the date of his making and subscribing the declaration. | (5) In case the District Co-ordination Officer fails to authenticate a declaration under subsection (2), or pass an order under sub-section (3), within a period of thirty days, the declaration made by the printer shall be deemed to have been authenticated on the expiry of the aforesaid period. (6) As often as the place where a printing press is kept is changed, the keeper of the press shall, within fourteen days of such change, inform the District Co-ordination Officer in writing of the change along with the new location;" }

def pressS7AgeText : StatutoryText :=
  { act := "Press, Newspapers, News Agencies and Books Registration Ordinance, 2002 (Ord. XCVIII of 2002)"
    citation := "Section 7"
    pdfFile := pressPdf
    pdfPage := 7
    verbatim := "7. No minor to be printer, publisher or editor.___ No person who has not attained the age of eighteen years shall be permitted to make a declaration under section 6, nor shall any such person edit a newspaper." }

def pressS9AbsenceAndS10DeemedText : StatutoryText :=
  { act := "Press, Newspapers, News Agencies and Books Registration Ordinance, 2002 (Ord. XCVIII of 2002)"
    citation := "Section 9(a) and Section 10(4)"
    pdfFile := pressPdf
    pdfPage := 8
    verbatim := "(a) the absence of the printer or the publisher from Pakistan be for a period not exceeding one year; and | (4) In case the District Co-ordination Officer fails to authenticate a declaration under subsection (1) or pass an order under sub-section (2), within a period of thirty days, the declaration made" }

/-- s. 4(3)(b), s. 4(5)–(6), s. 7, s. 9, s. 10(4): eligibility, deemed authentication, shift
notice, and foreign-absence survival rules. -/
def pressMoralTurpitudeLookbackYears : Nat := 5
def pressDeemedAuthDays : Nat := 30
def pressLocationChangeNoticeDays : Nat := 14
def pressMinAgeYears : Nat := 18
def pressForeignAbsenceMaxMonths : Nat := years 1

/-- s. 4(5) & s. 10(4): declaration is deemed authenticated if the DCO failed to authenticate
or refuse **within the 30-day period** (`!dcoActedWithin30Days`) and that period has expired.
Day-boundary convention: under whole-day indexing, day `filedDay + 30` is the last day within
the 30-day period (expiry occurs at end of day `filedDay + 30`), so deemed authentication has
taken effect on `checkDay` iff `filedDay + 30 < checkDay` (i.e., from `filedDay + 31` onward). -/
def pressDeemedAuthenticated (filedDay checkDay : Nat) (dcoActedWithin30Days : Bool) : Bool :=
  !dcoActedWithin30Days && decide (filedDay + pressDeemedAuthDays < checkDay)

/-- s. 9: declaration survives absence from Pakistan iff absence is `≤ 12 months` AND prior
written notice + substitute's written acceptance were given to the DCO. -/
def pressSurvivesAbsence (absenceMonths : Nat) (priorNoticeAndSubstitute : Bool) : Bool :=
  priorNoticeAndSubstitute && decide (absenceMonths ≤ pressForeignAbsenceMaxMonths)

theorem press_eligibility_deemed_auth_and_absence (d : Nat) :
    pressMoralTurpitudeLookbackYears = 5 ∧
    pressMinAgeYears = 18 ∧
    withinDays pressLocationChangeNoticeDays d (d + 14) = true ∧
    pressDeemedAuthenticated d (d + 30) false = false ∧
    pressDeemedAuthenticated d (d + 31) false = true ∧
    pressDeemedAuthenticated d (d + 31) true = false ∧
    pressSurvivesAbsence 12 true = true ∧
    pressSurvivesAbsence 13 true = false ∧
    pressSurvivesAbsence 6 false = false := by
  refine ⟨rfl, rfl, withinDays_last_day 14 d, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · dsimp only [pressDeemedAuthenticated, pressDeemedAuthDays]
    rw [decide_eq_false (Nat.lt_irrefl (d + 30))]; rfl
  · dsimp only [pressDeemedAuthenticated, pressDeemedAuthDays]
    rw [decide_eq_true (Nat.lt_succ_self (d + 30))]; rfl

def pressS11LapseClocksText : StatutoryText :=
  { act := "Press, Newspapers, News Agencies and Books Registration Ordinance, 2002 (Ord. XCVIII of 2002)"
    citation := "Section 11(1), (3), (4), and (5)"
    pdfFile := pressPdf
    pdfPage := 9
    verbatim := "is not published, at the frequency reflected therein, within three months of the date on which such declaration is authenticated under section 10, the declaration shall become void. | (3) Where a newspaper after publication is not published___ (a) in the case of a daily newspaper, for sixteen days in a calendar month; (b) in the case of a weekly newspaper, for eight weeks in a calendar year; (c) in the case of a fortnightly newspaper, for two months; (d) in the case of a monthly newspaper, for four months; (e) in the case of a quarterly newspaper, for six months; (f) in the case of a six-monthly newspaper, for one year; and (g) in case of a news agency for sixteen days in a calendar month; the declaration made in respect of newspaper or news agency shall become null and void | (4) Where a declaration becomes void under sub-section (1) or sub-section (3) and a fresh declaration, is made under section 6, the decision with regard to its authentication shall be made within a period of thirty days. (5) Nothing in sub-section (1) or sub-section (3) shall apply in the case of a printer, publisher or owner of a news agency who, within the period stated in those sub-sections and applicable to the particular case, show to the satisfaction of the District Co-ordination Officer that the newspaper has not been, or cannot be published or as the case may be, the news agency could not disseminate news for reasons which are beyond their control." }

/-- s. 11(1): initial non-publication lapse clock (`3 months` from authentication). -/
def pressInitialPublishMonths : Nat := 3

/-- s. 11(3): the seven enumerated periodical / news-agency classes. -/
inductive PressPeriodicity where
  | daily
  | weekly
  | fortnightly
  | monthly
  | quarterly
  | sixMonthly
  | newsAgency
  deriving DecidableEq, Repr

/-- Exact statutory unit of the s. 11(3) non-publication threshold for each periodicity. -/
inductive LapseUnit where
  | daysInCalendarMonth
  | weeksInCalendarYear
  | months
  deriving DecidableEq, Repr

/-- s. 11(3): exact non-publication lapse threshold `(count, unit)` for each class. -/
def pressLapseThreshold : PressPeriodicity → Nat × LapseUnit
  | .daily       => (16, .daysInCalendarMonth)
  | .weekly      => (8,  .weeksInCalendarYear)
  | .fortnightly => (2,  .months)
  | .monthly     => (4,  .months)
  | .quarterly   => (6,  .months)
  | .sixMonthly  => (12, .months)
  | .newsAgency  => (16, .daysInCalendarMonth)

/-- s. 11(3) + s. 11(5): declaration becomes null and void if non-publication reaches or exceeds
the statutory threshold AND the owner/printer/publisher has not timely shown beyond-control
cause to the DCO. -/
def pressDeclarationLapses (p : PressPeriodicity) (missedUnits : Nat)
    (shownBeyondControl : Bool) : Bool :=
  !shownBeyondControl && decide ((pressLapseThreshold p).1 ≤ missedUnits)

/-- s. 11(4): decision clock on a fresh declaration after lapse (`30 days`; unlike s. 4(5) and
s. 10(4), s. 11(4) prints NO deemed-authentication clause). -/
def pressFreshDeclarationDecisionDays : Nat := 30

theorem press_s11_lapse_clocks :
    pressInitialPublishMonths = 3 ∧
    pressDeclarationLapses .daily 15 false = false ∧
    pressDeclarationLapses .daily 16 false = true ∧
    pressDeclarationLapses .daily 16 true = false ∧
    pressDeclarationLapses .newsAgency 16 false = true ∧
    pressDeclarationLapses .weekly 8 false = true ∧
    pressDeclarationLapses .fortnightly 2 false = true ∧
    pressDeclarationLapses .monthly 4 false = true ∧
    pressDeclarationLapses .quarterly 6 false = true ∧
    pressDeclarationLapses .sixMonthly 12 false = true ∧
    pressFreshDeclarationDecisionDays = 30 := by decide +kernel

def pressS12OpeningText : StatutoryText :=
  { act := "Press, Newspapers, News Agencies and Books Registration Ordinance, 2002 (Ord. XCVIII of 2002)"
    citation := "Section 12 (opening)"
    pdfFile := pressPdf
    pdfPage := 9
    verbatim := "12. Restrictions on foreign ownership of newspapers.___ No person who is not citizen of Pakistan shall own or hold any interest in any newspaper printed or published in a Province except with the previous approval of the Government, and no such person shall in any case own or hold more" }

def pressS12ForeignAndS14FeesAndS18EditorText : StatutoryText :=
  { act := "Press, Newspapers, News Agencies and Books Registration Ordinance, 2002 (Ord. XCVIII of 2002)"
    citation := "Sections 12 (continuation), 14(1), and 18(1)"
    pdfFile := pressPdf
    pdfPage := 10
    verbatim := "than twenty-five per cent of the entire proprietary interest of any such newspaper, whether in the form of shares or by way of sole ownership, partnership or otherwise. | inspect that original on payment of a fee of one hundred rupees and shall give to any person applying, a copy of the said declaration attested by the seal of the officer which has the custody of the original, on payment of a fee of one hundred and fifty rupees. | within two weeks of his becoming aware that his name has been so published, appear before a District Co-ordination Officer and make a declaration" }

def pressS18CertS19CoolingS20AppealText : StatutoryText :=
  { act := "Press, Newspapers, News Agencies and Books Registration Ordinance, 2002 (Ord. XCVIII of 2002)"
    citation := "Sections 18(1)–(2), 19(2), and 20(1)–(2)"
    pdfFile := pressPdf
    pdfPage := 11
    verbatim := "he shall certify accordingly within three days | (2) The District Co-ordination Officer may extend the period allowed by this section in any case where he is satisfied that such person was prevented by sufficient cause from appearing and making the declaration within that period. | (2) During the period of sixty days of the cancellation order no person shall be issued a declaration in the name of the same title to any other person. 20. Appeals.___ (1) Any person who has been refused authentication of a declaration under this Ordinance or whose declaration has been cancelled may, within thirty days from the date of such order prefer an appeal to the High Court within whose jurisdiction such order has been passed. (2) The High Court shall, after giving notice to the appellant and the Government, hear and dispose of the appeal within sixty days of its institution" }

def pressS21BooksS24NewspapersText : StatutoryText :=
  { act := "Press, Newspapers, News Agencies and Books Registration Ordinance, 2002 (Ord. XCVIII of 2002)"
    citation := "Sections 21(1)(a)–(b) and 24 (note s. 21(1)(b) 4-copy vs. 1–2-copy drafting anomaly)"
    pdfFile := pressPdf
    pdfPage := 12
    verbatim := "(a) in any case within one calendar month after the date of publication of such book shall first be delivered out of the press, one such copy; and (b) if within one calendar month from such day, the Government shall require the printer to deliver other such copies not exceeding four in number, then within one calendar month after the day on which any such requisition shall be made by the Government on the printer, another such copy or two other such copies as the Government may direct. | free of cost two copies of each issue of such newspaper as soon as it is published" }

def pressS39RegistrarAndS41CertText : StatutoryText :=
  { act := "Press, Newspapers, News Agencies and Books Registration Ordinance, 2002 (Ord. XCVIII of 2002)"
    citation := "Sections 39 and 41"
    pdfFile := pressPdf
    pdfPage := 15
    verbatim := "The Federal Government shall appoint a civil servant of Basic Scale 20 as Press Registrar of newspapers for Pakistan | 41. Certificates of Registration.___ On receiving a copy of declaration from the District Coordination Officer, the Press Registrar shall within seven days, issue a certificate of registration of the newspaper to its publisher." }

/-- s. 12: foreign ownership rule for an individual non-citizen (`"no such person"`).
- `nonCitizenInterest = 0` (with `0 < totalInterest`) PASSES without Government approval
  (a wholly Pakistani-owned newspaper needs no foreign-ownership approval).
- Any positive interest (`0 < nonCitizenInterest`) held by a non-citizen requires previous
  Government approval AND must not exceed 25% of the entire proprietary interest
  (`4 * nonCitizenInterest ≤ totalInterest`).
(Textual note: `"no such person"` states a **per-noncitizen** 25% cap rather than expressly
combining holdings across multiple separately approved non-citizens.) -/
def pressForeignOwnershipLawful (totalInterest nonCitizenInterest : Nat)
    (priorGovApproval : Bool) : Bool :=
  decide (0 < totalInterest) &&
    (decide (nonCitizenInterest = 0) ||
      (priorGovApproval && decide (4 * nonCitizenInterest ≤ totalInterest)))

/-- Fees and operational clocks under ss. 14, 18, 19, 20, 24, 39, 41. -/
def pressInspectionFeeRs : Nat := 100
def pressAttestedCopyFeeRs : Nat := 150
def pressEditorDisclaimerDays : Nat := 14
def pressEditorCertDays : Nat := 3
def pressCancellationCoolingDays : Nat := 60
def pressAppealFileDays : Nat := 30
def pressAppealDisposalDays : Nat := 60
def pressGratisNewspaperCopies : Nat := 2
def pressRegistrarBps : Nat := 20
def pressRegistrationCertDays : Nat := 7

/-- s. 18(1)–(2): editor disclaimer is timely within 14 days of becoming aware, OR on/before a
DCO-extended deadline where the DCO is satisfied the person was prevented by sufficient cause
from appearing within 14 days. -/
def pressEditorDisclaimerTimely (awareDay appearedDay : Nat)
    (sufficientCause : Bool) (extendedDeadlineDay : Option Nat) : Bool :=
  withinDays pressEditorDisclaimerDays awareDay appearedDay ||
    match extendedDeadlineDay with
    | none => false
    | some extDay =>
        sufficientCause && decide (awareDay ≤ appearedDay) && decide (appearedDay ≤ extDay)

theorem press_ownership_clocks_and_registrar (d : Nat) :
    pressForeignOwnershipLawful 100 0 false = true ∧
    pressForeignOwnershipLawful 100 25 true = true ∧
    pressForeignOwnershipLawful 100 26 true = false ∧
    pressForeignOwnershipLawful 100 25 false = false ∧
    pressForeignOwnershipLawful 0 0 true = false ∧
    pressInspectionFeeRs = 100 ∧
    pressAttestedCopyFeeRs = 150 ∧
    pressEditorDisclaimerTimely d (d + 14) false none = true ∧
    pressEditorDisclaimerTimely d (d + 15) false none = false ∧
    pressEditorDisclaimerTimely d (d + 20) true (some (d + 20)) = true ∧
    pressEditorCertDays = 3 ∧
    pressCancellationCoolingDays = 60 ∧
    withinDays pressAppealFileDays d (d + 30) = true ∧
    withinDays pressAppealDisposalDays d (d + 60) = true ∧
    pressGratisNewspaperCopies = 2 ∧
    pressRegistrarBps = 20 ∧
    withinDays pressRegistrationCertDays d (d + 7) = true := by
  have h14 : withinDays 14 d (d + 14) = true := withinDays_last_day 14 d
  have h15 : withinDays 14 d (d + 15) = false := withinDays_day_after 14 d
  have h20 : withinDays 14 d (d + 20) = false := by
    dsimp only [withinDays]
    have hlt : d + 14 < d + 20 := Nat.add_lt_add_left (by decide +kernel) d
    rw [decide_eq_false (Nat.not_le_of_gt hlt)]
    exact Bool.and_false _
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl,
          withinDays_last_day 30 d, withinDays_last_day 60 d,
          rfl, rfl, withinDays_last_day 7 d⟩
  · dsimp only [pressEditorDisclaimerTimely, pressEditorDisclaimerDays]; rw [h14]; rfl
  · dsimp only [pressEditorDisclaimerTimely, pressEditorDisclaimerDays]; rw [h15]; rfl
  · dsimp only [pressEditorDisclaimerTimely, pressEditorDisclaimerDays]
    rw [h20, decide_eq_true (Nat.le_add_right d 20), decide_eq_true (Nat.le_refl (d + 20))]; rfl

def pressS25S26PenaltiesText : StatutoryText :=
  { act := "Press, Newspapers, News Agencies and Books Registration Ordinance, 2002 (Ord. XCVIII of 2002)"
    citation := "Sections 25 and 26"
    pdfFile := pressPdf
    pdfPage := 12
    verbatim := "punishable with fine not exceeding twenty thousand rupees or with simple imprisonment for a term not exceeding six months or with both. | punishable with fine not exceeding twenty thousand rupees or with imprisonment for a term not exceeding six months or with both." }

def pressS27ToS32PenaltiesText : StatutoryText :=
  { act := "Press, Newspapers, News Agencies and Books Registration Ordinance, 2002 (Ord. XCVIII of 2002)"
    citation := "Sections 27, 28, 29, 30, 31, and 32"
    pdfFile := pressPdf
    pdfPage := 13
    verbatim := "shall be punishable with fine not exceeding twenty thousand rupees and with imprisonment for a term not exceeding six months. | shall be punishable with fine not exceeding twenty thousand rupees or with imprisonment for a term not exceeding six months or with both. | he shall be punishable with fine not exceeding twenty thousand rupees. | shall be punishable with imprisonment for a term not exceeding six months, or with fine, or with both. | be punishable with fine which may extend to one thousand rupees for each such default, and, in addition to such fine, shall pay to the Government such further sum as the Court may determine to be the value of the copies which the printer ought to have delivered. | be punishable with fine which may extend to one hundred rupees for each such default." }

def pressS36CognizanceText : StatutoryText :=
  { act := "Press, Newspapers, News Agencies and Books Registration Ordinance, 2002 (Ord. XCVIII of 2002)"
    citation := "Section 36"
    pdfFile := pressPdf
    pdfPage := 14
    verbatim := "36. Cognisance of offence.___ No Court inferior to that of a Magistrate of the First Class shall take cognisance of, or try, an offence punishable under this Ordinance nor shall any Court take cognisance or try any such offence except on a complaint made in writing by the Government or by an officer authorized in this behalf by the Government." }

/-- Offences under Part IV (ss. 25–32) of the Press Registration Ordinance, 2002.
Note: `s31_bookNonDelivery` and `s32_newspaperNonDelivery` record **per-default** fine caps
(Rs. 1,000 and Rs. 100 for *each* default); s. 31 additionally requires paying the Government
the court-determined value of the undelivered book copies (see `pressS31MaxTotalPayable`). -/
inductive PressOffence where
  | s25_missingParticulars
  | s26_undeclaredPress
  | s27_falseStatement
  | s28_newspaperContravention
  | s29_cessationNonDeclaration
  | s30_unauthorisedPublication
  | s31_bookNonDelivery
  | s32_newspaperNonDelivery
  deriving DecidableEq, Repr

def pressPenalty : PressOffence → Penalty
  | .s25_missingParticulars =>
      { maxMonths := 6, imprisonmentKind := .simple, fineCap := some 20_000, mode := .orBoth }
  | .s26_undeclaredPress | .s28_newspaperContravention =>
      { maxMonths := 6, fineCap := some 20_000, mode := .orBoth }
  | .s27_falseStatement =>
      { maxMonths := 6, fineCap := some 20_000, mode := .andFine }
  | .s29_cessationNonDeclaration =>
      { maxMonths := 0, imprisonmentKind := .none, fineCap := some 20_000, mode := .fineOnly }
  | .s30_unauthorisedPublication =>
      { maxMonths := 6, fineCap := none, mode := .orBoth }
  | .s31_bookNonDelivery =>
      { maxMonths := 0, imprisonmentKind := .none, fineCap := some 1_000, mode := .fineOnly }
  | .s32_newspaperNonDelivery =>
      { maxMonths := 0, imprisonmentKind := .none, fineCap := some 100, mode := .fineOnly }

/-- s. 31: maximum total sum payable for `defaults` book-delivery defaults — up to
`Rs. 1,000 * defaults` in per-default fines PLUS the court-determined `missingCopiesValueRs`. -/
def pressS31MaxTotalPayable (defaults missingCopiesValueRs : Nat) : Nat :=
  1_000 * defaults + missingCopiesValueRs

/-- s. 32: maximum total per-default fine for `defaults` newspaper-delivery defaults
(`Rs. 100 * defaults`). -/
def pressS32MaxFine (defaults : Nat) : Nat := 100 * defaults

/-- **Press Ordinance penalty contrasts:**
- s. 27 (false statement) is uniquely conjunctive (`fine AND imprisonment`), forbidding a fine alone;
- s. 30 (unauthorised news-sheet/newspaper/news agency) is the sole offence with an UNCAPPED fine;
- ss. 29, 31, and 32 carry no imprisonment (Rs. 20,000; Rs. 1,000/default + court-determined
  value of missing copies under s. 31; Rs. 100/default under s. 32). -/
theorem press_penalty_bands :
    (pressPenalty .s25_missingParticulars).imprisonmentKind = .simple ∧
    (pressPenalty .s27_falseStatement).fineAloneLawful = false ∧
    (pressPenalty .s30_unauthorisedPublication).fineCap = none ∧
    (pressPenalty .s29_cessationNonDeclaration).hasImprisonment = false ∧
    (pressPenalty .s31_bookNonDelivery).fineCap = some 1_000 ∧
    (pressPenalty .s32_newspaperNonDelivery).fineCap = some 100 ∧
    pressS31MaxTotalPayable 3 2_500 = 5_500 ∧
    pressS32MaxFine 5 = 500 := by decide +kernel


/-! ## 8. Federal Employees Benevolent Fund and Group Insurance Act, 1969 (Act II of 1969) -/

def febfS2AgesText : StatutoryText :=
  { act := "Federal Employees Benevolent Fund and Group Insurance Act, 1969 (Act II of 1969)"
    citation := "Section 2(4)(e), Section 2(4) exclusions (a)–(c), and Section 2(5)(b)"
    pdfFile := febfPdf
    pdfPage := 4
    verbatim := "(e) any officer or servant of such body corporate, institution, organization or autonomous body, as the Federal Government may, by notification in the official Gazette, specify; | but does not include any person who:__ (a) is an employee of the Railways; or (b) has attained the age of sixty years; or (c) is an officer or servant of a Provincial Government on deputation to the Federal Government; | (b) the natural sons upto the age of twenty-one years, provided they are not handicapped or mentally retarded;" }

/-- s. 2(4): employee eligibility requires BOTH membership in a covered statutory class under
s. 2(4)(a)–(e) (`inCoveredEmployeeClass`, e.g. federal civil service, Parliament/Supreme Court/
ECP staff, contract/ad-hoc/contingent staff, or a Gazette-notified autonomous body — private
workers of unnotified companies are excluded!) AND none of the three exclusions (Railways
staff, Provincial deputationist, or attained age 60).
(Anomaly: s. 2(4) contains two distinct clauses labelled `(d)` following Act IV of 2005.) -/
def febfEmployeeUpperAge : Nat := 60

def febfEmployeeEligible (inCoveredEmployeeClass : Bool) (age : Nat)
    (isRailways isProvincialDeputation : Bool) : Bool :=
  inCoveredEmployeeClass && !isRailways && !isProvincialDeputation &&
    decide (age < febfEmployeeUpperAge)

/-- s. 2(5)(b): natural son age cap (`21`). -/
def febfSonMaxAge : Nat := 21

/-- **s. 2(5)(b) literal PDF wording:** the official Pakistan Code PDF literally prints
`"the natural sons upto the age of twenty-one years, provided they are not handicapped or
mentally retarded"`. Read strictly as a proviso to inclusion, a natural son satisfies the
printed wording iff `age ≤ 21` AND `¬ handicappedOrMentallyRetarded` (which literally excludes
handicapped or mentally retarded sons — an evident drafting ambiguity where `"provided they
are not..."` was likely intended to qualify only the `"upto the age of twenty-one years"` cap,
formalized separately in `febfNaturalSonInFamilyProtectiveReading`). -/
def febfNaturalSonInFamilyLiteral (age : Nat) (handicappedOrMentallyRetarded : Bool) : Bool :=
  decide (age ≤ febfSonMaxAge) && !handicappedOrMentallyRetarded

/-- **s. 2(5)(b) protective/purposive reading:** reading `"provided they are not handicapped or
mentally retarded"` as qualifying only the age-21 cutoff rather than family status itself, so a
handicapped or mentally retarded natural son qualifies as `"family"` at any age. -/
def febfNaturalSonInFamilyProtectiveReading (age : Nat)
    (handicappedOrMentallyRetarded : Bool) : Bool :=
  handicappedOrMentallyRetarded || decide (age ≤ febfSonMaxAge)

theorem febf_s2_age_thresholds :
    febfEmployeeEligible false 35 false false = false ∧
    febfEmployeeEligible true 59 false false = true ∧
    febfEmployeeEligible true 60 false false = false ∧
    febfEmployeeEligible true 40 true false = false ∧
    febfEmployeeEligible true 40 false true = false ∧
    febfNaturalSonInFamilyLiteral 21 false = true ∧
    febfNaturalSonInFamilyLiteral 22 false = false ∧
    febfNaturalSonInFamilyLiteral 15 true = false ∧
    febfNaturalSonInFamilyLiteral 35 true = false ∧
    febfNaturalSonInFamilyProtectiveReading 21 false = true ∧
    febfNaturalSonInFamilyProtectiveReading 22 false = false ∧
    febfNaturalSonInFamilyProtectiveReading 15 true = true ∧
    febfNaturalSonInFamilyProtectiveReading 35 true = true := by decide +kernel

def febfS4BoardText : StatutoryText :=
  { act := "Federal Employees Benevolent Fund and Group Insurance Act, 1969 (Act II of 1969)"
    citation := "Section 4(1)–(2)"
    pdfFile := febfPdf
    pdfPage := 5
    verbatim := "4. Board of Trustees.__ (1)There shall be set up a board to be known as the Board of Trustees of the Federal Employees Benevolent and Insurance Funds which shall consist of the following, namely:__ (a) Secretary to the Federal Government in the Establishment Division, who shall be the Chairman of the Board; (b) an officer not below the rank of Joint Secretary concerned with the welfare of the employees of the Federal Government appointed by the Federal Government by notification in the official Gazette, to be a member of the Board; (c) five persons from amongst the employees whom the Federal Government may, by notification in the official Gazette, appoint to be the members of the Board: Provided that at least one such member shall be from amongst the officers of the Ministry of Finance and one from amongst the officers of the Overseas Pakistanis and Human Resource Development Division | (d) The Managing Director of the Board, who shall be the ex-officio member of the Board. (2) The members appointed by the Federal Government shall hold office during its pleasure." }

def febfS8QuorumText : StatutoryText :=
  { act := "Federal Employees Benevolent Fund and Group Insurance Act, 1969 (Act II of 1969)"
    citation := "Section 8(2)–(3)"
    pdfFile := febfPdf
    pdfPage := 6
    verbatim := "(2) To constitute a quorum at a meeting of the Board, the number of members present shall be three. (3) Each member of the Board shall have one vote and in the event of equality of votes the Chairman shall have a second and casting vote." }

/-- s. 4(1): Board of Trustees total composition = 1 Chairman + 1 welfare officer (≥ Joint Sec)
+ 5 employee members (≥ 1 Finance, ≥ 1 OP&HRD) + 1 Managing Director = 8 members.
s. 4(2): appointed members hold office at Federal Government pleasure (NO fixed year term). -/
def febfBoardTotalMembers : Nat := 1 + 1 + 5 + 1
def febfBoardEmployeeSeats : Nat := 5
def febfBoardQuorum : Nat := 3

def febfQuorumMet (present : Nat) : Bool :=
  decide (febfBoardQuorum ≤ present) && decide (present ≤ febfBoardTotalMembers)

/-- **s. 4 + s. 8:** 8-member Board with a sub-majority quorum of 3 (`2 * 3 = 6 < 8`). -/
theorem febf_board_composition_and_quorum :
    febfBoardTotalMembers = 8 ∧
    febfBoardQuorum = 3 ∧
    2 * febfBoardQuorum < febfBoardTotalMembers ∧
    febfQuorumMet 2 = false ∧
    febfQuorumMet 3 = true := by decide +kernel

def febfS12S13Regime1Text : StatutoryText :=
  { act := "Federal Employees Benevolent Fund and Group Insurance Act, 1969 (Act II of 1969)"
    citation := "Section 12(3) and Section 13(1) with proviso"
    pdfFile := febfPdf
    pdfPage := 8
    verbatim := "(3) Default in the payment of the subscription either for the reason that the pay of the employee was not drawn or due to his inadvertence, negligence or fault or any other reasons whatsoever shall not affect his right or the right of his family to receive the benevolent grant provided for in section 13, but the amount of unpaid subscriptions may be deducted from the benevolent grant. | (b) had died during the continuance of his employment or dies after retirement before attaining the age of sixty-five years. he or, in the event of his death, his family shall be entitled to receive benevolent grant from the Benevolent Fund according to the rates specified in column (3) of the First Schedule, for a period of fifteen years or upto the date on which the employee attains or might have attained if he were alive, the age of sixty-five years, whichever is earlier: Provided that in the case of an employee who dies after having drawn benevolent grant under this sub-section, the said period of fifteen years shall be reckoned from the date from which he became eligible to the grant." }

def febfS13Regimes2345Text : StatutoryText :=
  { act := "Federal Employees Benevolent Fund and Group Insurance Act, 1969 (Act II of 1969)"
    citation := "Section 13(2), (3), (4), and (5)(a)–(b)"
    pdfFile := febfPdf
    pdfPage := 9
    verbatim := "or where the employee dies during the continuance of his employment, or during retirement before attaining the age of seventy years, his spouse shall be entitled to receive for life such benevolent grant from the Benevolent Fund as specified in column (4) of the Second Schedule: Provided that, if the deceased employee has no spouse or the spouse dies, other members of his family shall be entitled to receive benevolent grant from Benevolent Fund as prescribed for a period of fifteen years or upto the date the deceased employee would have attained the age of seventy years, whichever is earlier: Provided further that the said period of fifteen years shall be reckoned from the date from which the deceased employee or, as the case may be, the spouse became eligible for such grant. | other members of his family shall be entitled to receive benevolent grant from Benevolent Fund as prescribed for a period of fifteen years * * *. Provided further that the said period of fifteen years shall be reckoned from the date from which the deceased employee or, as the case may be, the spouse became eligible for such grant. (4) The beneficiaries whose grant period has not expired on 30th day of November, 2003 shall be entitled to an increase equal to twenty percent of the grant sanctioned under the rules with effect from the first day of December, 2003, for the remaining period of the grant. (5) Where, on or after the 15th day of June, 2013, an employee died or dies in a security related incident during his employment, his spouse shall be entitled to receive for life such additional monthly benevolent grant from the benevolent fund as may be prescribed: Provided that,__ (a) If the deceased employee has no spouse or the spouse dies, other members of his family shall be entitled to receive the benevolent grant for period of fifteen years; (b) the period of fifteen years under clause (a) shall be reckoned from the date from which the heirs of deceased employee or, as the case may be, the spouse became eligible for such grant; and" }

def febfS15ASecurityLumpSumText : StatutoryText :=
  { act := "Federal Employees Benevolent Fund and Group Insurance Act, 1969 (Act II of 1969)"
    citation := "Section 13(5) proviso (c) and Section 15A"
    pdfFile := febfPdf
    pdfPage := 10
    verbatim := "(c) the grant under this sub-section shall be in addition to other benefits admissible to an employee under this Act. | 15A. Payment of additional lump sum grant on death during service in a security related incident.__ In the event of death of an employee during his employment on or after the 15th day of June, 2013 occurring in a security related incident, the Board shall pay to the family of the deceased employee a special lump sum grant as may be prescribed:" }

def febfS18DefaultText : StatutoryText :=
  { act := "Federal Employees Benevolent Fund and Group Insurance Act, 1969 (Act II of 1969)"
    citation := "Section 18(3)"
    pdfFile := febfPdf
    pdfPage := 11
    verbatim := "(3) Default in the payment of premia either for the reason that the pay of the employee was not drawn or due to his negligence or fault or for any other reason whatsoever shall not affect the right of his family to receive the sum assured in the event of the death of the employee, but the premium remaining unpaid at the time of his death may be recovered from the assured amount." }

/-- Statutory benefit duration result under s. 13. -/
inductive FebfDuration where
  | ineligible
  | forLife
  | cappedYears (yrs : Nat)
  deriving DecidableEq, Repr

/-- Triggering event under s. 13(1)–(5). -/
inductive FebfTrigger where
  | incapacitatedInService
  | deathDuringEmployment
  | deathDuringRetirement
  deriving DecidableEq, Repr

/-- Beneficiary class claiming under s. 13(2), (3), or (5).
Under the provisos to ss. 13(2), (3), and (5)(a)–(b), other family members qualify ONLY if no
eligible spouse is alive (`!eligibleSpouseAlive`), and receive only the *remaining* portion of
the 15-year window reckoned from initial eligibility (`yearsAlreadyDrawn` deducted). -/
inductive FebfClaimant where
  | incapacitatedEmployee
  | survivingSpouse
  | otherFamilyMember (eligibleSpouseAlive : Bool) (yearsAlreadyDrawn : Nat)
  deriving DecidableEq, Repr

/-- s. 13(1) (pre-4 Sept 1988): 15 years or until age 65, whichever is earlier, reckoned from
initial eligibility (`yearsAlreadyDrawn` deducted under the proviso); post-retirement death
requires death *before* attaining age 65 (`empAgeAtEvent < 65`). -/
def febfPre1988Duration (trigger : FebfTrigger) (empAgeAtInitialElig empAgeAtEvent yearsAlreadyDrawn : Nat) :
    FebfDuration :=
  match trigger with
  | .deathDuringRetirement =>
      if empAgeAtEvent < 65 then
        .cappedYears (min 15 (65 - empAgeAtInitialElig) - yearsAlreadyDrawn)
      else .ineligible
  | .incapacitatedInService | .deathDuringEmployment =>
      .cappedYears (min 15 (65 - empAgeAtInitialElig) - yearsAlreadyDrawn)

/-- s. 13(2) (4 Sept 1988 – 30 Nov 2003):
- Incapacitated employee receives for life;
- On death during employment, surviving spouse receives for life, or (if no eligible spouse is
  alive) other family members receive the remaining portion of `min 15 (70 - empAgeAtInitialElig)`
  reckoned from initial eligibility;
- On death during retirement, eligibility requires death **before attaining age 70**
  (`empAgeAtDeath < 70`): if `70 ≤ empAgeAtDeath`, both spouse and non-spouse family are
  ineligible under s. 13(2)! -/
def febf1988To2003Duration (trigger : FebfTrigger) (claimant : FebfClaimant)
    (empAgeAtInitialElig empAgeAtDeath : Nat) : FebfDuration :=
  match trigger, claimant with
  | .incapacitatedInService, .incapacitatedEmployee => .forLife
  | .deathDuringEmployment, .survivingSpouse => .forLife
  | .deathDuringEmployment, .otherFamilyMember eligibleSpouseAlive yearsAlreadyDrawn =>
      if eligibleSpouseAlive then .ineligible
      else .cappedYears (min 15 (70 - empAgeAtInitialElig) - yearsAlreadyDrawn)
  | .deathDuringRetirement, .survivingSpouse =>
      if empAgeAtDeath < 70 then .forLife else .ineligible
  | .deathDuringRetirement, .otherFamilyMember eligibleSpouseAlive yearsAlreadyDrawn =>
      if eligibleSpouseAlive || !(empAgeAtDeath < 70) then .ineligible
      else .cappedYears (min 15 (70 - empAgeAtInitialElig) - yearsAlreadyDrawn)
  | _, _ => .ineligible

/-- s. 13(3) (on/after 1 Dec 2003, after Act VIII of 2015 omitted the age-70 cutoff):
incapacitated employee or surviving spouse receives for life; if no eligible spouse is alive,
other family members receive ONLY the **remaining** portion of the 15-year window reckoned from
initial eligibility (`15 - yearsAlreadyDrawn` — NOT a fresh 15 years after a spouse draws 10!). -/
def febfPost2003Duration (trigger : FebfTrigger) (claimant : FebfClaimant) : FebfDuration :=
  match trigger, claimant with
  | .incapacitatedInService, .incapacitatedEmployee => .forLife
  | .deathDuringEmployment, .survivingSpouse => .forLife
  | .deathDuringRetirement, .survivingSpouse => .forLife
  | .deathDuringEmployment, .otherFamilyMember eligibleSpouseAlive yearsAlreadyDrawn =>
      if eligibleSpouseAlive then .ineligible
      else .cappedYears (15 - yearsAlreadyDrawn)
  | .deathDuringRetirement, .otherFamilyMember eligibleSpouseAlive yearsAlreadyDrawn =>
      if eligibleSpouseAlive then .ineligible
      else .cappedYears (15 - yearsAlreadyDrawn)
  | _, _ => .ineligible

/-- s. 13(5) (additional monthly grant on/after 15 June 2013, in addition to other admissible
benefits per proviso (c)): applies ONLY to **death during employment** in a **security-related
incident** (terrorist act or combating/confronting terrorists). Surviving spouse receives for
life; if no eligible spouse is alive, other family members receive the remaining portion of the
15-year window reckoned from initial eligibility (`15 - yearsAlreadyDrawn`). -/
def febfS13_5_SecurityAdditionalDuration (diedDuringEmployment inSecurityRelatedIncident : Bool)
    (claimant : FebfClaimant) : FebfDuration :=
  if !diedDuringEmployment || !inSecurityRelatedIncident then .ineligible
  else
    match claimant with
    | .survivingSpouse => .forLife
    | .otherFamilyMember eligibleSpouseAlive yearsAlreadyDrawn =>
        if eligibleSpouseAlive then .ineligible
        else .cappedYears (15 - yearsAlreadyDrawn)
    | .incapacitatedEmployee => .ineligible

/-- s. 13(4): 20% increase from 1 Dec 2003 applies ONLY if the beneficiary's grant period had
**not expired on 30 Nov 2003**, and only for the remaining period of the grant.
Computed in **exact paisas** (`1 rupee = 100 paisas`): `120 * baseGrantRs` paisas (`= 1.20 ×`
base grant, e.g. `Rs. 101` → `12,120 paisas = Rs. 121.20`), or unchanged `100 * baseGrantRs`
paisas if already expired on 30 Nov 2003. -/
def febfDec2003GrantPaisas (baseGrantRs : Nat) (unexpiredOn30Nov2003 : Bool) : Nat :=
  if unexpiredOn30Nov2003 then 120 * baseGrantRs else 100 * baseGrantRs

/-- Whole-rupee floor of the s. 13(4) grant (exact when `5 ∣ baseGrantRs`; floors fractional
paisas otherwise, e.g. `Rs. 101` → `Rs. 121` vs. exact `Rs. 121.20`). -/
def febfDec2003IncreasedGrantRsFloor (baseGrantRs : Nat) (unexpiredOn30Nov2003 : Bool) : Nat :=
  febfDec2003GrantPaisas baseGrantRs unexpiredOn30Nov2003 / 100

/-- **s. 13(1)–(5) exact benefit progression & provisos:**
1. Pre-1988 (`s. 13(1)`): age-55 event cuts the 15-year window to 10 years (cap at 65); death
   during retirement at age 65 is ineligible.
2. 1988–2003 (`s. 13(2)`): retired employee's death at age 69 qualifies spouse for life, whereas
   retired death at age 70 (`¬ 70 < 70`) is ineligible! Non-spouse heirs take only if no spouse
   is alive, and their 15-year/age-70 window deducts years already drawn.
3. Post-2003 (`s. 13(3)`): removes the age-70 cutoff, but non-spouse heirs still cannot claim
   while an eligible spouse is alive, and after a spouse draws 10 years they receive only the
   remaining **5** years (not a fresh 15!).
4. Post-15-June-2013 (`s. 13(5)`): additional monthly grant applies strictly to **death during
   employment** in a security-related incident (not retired death), with the same spouse-first
   and remaining-15-year proviso.
5. `s. 13(4)`: 20% top-up in exact paisas applies ONLY to grants unexpired on 30 Nov 2003
   (`Rs. 101` → `12,120 paisas = Rs. 121.20`; expired grants receive no top-up). -/
theorem febf_s13_duration_and_topup :
    febfPre1988Duration .deathDuringEmployment 45 45 0 = .cappedYears 15 ∧
    febfPre1988Duration .deathDuringEmployment 55 55 0 = .cappedYears 10 ∧
    febfPre1988Duration .deathDuringRetirement 65 65 0 = .ineligible ∧
    febf1988To2003Duration .deathDuringRetirement .survivingSpouse 69 69 = .forLife ∧
    febf1988To2003Duration .deathDuringRetirement .survivingSpouse 70 70 = .ineligible ∧
    febf1988To2003Duration .deathDuringEmployment (.otherFamilyMember false 0) 60 60 = .cappedYears 10 ∧
    febf1988To2003Duration .deathDuringEmployment (.otherFamilyMember true 0) 60 60 = .ineligible ∧
    febf1988To2003Duration .deathDuringEmployment (.otherFamilyMember false 6) 60 60 = .cappedYears 4 ∧
    febfPost2003Duration .deathDuringRetirement .survivingSpouse = .forLife ∧
    febfPost2003Duration .deathDuringRetirement (.otherFamilyMember true 0) = .ineligible ∧
    febfPost2003Duration .deathDuringRetirement (.otherFamilyMember false 10) = .cappedYears 5 ∧
    febfPost2003Duration .deathDuringRetirement (.otherFamilyMember false 15) = .cappedYears 0 ∧
    febfS13_5_SecurityAdditionalDuration true true .survivingSpouse = .forLife ∧
    febfS13_5_SecurityAdditionalDuration false true .survivingSpouse = .ineligible ∧
    febfS13_5_SecurityAdditionalDuration true false .survivingSpouse = .ineligible ∧
    febfS13_5_SecurityAdditionalDuration true true (.otherFamilyMember false 10) = .cappedYears 5 ∧
    febfDec2003GrantPaisas 1000 true = 120_000 ∧
    febfDec2003GrantPaisas 101 true = 12_120 ∧
    febfDec2003IncreasedGrantRsFloor 101 true = 121 ∧
    febfDec2003GrantPaisas 1000 false = 100_000 := by decide +kernel

def febfFirstScheduleText : StatutoryText :=
  { act := "Federal Employees Benevolent Fund and Group Insurance Act, 1969 (Act II of 1969)"
    citation := "First Schedule [See sections 12(1) and 13]"
    pdfFile := febfPdf
    pdfPage := 13
    verbatim := "One percent of pay subject to maximum of Rs.26 | 250 and 300 __ 150 301 and 400 __ 175 401 and 500 __ 200 | 2501 and 2600 __ 725 2601 and above __ 750" }

def febfSecondScheduleP14Text : StatutoryText :=
  { act := "Federal Employees Benevolent Fund and Group Insurance Act, 1969 (Act II of 1969)"
    citation := "Second Schedule [See sections 12(1) and 13], S.No. 1–24"
    pdfFile := febfPdf
    pdfPage := 14
    verbatim := "1. 501 to 600 11 270 2. 601 to 700 13 300 3. 701 to 800 15 330 | 24. 2801 to 2900 57 960" }

def febfSecondScheduleP15Text : StatutoryText :=
  { act := "Federal Employees Benevolent Fund and Group Insurance Act, 1969 (Act II of 1969)"
    citation := "Second Schedule [See sections 12(1) and 13], S.No. 25–46"
    pdfFile := febfPdf
    pdfPage := 15
    verbatim := "25. 2901 to 3000 59 990 | 45. 4901 to 5000 99 1590 46. 5001 and above 100 1620." }

/-- First Schedule col. (2): exact monthly subscription in **paisas** (`1%` of `payRs` rupees =
`payRs` paisas, subject to maximum `Rs. 26 = 2,600 paisas`; e.g., `pay = Rs. 250` →
`250 paisas = Rs. 2.50`). -/
def febfFirstScheduleSubPaisas (payRs : Nat) : Nat := min payRs 2_600

/-- Whole-rupee floor of First Schedule col. (2) monthly subscription (`min (payRs / 100) 26`;
exact when `100 ∣ payRs` or `2600 ≤ payRs`, floors fractional paisas otherwise, e.g., `Rs. 250`
floors to `Rs. 2` vs. exact `Rs. 2.50`). -/
def febfFirstScheduleSubRsFloor (payRs : Nat) : Nat :=
  febfFirstScheduleSubPaisas payRs / 100

/-- First Schedule col. (3) (25 statutory pay bands, Rs. 250–300 to Rs. 2601+):
`none` below Rs. 250 (no band printed), `Rs. 150` for `250..300`, `Rs. 175 + 25 * k` for
`301 + 100*k .. 400 + 100*k` (`0 ≤ k ≤ 22`), and `Rs. 750` for `2601+`. -/
def febfFirstScheduleGrant (pay : Nat) : Option Nat :=
  if pay < 250 then none
  else if pay ≤ 300 then some 150
  else if 2601 ≤ pay then some 750
  else some (175 + 25 * ((pay - 301) / 100))

/-- Second Schedule col. (3) (46 statutory pay bands, S.No. 1–46, Rs. 501–600 to Rs. 5001+):
`none` for `pay ≤ 500` (no band printed), `Rs. 11 + 2 * k` for `501 + 100*k .. 600 + 100*k`
(`0 ≤ k ≤ 44`, reaching Rs. 99 at S.No. 45), and `Rs. 100` for `5001+` (S.No. 46: `+1` step). -/
def febfSecondScheduleSub (pay : Nat) : Option Nat :=
  if pay ≤ 500 then none
  else if 5001 ≤ pay then some 100
  else some (11 + 2 * ((pay - 501) / 100))

/-- Second Schedule col. (4) (46 statutory pay bands, S.No. 1–46):
`none` for `pay ≤ 500`, `Rs. 270 + 30 * k` for `0 ≤ k ≤ 44`, and `Rs. 1620` for `5001+`. -/
def febfSecondScheduleGrant (pay : Nat) : Option Nat :=
  if pay ≤ 500 then none
  else if 5001 ≤ pay then some 1620
  else some (270 + 30 * ((pay - 501) / 100))

/-- All 25 bands of the First Schedule `(lo, hi, grant)` (top band `2601+` tested at `2601`). -/
def febfFirstScheduleAll25 : List (Nat × Nat × Nat) :=
  [(250, 300, 150), (301, 400, 175), (401, 500, 200), (501, 600, 225), (601, 700, 250),
   (701, 800, 275), (801, 900, 300), (901, 1000, 325), (1001, 1100, 350), (1101, 1200, 375),
   (1201, 1300, 400), (1301, 1400, 425), (1401, 1500, 450), (1501, 1600, 475), (1601, 1700, 500),
   (1701, 1800, 525), (1801, 1900, 550), (1901, 2000, 575), (2001, 2100, 600), (2101, 2200, 625),
   (2201, 2300, 650), (2301, 2400, 675), (2401, 2500, 700), (2501, 2600, 725), (2601, 5000, 750)]

/-- Exact verification of ALL 25 First Schedule bands and ALL 46 Second Schedule bands (at both
endpoints of every statutory slab), exact paisa subscription (`Rs. 250 → 250 paisas = Rs. 2.50`,
cap `2,600 paisas = Rs. 26.00`), and the S.No. 45→46 subscription `+1` step! -/
theorem febf_schedules_exact_verification :
    febfFirstScheduleSubPaisas 250 = 250 ∧
    febfFirstScheduleSubRsFloor 250 = 2 ∧
    febfFirstScheduleSubPaisas 2600 = 2_600 ∧
    febfFirstScheduleSubPaisas 5000 = 2_600 ∧
    febfFirstScheduleSubRsFloor 5000 = 26 ∧
    febfFirstScheduleGrant 249 = none ∧
    febfFirstScheduleAll25.length = 25 ∧
    febfFirstScheduleAll25.all (fun (lo, hi, g) =>
      febfFirstScheduleGrant lo == some g && febfFirstScheduleGrant hi == some g) = true ∧
    febfSecondScheduleSub 500 = none ∧
    febfSecondScheduleGrant 500 = none ∧
    (List.range 45).all (fun k =>
      let lo := 501 + 100 * k
      let hi := 600 + 100 * k
      febfSecondScheduleSub lo == some (11 + 2 * k) &&
      febfSecondScheduleSub hi == some (11 + 2 * k) &&
      febfSecondScheduleGrant lo == some (270 + 30 * k) &&
      febfSecondScheduleGrant hi == some (270 + 30 * k)) = true ∧
    febfSecondScheduleSub 5000 = some 99 ∧
    febfSecondScheduleSub 5001 = some 100 ∧
    febfSecondScheduleGrant 5000 = some 1590 ∧
    febfSecondScheduleGrant 5001 = some 1620 := by decide +kernel

/-- **Monotonicity of First Schedule subscription (exact paisas):** higher pay never lowers
subscription, and subscription never exceeds Rs. 26 (`2,600 paisas`). -/
theorem febf_first_schedule_sub_mono_and_cap {p1 p2 : Nat} (h : p1 ≤ p2) :
    febfFirstScheduleSubPaisas p1 ≤ febfFirstScheduleSubPaisas p2 ∧
    febfFirstScheduleSubPaisas p2 ≤ 2_600 := by
  dsimp only [febfFirstScheduleSubPaisas]
  constructor
  · rw [Nat.min_def, Nat.min_def]
    by_cases h1 : p1 ≤ 2_600
    · rw [if_pos h1]
      by_cases h2 : p2 ≤ 2_600
      · rw [if_pos h2]; exact h
      · rw [if_neg h2]; exact h1
    · rw [if_neg h1]
      have h2 : ¬ p2 ≤ 2_600 := fun hc => h1 (Nat.le_trans h hc)
      rw [if_neg h2]; exact Nat.le_refl 2_600
  · exact z_min_le_right _ _

/-- **Schedule II strictly improves upon Schedule I across all overlapping pay levels (`≥ 501`):**
for every `pay ≥ 501`, the Second Schedule monthly grant is strictly greater than the First
Schedule monthly grant. -/
theorem febf_second_schedule_strictly_dominates_first (pay : Nat) (h501 : 501 ≤ pay) :
    ∃ g1 g2, febfFirstScheduleGrant pay = some g1 ∧
             febfSecondScheduleGrant pay = some g2 ∧ g1 < g2 := by
  have hge250 : ¬ pay < 250 := Nat.not_lt_of_ge (Nat.le_trans (by decide +kernel) h501)
  have hgt300 : ¬ pay ≤ 300 := Nat.not_le_of_gt (Nat.lt_of_lt_of_le (by decide +kernel) h501)
  have hgt500 : ¬ pay ≤ 500 := Nat.not_le_of_gt h501
  dsimp only [febfFirstScheduleGrant, febfSecondScheduleGrant]
  rw [if_neg hge250, if_neg hgt300, if_neg hgt500]
  by_cases h5001 : 5001 ≤ pay
  · have h2601 : 2601 ≤ pay := Nat.le_trans (by decide +kernel) h5001
    rw [if_pos h2601, if_pos h5001]
    exact ⟨750, 1620, rfl, rfl, by decide +kernel⟩
  · rw [if_neg h5001]
    by_cases h2601 : 2601 ≤ pay
    · rw [if_pos h2601]
      refine ⟨750, 270 + 30 * ((pay - 501) / 100), rfl, rfl, ?_⟩
      have hsub : 2100 ≤ pay - 501 := z_le_sub_of_add_le h2601
      have hdiv : 21 ≤ (pay - 501) / 100 := z_div_le_div_right 100 hsub
      have hmul : 630 ≤ 30 * ((pay - 501) / 100) := Nat.mul_le_mul_left 30 hdiv
      exact Nat.lt_of_lt_of_le (by decide +kernel) (Nat.add_le_add_left hmul 270)
    · rw [if_neg h2601]
      refine ⟨175 + 25 * ((pay - 301) / 100), 270 + 30 * ((pay - 501) / 100), rfl, rfl, ?_⟩
      have hrel : pay - 301 ≤ (pay - 501) + 200 := by
        have h1 : pay - 301 = ((pay - 501) + 501) - 301 :=
          congrArg (fun x => x - 301) (z_sub_add_cancel h501).symm
        have h2 : ((pay - 501) + 501) - 301 = ((pay - 501) + 200 + 301) - 301 := by
          rw [Nat.add_assoc]
        have h3 : pay - 301 = (pay - 501) + 200 :=
          Eq.trans (Eq.trans h1 h2) (z_add_sub_cancel ((pay - 501) + 200) 301)
        exact Nat.le_of_eq h3
      have hq : (pay - 301) / 100 ≤ (pay - 501) / 100 + 2 := by
        have hd : (pay - 301) / 100 ≤ ((pay - 501) + 200) / 100 := z_div_le_div_right 100 hrel
        have hpos : 0 < 100 := by decide +kernel
        have h200 : ((pay - 501) + 200) / 100 = (pay - 501) / 100 + 2 := by
          have hs1 : ((pay - 501) + 100 + 100) / 100 = ((pay - 501) + 100) / 100 + 1 :=
            z_div_add_self ((pay - 501) + 100) 100 hpos
          have hs2 : ((pay - 501) + 100) / 100 = (pay - 501) / 100 + 1 :=
            z_div_add_self (pay - 501) 100 hpos
          have h200eq : (pay - 501) + 200 = (pay - 501) + 100 + 100 :=
            (Nat.add_assoc (pay - 501) 100 100).symm
          rw [h200eq, hs1, hs2]
        rw [h200] at hd
        exact hd
      have hmul1 : 25 * ((pay - 301) / 100) ≤ 25 * ((pay - 501) / 100 + 2) :=
        Nat.mul_le_mul_left 25 hq
      have hmul2 : 25 * ((pay - 501) / 100) ≤ 30 * ((pay - 501) / 100) :=
        Nat.mul_le_mul_right ((pay - 501) / 100) (by decide +kernel)
      have hstep : 175 + 25 * ((pay - 301) / 100) ≤ 225 + 30 * ((pay - 501) / 100) := by
        have ha : 175 + 25 * ((pay - 301) / 100) ≤ 175 + 25 * ((pay - 501) / 100 + 2) :=
          Nat.add_le_add_left hmul1 175
        have hb : 175 + 25 * ((pay - 501) / 100 + 2) = 225 + 25 * ((pay - 501) / 100) := by
          rw [Nat.mul_add, Nat.add_comm (25 * ((pay - 501) / 100)) (25 * 2), ← Nat.add_assoc]
        rw [hb] at ha
        exact Nat.le_trans ha (Nat.add_le_add_left hmul2 225)
      exact Nat.lt_of_le_of_lt hstep
        (Nat.add_lt_add_right (by decide +kernel) (30 * ((pay - 501) / 100)))

/-- **Monotonicity of Second Schedule subscription & monthly grant:** across all covered pay
levels (`501 ≤ p1 ≤ p2`), neither the monthly subscription nor the monthly benevolent grant
ever decreases. -/
theorem febf_second_schedule_mono {p1 p2 : Nat} (h501 : 501 ≤ p1) (hle : p1 ≤ p2) :
    ∃ s1 s2 g1 g2,
      febfSecondScheduleSub p1 = some s1 ∧ febfSecondScheduleSub p2 = some s2 ∧
      febfSecondScheduleGrant p1 = some g1 ∧ febfSecondScheduleGrant p2 = some g2 ∧
      s1 ≤ s2 ∧ g1 ≤ g2 := by
  have hgt1 : ¬ p1 ≤ 500 := Nat.not_le_of_gt h501
  have hgt2 : ¬ p2 ≤ 500 := Nat.not_le_of_gt (Nat.le_trans h501 hle)
  dsimp only [febfSecondScheduleSub, febfSecondScheduleGrant]
  rw [if_neg hgt1, if_neg hgt2, if_neg hgt1, if_neg hgt2]
  by_cases h1 : 5001 ≤ p1
  · have h2 : 5001 ≤ p2 := Nat.le_trans h1 hle
    rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2]
    exact ⟨100, 100, 1620, 1620, rfl, rfl, rfl, rfl, Nat.le_refl _, Nat.le_refl _⟩
  · rw [if_neg h1, if_neg h1]
    have hp1_le : p1 ≤ 5000 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h1)
    have hq1_le : (p1 - 501) / 100 ≤ 44 := by
      have hsub : p1 - 501 ≤ 4499 := Nat.sub_le_sub_right hp1_le 501
      exact z_div_le_div_right 100 hsub
    by_cases h2 : 5001 ≤ p2
    · rw [if_pos h2, if_pos h2]
      refine ⟨11 + 2 * ((p1 - 501) / 100), 100, 270 + 30 * ((p1 - 501) / 100), 1620,
              rfl, rfl, rfl, rfl, ?_, ?_⟩
      · exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hq1_le) 11) (by decide +kernel)
      · exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 30 hq1_le) 270) (by decide +kernel)
    · rw [if_neg h2, if_neg h2]
      have hdiv : (p1 - 501) / 100 ≤ (p2 - 501) / 100 :=
        z_div_le_div_right 100 (Nat.sub_le_sub_right hle 501)
      exact ⟨11 + 2 * ((p1 - 501) / 100), 11 + 2 * ((p2 - 501) / 100),
             270 + 30 * ((p1 - 501) / 100), 270 + 30 * ((p2 - 501) / 100),
             rfl, rfl, rfl, rfl,
             Nat.add_le_add_left (Nat.mul_le_mul_left 2 hdiv) 11,
             Nat.add_le_add_left (Nat.mul_le_mul_left 30 hdiv) 270⟩


/-! ## 9. Petroleum Act, 1934 (Act XXX of 1934, as amended by Act XLII of 2023 & Act XXVI of 2025)

**Important primary-source verification note:**
The official Pakistan Code PDF (uploaded 06-10-2025) incorporates **Act No. XLII of 2023** and
**Act No. XXVI of 2025**, which **metricated** the Act: flash-point boundaries are now in
**degrees Centigrade** (`< 24°C`, `24–54°C`, `55–92°C`, `≥ 93°C`, NOT Fahrenheit) and storage
ceilings are in **liters** (`10 L`, `2,000 L`, `800 L`, `30 L`, `1 L`, `25 L`, `100 L`, NOT
gallons). Moreover, **zero imprisonment is printed** anywhere in s. 23 — penalties combine
rupee fines (up to Rs. 100,000,000 for smuggled petroleum at a licensed facility, or Federal
Government-determined caps under s. 23(1)–(2)) with **mandatory licence cancellation** under
s. 23(3C), **mandatory confiscation** of smuggling conveyances and their petroleum contents
under s. 23(3D), and sealing/closure/confiscation liability under ss. 23(3A)–(3C) & 24 — yet
s. 25 assigns trial jurisdiction to the **Court of Sessions**! (Note also s. 19(1) & (3)
anomaly: testing certificates still name only Class A and Class B after the 2023 substitution!) -/

def petS2ClassABText : StatutoryText :=
  { act := "Petroleum Act, 1934 (Act XXX of 1934, as amended through Act XXVI of 2025)"
    citation := "Section 2(b) and (ba)"
    pdfFile := petroleumPdf
    pdfPage := 3
    verbatim := "(b) “petroleum class A” means petroleum having flashpoint below twenty-four degrees centigrade; (ba) “petroleum class B” means petroleum having flashpoint of twenty-four degrees centigrade and above, but below fifty-five degrees centigrade;" }

def petS2ClassCExcludedText : StatutoryText :=
  { act := "Petroleum Act, 1934 (Act XXX of 1934, as amended through Act XXVI of 2025)"
    citation := "Section 2(bb) and (bc)"
    pdfFile := petroleumPdf
    pdfPage := 4
    verbatim := "(bb) “petroleum class C” means petroleum having flashpoint of fifty-five degrees centigrade and above, but below ninety-three degrees centigrade; (bc) “excluded petroleum” means petroleum having flashpoint of ninety-three degrees centigrade and above;" }

def petS11ExcludedText : StatutoryText :=
  { act := "Petroleum Act, 1934 (Act XXX of 1934, as amended through Act XXVI of 2025)"
    citation := "Section 11"
    pdfFile := petroleumPdf
    pdfPage := 7
    verbatim := "11. Exemption of excluded petroleum. Nothing in this Chapter shall apply to any petroleum which has its flashing‑point not below ninety-three degrees centigrade." }

/-- The four statutory flash-point classes in s. 2(b), (ba), (bb), (bc) (Centigrade). -/
inductive PetroleumClass where
  | classA
  | classB
  | classC
  | excluded
  deriving DecidableEq, Repr

/-- Exact statutory flash-point classification on integer temperatures `flashPointC : Int` (°C,
covering negative flash points such as petrol at `-43°C`). -/
def classifyPetroleum (flashPointC : Int) : PetroleumClass :=
  if flashPointC < 24 then .classA
  else if flashPointC < 55 then .classB
  else if flashPointC < 93 then .classC
  else .excluded

/-- s. 11: Chapter I exempts excluded petroleum (`93°C ≤ flashPointC`). -/
def petroleumChapter1Exempt (flashPointC : Int) : Bool :=
  decide (classifyPetroleum flashPointC = .excluded)

/-- **Exact Centigrade flash-point partition:** every integer Celsius temperature falls into
exactly one of Class A (`< 24`), Class B (`24 ≤ fp < 55`), Class C (`55 ≤ fp < 93`), or
Excluded (`93 ≤ fp`), with exact boundary transitions at `23/24`, `54/55`, `92/93` and
negative flash points (e.g. `-43°C`) in Class A. -/
theorem petroleum_flashpoint_partition (fp : Int) :
    (classifyPetroleum fp = .classA ↔ fp < 24) ∧
    (classifyPetroleum fp = .classB ↔ (24 ≤ fp ∧ fp < 55)) ∧
    (classifyPetroleum fp = .classC ↔ (55 ≤ fp ∧ fp < 93)) ∧
    (classifyPetroleum fp = .excluded ↔ 93 ≤ fp) := by
  dsimp only [classifyPetroleum]
  cases fp with
  | negSucc k =>
    have h24 : Int.negSucc k < (24 : Int) := z_int_negSucc_lt_ofNat k 24
    rw [if_pos h24]
    refine ⟨⟨fun _ => h24, fun _ => rfl⟩,
            ⟨fun h => PetroleumClass.noConfusion h, fun ⟨hle, _⟩ => absurd hle (z_int_not_ofNat_le_negSucc 24 k)⟩,
            ⟨fun h => PetroleumClass.noConfusion h, fun ⟨hle, _⟩ => absurd hle (z_int_not_ofNat_le_negSucc 55 k)⟩,
            ⟨fun h => PetroleumClass.noConfusion h, fun hle => absurd hle (z_int_not_ofNat_le_negSucc 93 k)⟩⟩
  | ofNat n =>
    by_cases hn24 : n < 24
    · have hi24 : Int.ofNat n < 24 := (z_int_ofNat_lt_iff n 24).mpr hn24
      rw [if_pos hi24]
      refine ⟨⟨fun _ => hi24, fun _ => rfl⟩,
              ⟨fun h => PetroleumClass.noConfusion h, fun ⟨hle, _⟩ =>
                absurd hn24 (Nat.not_lt_of_ge ((z_int_ofNat_le_iff 24 n).mp hle))⟩,
              ⟨fun h => PetroleumClass.noConfusion h, fun ⟨hle, _⟩ =>
                absurd (Nat.lt_trans hn24 (by decide +kernel))
                  (Nat.not_lt_of_ge ((z_int_ofNat_le_iff 55 n).mp hle))⟩,
              ⟨fun h => PetroleumClass.noConfusion h, fun hle =>
                absurd (Nat.lt_trans hn24 (by decide +kernel))
                  (Nat.not_lt_of_ge ((z_int_ofNat_le_iff 93 n).mp hle))⟩⟩
    · have hni24 : ¬ (Int.ofNat n < 24) := fun h => hn24 ((z_int_ofNat_lt_iff n 24).mp h)
      have hge24 : 24 ≤ n := Nat.le_of_not_lt hn24
      rw [if_neg hni24]
      by_cases hn55 : n < 55
      · have hi55 : Int.ofNat n < 55 := (z_int_ofNat_lt_iff n 55).mpr hn55
        rw [if_pos hi55]
        refine ⟨⟨fun h => PetroleumClass.noConfusion h, fun h => absurd h hni24⟩,
                ⟨fun _ => ⟨(z_int_ofNat_le_iff 24 n).mpr hge24, hi55⟩, fun _ => rfl⟩,
                ⟨fun h => PetroleumClass.noConfusion h, fun ⟨hle, _⟩ =>
                  absurd hn55 (Nat.not_lt_of_ge ((z_int_ofNat_le_iff 55 n).mp hle))⟩,
                ⟨fun h => PetroleumClass.noConfusion h, fun hle =>
                  absurd (Nat.lt_trans hn55 (by decide +kernel))
                    (Nat.not_lt_of_ge ((z_int_ofNat_le_iff 93 n).mp hle))⟩⟩
      · have hni55 : ¬ (Int.ofNat n < 55) := fun h => hn55 ((z_int_ofNat_lt_iff n 55).mp h)
        have hge55 : 55 ≤ n := Nat.le_of_not_lt hn55
        rw [if_neg hni55]
        by_cases hn93 : n < 93
        · have hi93 : Int.ofNat n < 93 := (z_int_ofNat_lt_iff n 93).mpr hn93
          rw [if_pos hi93]
          refine ⟨⟨fun h => PetroleumClass.noConfusion h, fun h => absurd h hni24⟩,
                  ⟨fun h => PetroleumClass.noConfusion h, fun ⟨_, hlt⟩ => absurd hlt hni55⟩,
                  ⟨fun _ => ⟨(z_int_ofNat_le_iff 55 n).mpr hge55, hi93⟩, fun _ => rfl⟩,
                  ⟨fun h => PetroleumClass.noConfusion h, fun hle =>
                    absurd hn93 (Nat.not_lt_of_ge ((z_int_ofNat_le_iff 93 n).mp hle))⟩⟩
        · have hni93 : ¬ (Int.ofNat n < 93) := fun h => hn93 ((z_int_ofNat_lt_iff n 93).mp h)
          have hge93 : 93 ≤ n := Nat.le_of_not_lt hn93
          rw [if_neg hni93]
          refine ⟨⟨fun h => PetroleumClass.noConfusion h, fun h => absurd h hni24⟩,
                  ⟨fun h => PetroleumClass.noConfusion h, fun ⟨_, hlt⟩ => absurd hlt hni55⟩,
                  ⟨fun h => PetroleumClass.noConfusion h, fun ⟨_, hlt⟩ => absurd hlt hni93⟩,
                  ⟨fun _ => (z_int_ofNat_le_iff 93 n).mpr hge93, fun _ => rfl⟩⟩

theorem petroleum_flashpoint_boundaries :
    classifyPetroleum (-43) = .classA ∧
    classifyPetroleum 23 = .classA ∧
    classifyPetroleum 24 = .classB ∧
    classifyPetroleum 54 = .classB ∧
    classifyPetroleum 55 = .classC ∧
    classifyPetroleum 92 = .classC ∧
    classifyPetroleum 93 = .excluded ∧
    petroleumChapter1Exempt 92 = false ∧
    petroleumChapter1Exempt 93 = true := by decide +kernel

def petS6S7ExemptionsText : StatutoryText :=
  { act := "Petroleum Act, 1934 (Act XXX of 1934, as amended through Act XXVI of 2025)"
    citation := "Section 6 proviso (a) and Section 7"
    pdfFile := petroleumPdf
    pdfPage := 6
    verbatim := "any securely stoppered glass, stoneware or metal receptacle of less than ten liters capacity containing petroleum class A which is not for sale | 7. No licence needed for small stocks of petroleum class B not in bulk. Notwithstanding anything contained in this Chapter, a person need not obtain a licence for the transport or storage of petroleum class B if the total quantity in his possession at any one place does not exceed two thousand liters and none of it is contained in a receptacle exceeding eight hundred liters in capacity." }

def petS8S9ExemptionsText : StatutoryText :=
  { act := "Petroleum Act, 1934 (Act XXX of 1934, as amended through Act XXVI of 2025)"
    citation := "Sections 8(1)–(2) and 9(1)–(2)"
    pdfFile := petroleumPdf
    pdfPage := 7
    verbatim := "a person need not obtain a licence for the import, transport or storage of petroleum class A not intended for sale if the total quantity in his possession does not exceed thirty liters. | securely stoppered receptacles of glass, stoneware or metal which shall not in the case of receptacles of glass or stoneware exceed one liter in capacity or in the case of receptacles of metal twenty-five liters in capacity. | 9. Exemptions for motor conveyances and stationary engines.__ (1) The owner of a motor conveyance, who complies with requirements of the law for the time being in force relating to the registration and licensing of such conveyance and its driver or pilot and the owner of any stationary internal combustion engine, shall not be required to obtain a licence__ | for the transport or storage of petroleum class A, not exceeding hundred liters in quantity in addition to any quantity possessed under clause (a), provided the petroleum is intended to be used to generate motive power for the motor conveyance or engine: | Provided further that the total quantity of petroleum class A which may be stored without a licence under clause (b) shall not exceed hundred liters, notwithstanding that such owner may possess other motor conveyances or engines. (2) The petroleum class A transported or stored without a licence under clause (b) of sub‑section (1) shall be kept as provided in sub‑section (2) of section 8, and, if it exceeds thirty liters in quantity, shall be stored in an isolated place which does not communicate with any room where any person resides or works or in any room where persons assemble." }

/-- Receptacle materials regulated by ss. 6 proviso (a) and 8(2).
Only glass, stoneware, and metal qualify; `.other` (e.g., plastic jerrycans) is excluded. -/
inductive ReceptacleMaterial where
  | glassOrStoneware
  | metal
  | other
  deriving DecidableEq, Repr

/-- s. 6 proviso (a): Class A not-for-sale warning-label exemption requires a securely stoppered
**glass, stoneware, or metal** receptacle (`mat ≠ .other`; e.g., a 9L plastic container fails!)
of `< 10 L` capacity containing Class A petroleum not for sale. -/
def petClassAWarningExempt (mat : ReceptacleMaterial) (notForSale stoppered : Bool)
    (receptacleLiters : Nat) : Bool :=
  (match mat with | .glassOrStoneware | .metal => true | .other => false) &&
    notForSale && stoppered && decide (receptacleLiters < 10)

/-- s. 7: Class B non-licensed transport/storage requires total quantity **at any one place**
`≤ 2,000 L` (`totalLitersAtOnePlace ≤ 2_000`) and no receptacle exceeding `800 L`. -/
def petClassBNoLicenceOk (totalLitersAtOnePlace maxReceptacleLiters : Nat) : Bool :=
  decide (totalLitersAtOnePlace ≤ 2_000) && decide (maxReceptacleLiters ≤ 800)

/-- s. 8(2): Class A receptacle ceiling — securely stoppered glass/stoneware (`≤ 1 L`) or metal
(`≤ 25 L`); other materials (such as plastic) are disallowed. -/
def petClassAReceptacleOk (mat : ReceptacleMaterial) (stoppered : Bool) (capLiters : Nat) : Bool :=
  stoppered &&
    match mat with
    | .glassOrStoneware => decide (capLiters ≤ 1)
    | .metal            => decide (capLiters ≤ 25)
    | .other            => false

/-- s. 8(1)–(2): Class A non-sale non-licensed import/transport/storage (`≤ 30 L` + s. 8(2)). -/
def petClassANoLicenceOk (notForSale : Bool) (totalLiters : Nat)
    (mat : ReceptacleMaterial) (stoppered : Bool) (capLiters : Nat) : Bool :=
  notForSale && decide (totalLiters ≤ 30) && petClassAReceptacleOk mat stoppered capLiters

/-- s. 9(1)(b) & (2): motor conveyance / stationary engine owner's additional Class A reserve
(`≤ 100 L` aggregate across all conveyances/engines, in addition to fuel tank under cl. (a)):
requires:
1. `ownerAndConveyanceCompliant`: owner is either a stationary internal-combustion-engine owner
   or a motor-conveyance owner complying with registration & licensing laws for the conveyance
   and its driver or pilot (s. 9(1)),
2. `forMotivePower`: petroleum is intended to generate motive power for the conveyance/engine,
3. s. 8(2) receptacle compliance, AND
4. whenever `30 < totalLiters`, storage in an isolated place **not communicating with any room
   where any person resides or works or in any room where persons assemble**
   (`isolatedFromListedRooms`). -/
def petMotorReserveNoLicenceOk (ownerAndConveyanceCompliant forMotivePower : Bool)
    (totalLiters : Nat) (mat : ReceptacleMaterial) (stoppered : Bool) (capLiters : Nat)
    (isolatedFromListedRooms : Bool) : Bool :=
  ownerAndConveyanceCompliant &&
    forMotivePower &&
    decide (totalLiters ≤ 100) &&
    petClassAReceptacleOk mat stoppered capLiters &&
    (decide (totalLiters ≤ 30) || isolatedFromListedRooms)

/-- **Metricated non-licensed quantity, material & isolation boundaries:** checks exact liter
ceilings (`9/10`, `2000/2001`, `800/801`, `30/31`, `1/2`, `25/26`, `100/101`), rejects 9L
non-glass/stoneware/metal (plastic) containers under s. 6(a), checks s. 9(1) registration &
motive-power gates, and checks s. 9(2) isolation excluding listed rooms. -/
theorem petroleum_storage_and_receptacle_ceilings :
    petClassAWarningExempt .metal true true 9 = true ∧
    petClassAWarningExempt .glassOrStoneware true true 9 = true ∧
    petClassAWarningExempt .other true true 9 = false ∧
    petClassAWarningExempt .metal true true 10 = false ∧
    petClassBNoLicenceOk 2000 800 = true ∧
    petClassBNoLicenceOk 2001 800 = false ∧
    petClassBNoLicenceOk 2000 801 = false ∧
    petClassANoLicenceOk true 30 .glassOrStoneware true 1 = true ∧
    petClassANoLicenceOk true 30 .glassOrStoneware true 2 = false ∧
    petClassANoLicenceOk true 30 .metal true 25 = true ∧
    petClassANoLicenceOk true 30 .metal true 26 = false ∧
    petClassANoLicenceOk true 30 .other true 1 = false ∧
    petClassANoLicenceOk true 31 .metal true 25 = false ∧
    petMotorReserveNoLicenceOk false true 30 .metal true 25 false = false ∧
    petMotorReserveNoLicenceOk true true 30 .metal true 25 false = true ∧
    petMotorReserveNoLicenceOk true true 31 .metal true 25 false = false ∧
    petMotorReserveNoLicenceOk true true 31 .metal true 25 true = true ∧
    petMotorReserveNoLicenceOk true true 100 .metal true 25 true = true ∧
    petMotorReserveNoLicenceOk true true 101 .metal true 25 true = false := by decide +kernel

/-- **s. 8 → s. 9(1)(b) quantity/receptacle containment (assuming compliant owner & motive-power
purpose):** any Class A holding satisfying s. 8 (`≤ 30 L` and compliant receptacles) satisfies
s. 9(1)(b)'s quantity, receptacle, and isolation bounds (`≤ 100 L`, no isolation needed at
`≤ 30 L`) *provided* the holder satisfies s. 9(1)'s independent prerequisites
(`ownerAndConveyanceCompliant = true` and `forMotivePower = true`). -/
theorem petroleum_s8_subsumes_s9_without_isolation (totalLiters capLiters : Nat)
    (mat : ReceptacleMaterial) (stoppered : Bool)
    (hs8 : petClassANoLicenceOk true totalLiters mat stoppered capLiters = true) :
    petMotorReserveNoLicenceOk true true totalLiters mat stoppered capLiters false = true := by
  dsimp only [petClassANoLicenceOk, petMotorReserveNoLicenceOk] at hs8 ⊢
  cases h30 : decide (totalLiters ≤ 30)
  · rw [h30] at hs8; exact Bool.noConfusion hs8
  · rw [h30] at hs8
    have hle100 : totalLiters ≤ 100 := Nat.le_trans (of_decide_eq_true h30) (by decide +kernel)
    rw [decide_eq_true hle100]
    cases hrec : petClassAReceptacleOk mat stoppered capLiters
    · rw [hrec] at hs8; exact Bool.noConfusion hs8
    · rfl

def petS19CertAnomalyText : StatutoryText :=
  { act := "Petroleum Act, 1934 (Act XXX of 1934, as amended through Act XXVI of 2025)"
    citation := "Section 19(1) (testing-certificate Class C omission anomaly after Act XLII of 2023)"
    pdfFile := petroleumPdf
    pdfPage := 9
    verbatim := "19. Certificate of testing.__ (1) The testing officer after testing samples of petroleum shall make out a certificate in the prescribed form, stating whether the petroleum is petroleum class A or petroleum class B, and, if the petroleum is petroleum class B, the flashing‑point of the petroleum." }

/-- s. 19(1) anomaly: after Act XLII of 2023 replaced "dangerous/non-dangerous petroleum" with
Class A/B/C/excluded, s. 19(1) only mentions Class A and Class B on testing certificates. -/
def petS19CertificateNamesClass : PetroleumClass → Bool
  | .classA | .classB => true
  | .classC | .excluded => false

theorem petroleum_s19_classC_omission :
    petS19CertificateNamesClass .classA = true ∧
    petS19CertificateNamesClass .classB = true ∧
    petS19CertificateNamesClass .classC = false ∧
    petS19CertificateNamesClass .excluded = false := by decide +kernel

def petS20RetestText : StatutoryText :=
  { act := "Petroleum Act, 1934 (Act XXX of 1934, as amended through Act XXVI of 2025)"
    citation := "Section 20(1)"
    pdfFile := petroleumPdf
    pdfPage := 10
    verbatim := "within seven days from the date on which he received intimation of the result of the test, apply to the officer empowered under section 14 to have fresh samples of the petroleum taken and tested." }

def petS23Sub1Text : StatutoryText :=
  { act := "Petroleum Act, 1934 (Act XXX of 1934, as amended through Act XXVI of 2025)"
    citation := "Section 23(1)"
    pdfFile := petroleumPdf
    pdfPage := 11
    verbatim := "shall be punishable with fine which may extend to equal to licence fee or as determined by the Federal Government from time to time rupees." }

def petS23Sub2To3CText : StatutoryText :=
  { act := "Petroleum Act, 1934 (Act XXX of 1934, as amended through Act XXVI of 2025)"
    citation := "Section 23(2), (3), (3A), (3B) with provisos, and (3C)"
    pdfFile := petroleumPdf
    pdfPage := 12
    verbatim := "fine which may extend to two times licence fee or as determined by the Federal Government from time to time rupees. | (a) illegally imports, transports, stores, sales produce, refines or blends any petroleum shall be punishable with the fine of one million rupees; and (b) whoever repeats offence under clause (a), shall be liable to pay fine of five million rupees. | the owner thereof shall fine of ten million Rupees. | allowed a grace period of six months, from the date of expiry or cancellation of such license, to get the license renewed or restored under the applicable laws failing which such facility shall be liable to closure and all machinery, equipment, materials, storage tanks, receptacles and petroleum products being employed or sold therein shall be liable to confiscation by the Deputy Commissioner or any officer authorized by him not below the rank of Assistant Commissioner, as the case may be and the owner thereof fine of one million Rupees: Provided that the Department of Explosives shall renew the license within one month from the date of receipt of the application, required documents, and the prescribed fee. | Appeal may be filed within thirty days from the date of the announcement of the decision of the officer concerned. | and a fine of hundred million Rupees, and the Department of Explosives shall cancel the license of such premises or facility, as the case may be." }

def petS23Sub4S24S25Text : StatutoryText :=
  { act := "Petroleum Act, 1934 (Act XXX of 1934, as amended through Act XXVI of 2025)"
    citation := "Sections 23(3D), 23(4), 24(2), and 25"
    pdfFile := petroleumPdf
    pdfPage := 13
    verbatim := "(3D) Any means of transportation involved in transporting smuggled petroleum products, and petroleum products contained therein, shall be confiscated by the appropriate officers as notified under clause (b) of section 2 of the Customs Act, 1969 (IV of 1969). | (4) Where in any accident loss of human life or serious bodily injury to persons has occurred and the accident happens due to contravention of any of the provisions of this Act or of any of the rules made thereunder, offender shall be punishable with fine up to ten million rupees. | (2) Any person aggrieved by the decision or order made under sub-section (1) may prefer an appeal before the concerned Court of sessions within thirty days from the date of communication of such decision or order. 25. Jurisdiction.__ The offences punishable under this Act shall be triable by Court of Sessions." }

/-- Petroleum Act testing, Form K renewal (expired or cancelled licence), and appeal clocks. -/
def petRetestDays : Nat := 7
def petFormKGraceMonths : Nat := 6
def petFormKRenewalClockMonths : Nat := 1
def petFormKAppealDays : Nat := 30
def petConfiscationAppealDays : Nat := 30

/-- Fixed/capped rupee-penalty offences under Petroleum Act s. 23(3)–(4) (zero imprisonment
printed — with mandatory licence cancellation under s. 23(3C), mandatory confiscation of
smuggling conveyances and their contents under s. 23(3D), and sealing/closure/confiscation
liability under ss. 23(3A)–(3C)). -/
inductive PetroleumRupeeOffence where
  | s23_3a_illegalActivityFirst
  | s23_3b_illegalActivityRepeat
  | s23_3A_unlicensedRetailFacility
  | s23_3B_expiredOrCancelledFormKAfterGrace
  | s23_3C_smuggledPetroleumLicensedFacility
  | s23_4_fatalOrSeriousInjuryAccident
  deriving DecidableEq, Repr

def petroleumRupeePenalty : PetroleumRupeeOffence → Penalty
  | .s23_3a_illegalActivityFirst =>
      { maxMonths := 0, imprisonmentKind := .none,
        fineFloor := 1_000_000, fineCap := some 1_000_000, mode := .fineOnly }
  | .s23_3b_illegalActivityRepeat =>
      { maxMonths := 0, imprisonmentKind := .none,
        fineFloor := 5_000_000, fineCap := some 5_000_000, mode := .fineOnly }
  | .s23_3A_unlicensedRetailFacility =>
      { maxMonths := 0, imprisonmentKind := .none,
        fineFloor := 10_000_000, fineCap := some 10_000_000,
        mode := .fineOnly, forfeiture := .liable }
  | .s23_3B_expiredOrCancelledFormKAfterGrace =>
      { maxMonths := 0, imprisonmentKind := .none,
        fineFloor := 1_000_000, fineCap := some 1_000_000,
        mode := .fineOnly, forfeiture := .liable }
  | .s23_3C_smuggledPetroleumLicensedFacility =>
      { maxMonths := 0, imprisonmentKind := .none,
        fineFloor := 100_000_000, fineCap := some 100_000_000,
        mode := .fineOnly, forfeiture := .liable }
  | .s23_4_fatalOrSeriousInjuryAccident =>
      { maxMonths := 0, imprisonmentKind := .none,
        fineFloor := 0, fineCap := some 10_000_000, mode := .fineOnly }

/-- s. 23(3C): Department of Explosives **shall cancel the license** of a licensed facility
involved in storing or selling smuggled petroleum products. -/
def petMandatoryLicenceCancellation : PetroleumRupeeOffence → Bool
  | .s23_3C_smuggledPetroleumLicensedFacility => true
  | _ => false

/-- s. 23(3D): **mandatory confiscation** of any means of transportation carrying smuggled
petroleum products together with the petroleum products contained therein. -/
def petS23Sub3DConveyanceConfiscation : ForfeitureKind := .mandatory

/-- s. 23(1)–(2): general contravention fine ceiling — `1×` licence fee (first offence) or `2×`
licence fee (repeat offence), unless overridden by an amount `"as determined by the Federal
Government from time to time"` (`fedGovOverride`). -/
def petroleumGeneralMaxFine (licenceFee : Nat) (isRepeat : Bool)
    (fedGovOverride : Option Nat := none) : Nat :=
  match fedGovOverride with
  | some cap => cap
  | none => if isRepeat then 2 * licenceFee else licenceFee

/-- **Petroleum Act 2023/2025 penalty ladder & clocks:**
- Zero imprisonment is printed across s. 23 (paired with mandatory licence cancellation under
  s. 23(3C), mandatory confiscation of smuggling conveyances and contents under s. 23(3D), and
  sealing/closure/confiscation liability under ss. 23(3A)–(3C)), yet s. 25 vests trial in the
  Court of Sessions;
- Storing/selling smuggled petroleum at a licensed facility (Rs. 100M + mandatory licence
  cancellation) carries 10× the fine cap of an accident causing loss of human life or serious
  bodily injury (Rs. 10M);
- Repeat general offence doubles the licence-fee ceiling when no Federal Government override
  applies, while `fedGovOverride` substitutes the Federal Government's notified ceiling. -/
theorem petroleum_penalties_and_clocks (fee cap d : Nat) :
    petroleumGeneralMaxFine fee true = 2 * petroleumGeneralMaxFine fee false ∧
    petroleumGeneralMaxFine fee false (some cap) = cap ∧
    (∀ o : PetroleumRupeeOffence, (petroleumRupeePenalty o).hasImprisonment = false) ∧
    petMandatoryLicenceCancellation .s23_3C_smuggledPetroleumLicensedFacility = true ∧
    petS23Sub3DConveyanceConfiscation = .mandatory ∧
    (petroleumRupeePenalty .s23_3C_smuggledPetroleumLicensedFacility).fineCap = some 100_000_000 ∧
    (petroleumRupeePenalty .s23_4_fatalOrSeriousInjuryAccident).fineCap = some 10_000_000 ∧
    withinDays petRetestDays d (d + 7) = true ∧
    petFormKGraceMonths = 6 ∧
    petFormKRenewalClockMonths = 1 ∧
    withinDays petFormKAppealDays d (d + 30) = true ∧
    withinDays petConfiscationAppealDays d (d + 30) = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, withinDays_last_day 7 d, rfl, rfl,
          withinDays_last_day 30 d, withinDays_last_day 30 d⟩
  intro o
  cases o <;> rfl


/-! ## 10. Antiquities Act, 1975 (Act VII of 1976) -/

def antS2AncientAgeText : StatutoryText :=
  { act := "Antiquities Act, 1975 (Act VII of 1976)"
    citation := "Section 2(b) (subs. by Act 21 of 1992)"
    pdfFile := antiquitiesPdf
    pdfPage := 3
    verbatim := "(b) “ancient”, in relation to an antiquity, means an antiquity which has been in existence for a period of not less than seventy­five years;" }

/-- s. 2(b): statutory `"ancient"` age threshold (`≥ 75 years`). -/
def antiquityMinAgeYears : Nat := 75

def isAncientAntiquity (ageYears : Nat) : Bool :=
  decide (antiquityMinAgeYears ≤ ageYears)

theorem antiquity_age_threshold :
    isAncientAntiquity 74 = false ∧ isAncientAntiquity 75 = true := ⟨rfl, rfl⟩

def antS5ADiscoveryText : StatutoryText :=
  { act := "Antiquities Act, 1975 (Act VII of 1976)"
    citation := "Section 5A(1), (2), and (4)"
    pdfFile := antiquitiesPdf
    pdfPage := 5
    verbatim := "Whoever discovers, or finds accidentally any movable antiquity shall inform the Director General within seven days of its being discovered or found and preserve it for the period specified in sub-section (2). (2) If, within seven days of his being informed under sub-section (1) of the discovery of a movable antiquity or of a movable antiquity having been found, the Director General decides to take over the antiquity for purposes of custody, preservation and protection the person discovering or finding it shall hand it over to the Director General or a person authorised by him in writing. | punishable with imprisonment for a term which may extend to three years, or with fine, or with both, and; the court convicting such person shall direct that the antiquity in respect of which such contravention has taken place shall stand forfeited to the Federal Government." }

def antS9PreemptionText : StatutoryText :=
  { act := "Antiquities Act, 1975 (Act VII of 1976)"
    citation := "Section 9(2) and (4)"
    pdfFile := antiquitiesPdf
    pdfPage := 6
    verbatim := "(2) If the Director General does not exercise with respect to any antiquity or property the right of pre‑emption within a period of three months from the date of notice given under subsection (l), the antiquity or property may be sold to any person after the expiry of the said period and a notice of such sale shall be given to the Director General. | (4) All sales in contravention of sub-section (3) shall be void and the antiquity or property so sold shall be forfeited to the Federal Government." }

def antS11RepresentationText : StatutoryText :=
  { act := "Antiquities Act, 1975 (Act VII of 1976)"
    citation := "Section 11(1)"
    pdfFile := antiquitiesPdf
    pdfPage := 7
    verbatim := "may, within three months of the service of a copy of the notification, make a representation in writing to the Federal Government against the notification." }

def antS12AndS14Text : StatutoryText :=
  { act := "Antiquities Act, 1975 (Act VII of 1976)"
    citation := "Section 12(5) and Section 14(1)"
    pdfFile := antiquitiesPdf
    pdfPage := 8
    verbatim := "(5) An agreement under this section in relation to an antiquity may be terminated upon six months' notice in writing given by the Director General, with the previous sanction of the Federal Government, to the owner or by the owner to the Director General. | where the estimated cost of maintaining and preserving the antiquity does not exceed on thousand rupees, make an application to the District Judge." }

/-- Statutory notice, representation, pre-emption, termination, and endowment thresholds. -/
def antDiscoveryReportDays : Nat := 7
def antDgTakeoverDecisionDays : Nat := 7
def antPreemptionMonths : Nat := 3
def antProtectionReprMonths : Nat := 3
def antGuardianshipTerminationMonths : Nat := 6
def antEndowmentSummaryCostCapRs : Nat := 1_000

/-- s. 5A(1)–(2): combined finder preservation window when reported on day `reportDay`
(within 7 days of `foundDay`) and DG decides by `decisionDay` (within 7 days of `reportDay`):
at most `14 days` from discovery. -/
theorem antiquity_s5A_and_procedural_clocks (foundDay reportDay decisionDay m : Nat)
    (h1 : withinDays antDiscoveryReportDays foundDay reportDay = true)
    (h2 : withinDays antDgTakeoverDecisionDays reportDay decisionDay = true) :
    decisionDay ≤ foundDay + 14 ∧
    withinDays antDiscoveryReportDays foundDay (foundDay + 7) = true ∧
    withinDays antDiscoveryReportDays foundDay (foundDay + 8) = false ∧
    antPreemptionMonths = 3 ∧
    antProtectionReprMonths = 3 ∧
    antGuardianshipTerminationMonths = 6 ∧
    antEndowmentSummaryCostCapRs = 1_000 ∧
    withinMonths antProtectionReprMonths m (m + 3) = true := by
  dsimp only [withinDays, antDiscoveryReportDays, antDgTakeoverDecisionDays] at h1 h2
  have hr : reportDay ≤ foundDay + 7 := by
    cases h : decide (foundDay ≤ reportDay)
    · rw [h] at h1; exact Bool.noConfusion h1
    · rw [h] at h1; exact of_decide_eq_true h1
  have hd : decisionDay ≤ reportDay + 7 := by
    cases h : decide (reportDay ≤ decisionDay)
    · rw [h] at h2; exact Bool.noConfusion h2
    · rw [h] at h2; exact of_decide_eq_true h2
  have hsum : decisionDay ≤ foundDay + 14 :=
    Nat.le_trans hd (Nat.add_le_add_right hr 7)
  exact ⟨hsum, withinDays_last_day 7 foundDay, withinDays_day_after 7 foundDay,
         rfl, rfl, rfl, rfl, withinMonths_last_month 3 m⟩

def antS16ArbitrationAppealText : StatutoryText :=
  { act := "Antiquities Act, 1975 (Act VII of 1976)"
    citation := "Section 16(2)(e)"
    pdfFile := antiquitiesPdf
    pdfPage := 9
    verbatim := "(e) an appeal shall lie to the High Court against any award of an arbitrator except in case where the amount thereof does not exceed an amount prescribed in this behalf by rules ; and" }

def antS17S19PenaltiesText : StatutoryText :=
  { act := "Antiquities Act, 1975 (Act VII of 1976)"
    citation := "Section 17(4) and Section 19(2)"
    pdfFile := antiquitiesPdf
    pdfPage := 10
    verbatim := "(4) Whoever contravenes the provisions of sub-section (3) shall be punishable with imprisonment for a term which may extend to three months, or with fine, or with both. | (2) Whoever contravenes the provisions of sub-section (1) shall be punishable with rigorous imprisonment, for a, term which may extend to three years, or with fine, or with both." }

def antS20S22S23S24Text : StatutoryText :=
  { act := "Antiquities Act, 1975 (Act VII of 1976)"
    citation := "Sections 20(2), 22, 23(2), and 24(1)–(2)"
    pdfFile := antiquitiesPdf
    pdfPage := 11
    verbatim := "(2) Whoever contravenes the provisions of sub-section (1) shall be punishable with rigorous imprisonment for a term which may extend to one year, or with fine, or with both. | no development plan or scheme or new construction on, or within a distance of two hundred feet of, a protected immovable antiquity shall be undertaken or executed except with the approval of the Director-General. | (2) Whoever contravenes the provision of sub-section (1) shall be punishable with rigorous imprisonment for a term which may extend to one year, or with fine which may extend to ten thousand rupees, or with both. | punishable with imprisonment for a term which may extend to six months or with fire, or with both. (2) The Court trying an offence under sub-section (1) may direct that anything the making or forging of which has constituted such offence shall stand forfeited to the Federal Government." }

def antS25S26S27Text : StatutoryText :=
  { act := "Antiquities Act, 1975 (Act VII of 1976)"
    citation := "Sections 25(5)–(6), 26(2), and 27(2)"
    pdfFile := antiquitiesPdf
    pdfPage := 12
    verbatim := "(5) Whoever contravenes the provisions of this section shall be punishable with rigorous imprisonment for a term which may extend to three years, or with fine, or with both. (6) The Court trying an offence under sub-section (5) may direct that any antiquity in respect of which the offence has been committed shall stand forfeited to the Federal Government. | (2) All antiquities the export of which is prohibited under sub-section (1) shall be deemed to be goods of which the export has been prohibited under section 16 of the Customs Act, 1969 (IV of 1969), and all the provisions of that Act shall have effect accordingly, except that the antiquity in respect of which the provisions of that Act have been contravened shall be confiscated where confiscation is authorised under that Act. | (2) Whoever contravenes the provisions of a notification under sub-section (1) shall be punishable with rigorous imprisonment for a term which may extend to three year, or with fine, or with both." }

def antS28S29Text : StatutoryText :=
  { act := "Antiquities Act, 1975 (Act VII of 1976)"
    citation := "Sections 28(3) and 29(4)–(5)"
    pdfFile := antiquitiesPdf
    pdfPage := 13
    verbatim := "(3) Whoever contravenes the provisions of sub-section (1) shall be punishable with imprisonment for a term which may extend to one year, or with fine, or with both. | (4) Whoever contravenes the provisions of sub-section (1) shall be punishable with imprisonment for a term which may extend to three years, or with fine, or with both. (5) The Court trying an offence under sub-section (4) may direct that any object found in the course of an excavation, exploration, unearthing or digging constituting such offence shall stand forfeited to the Federal Government." }

def antS32S33S34S37Text : StatutoryText :=
  { act := "Antiquities Act, 1975 (Act VII of 1976)"
    citation := "Sections 32, 33, 34(1), and 37(3)"
    pdfFile := antiquitiesPdf
    pdfPage := 14
    verbatim := "32. Penalty. A contravention of any provision of this Act or the rules shall, where no punishment has been specifically provided, be punishable with rigorous imprisonment for a term which may extend to six months, or with fine which may extend to five thousand rupees, or with both. 33. Jurisdiction to try offence.-No Court inferior to that of a Magistrate of the first class shall take cognizance of or try an offence punishable under this Act. 34. Power to arrest without warrant.-(1) The Director-General or any officer duly empowered by him in this behalf may arrest without warrant any person against whom reasonable ground to believe that he has committed an offence under sections 5A, 19, 25, 26, 27 or 29. | (3) Rules made under this section may provide that the contravention of any of the provisions thereof or of any condition of a licence granted under this Act shall be punishable with fine which may extend to two hundred thousand rupees." }

/-- s. 22: protected immovable antiquity development/construction buffer (`≤ 200 feet`). -/
def antProximityBufferFeet : Nat := 200

def antConstructionNeedsDgApproval (distanceFeet : Nat) : Bool :=
  decide (distanceFeet ≤ antProximityBufferFeet)

/-- All 12 standalone penal clauses printed directly in the Antiquities Act, 1975.
Notes:
- s. 24(1) in this official Pakistan Code PDF literally prints `"or with fire"` (a typographical /
  OCR error for `"or with fine"`), formalized as `.orBoth` (imprisonment or fine or both) while
  preserving `"with fire"` verbatim in `antS20S22S23S24Text`.
- s. 26(2) unlicensed export delegates punishment to s. 16 of the Customs Act, 1969 and mandates
  confiscation (`"shall be confiscated where confiscation is authorised under that Act"`).
- s. 9(4) separately mandates statutory forfeiture to the Federal Government for void sales in
  contravention of pre-emption notice under s. 9(3). -/
inductive AntiquityOffence where
  | s5A_failureToReportOrHandOver
  | s17_placeOfWorshipDesecration
  | s19_destructionOrDamage
  | s20_unauthorisedRepairOrAlteration
  | s23_advertisementsOrCables
  | s24_counterfeitingOrForgery
  | s25_unlicensedDealing
  | s27_internalTraffic
  | s28_miningOrQuarrying
  | s29_unlicensedExcavation
  | s32_residualContravention
  | s37_3_rulesOrLicenceCondition
  deriving DecidableEq, Repr

def antiquityPenalty : AntiquityOffence → Penalty
  | .s5A_failureToReportOrHandOver =>
      { maxMonths := years 3, fineCap := none, mode := .orBoth, forfeiture := .mandatory }
  | .s17_placeOfWorshipDesecration =>
      { maxMonths := 3, fineCap := none, mode := .orBoth }
  | .s19_destructionOrDamage =>
      { maxMonths := years 3, imprisonmentKind := .rigorous, fineCap := none, mode := .orBoth }
  | .s20_unauthorisedRepairOrAlteration =>
      { maxMonths := years 1, imprisonmentKind := .rigorous, fineCap := none, mode := .orBoth }
  | .s23_advertisementsOrCables =>
      { maxMonths := years 1, imprisonmentKind := .rigorous,
        fineCap := some 10_000, mode := .orBoth }
  | .s24_counterfeitingOrForgery =>
      { maxMonths := 6, fineCap := none, mode := .orBoth, forfeiture := .discretionary }
  | .s25_unlicensedDealing | .s27_internalTraffic =>
      { maxMonths := years 3, imprisonmentKind := .rigorous,
        fineCap := none, mode := .orBoth, forfeiture := .discretionary }
  | .s28_miningOrQuarrying =>
      { maxMonths := years 1, fineCap := none, mode := .orBoth }
  | .s29_unlicensedExcavation =>
      { maxMonths := years 3, fineCap := none, mode := .orBoth, forfeiture := .discretionary }
  | .s32_residualContravention =>
      { maxMonths := 6, imprisonmentKind := .rigorous, fineCap := some 5_000, mode := .orBoth }
  | .s37_3_rulesOrLicenceCondition =>
      { maxMonths := 0, imprisonmentKind := .none, fineCap := some 200_000, mode := .fineOnly }

/-- Complete offence classifier for s. 34(1) warrantless arrest — includes `.exportS26`
(unlicensed export under s. 26, whose penalty & mandatory confiscation are delegated to the
Customs Act, 1969) alongside all 12 in-Act printed penalty clauses. -/
inductive AntiquityArrestOffence where
  | inAct (o : AntiquityOffence)
  | exportS26
  deriving DecidableEq, Repr

/-- s. 34(1): warrantless arrest power by Director-General / empowered officer covers all **6**
enumerated statutory sections: `{5A, 19, 25, 26, 27, 29}` (including `.exportS26`). -/
def antiquityWarrantlessArrest : AntiquityArrestOffence → Bool
  | .inAct .s5A_failureToReportOrHandOver
  | .inAct .s19_destructionOrDamage
  | .inAct .s25_unlicensedDealing
  | .exportS26
  | .inAct .s27_internalTraffic
  | .inAct .s29_unlicensedExcavation => true
  | _ => false

/-- Complete list of all 13 `AntiquityArrestOffence` constructors for exhaustive s. 34(1) counting. -/
def allAntiquityArrestOffences : List AntiquityArrestOffence :=
  [.inAct .s5A_failureToReportOrHandOver,
   .inAct .s17_placeOfWorshipDesecration,
   .inAct .s19_destructionOrDamage,
   .inAct .s20_unauthorisedRepairOrAlteration,
   .inAct .s23_advertisementsOrCables,
   .inAct .s24_counterfeitingOrForgery,
   .inAct .s25_unlicensedDealing,
   .exportS26,
   .inAct .s27_internalTraffic,
   .inAct .s28_miningOrQuarrying,
   .inAct .s29_unlicensedExcavation,
   .inAct .s32_residualContravention,
   .inAct .s37_3_rulesOrLicenceCondition]

/-- **Antiquities Act buffer, warrantless-arrest scope, forfeiture scope & rules inversion:**
1. Construction at 200 ft requires DG approval; 201 ft lies outside the s. 22 buffer.
2. Among the 12 locally printed in-Act criminal penalty clauses (`AntiquityOffence`), s. 5A(4)
   is uniquely mandatory court-directed forfeiture (while ss. 24, 25, 27, 29 are discretionary);
   outside those in-Act penalty bands, the Act also mandates forfeiture of void pre-emption
   sales (s. 9(4)) and mandatory confiscation of illegally exported antiquities where authorised
   under the Customs Act, 1969 (s. 26(2)).
3. s. 34(1) warrantless arrest covers exactly 6 sections `{5A, 19, 25, 26, 27, 29}` — including
   `.exportS26`!
4. **Subordinate-legislation inversion (s. 37(3) vs. s. 32 & s. 23(2)):** after Act 21 of 1992,
   subordinate rules under s. 37(3) may impose a fine up to Rs. 200,000 — **40×** the Act's own
   residual fine cap in s. 32 (Rs. 5,000) and **20×** the advertisement cap in s. 23(2) (Rs. 10,000)! -/
theorem antiquity_buffer_arrest_and_rules_inversion :
    antConstructionNeedsDgApproval 200 = true ∧
    antConstructionNeedsDgApproval 201 = false ∧
    (∀ o : AntiquityOffence,
      (antiquityPenalty o).forfeiture = .mandatory ↔ o = .s5A_failureToReportOrHandOver) ∧
    (antiquityPenalty .s5A_failureToReportOrHandOver).imprisonmentKind = .unspecified ∧
    (antiquityPenalty .s19_destructionOrDamage).maxMonths = 36 ∧
    (antiquityPenalty .s19_destructionOrDamage).imprisonmentKind = .rigorous ∧
    (antiquityPenalty .s19_destructionOrDamage).forfeiture = .notPrinted ∧
    (antiquityPenalty .s29_unlicensedExcavation).maxMonths = 36 ∧
    antiquityWarrantlessArrest .exportS26 = true ∧
    antiquityWarrantlessArrest (.inAct .s29_unlicensedExcavation) = true ∧
    antiquityWarrantlessArrest (.inAct .s24_counterfeitingOrForgery) = false ∧
    (allAntiquityArrestOffences.filter antiquityWarrantlessArrest).length = 6 ∧
    (antiquityPenalty .s32_residualContravention).fineCap = some 5_000 ∧
    (antiquityPenalty .s23_advertisementsOrCables).fineCap = some 10_000 ∧
    (antiquityPenalty .s37_3_rulesOrLicenceCondition).fineCap = some 200_000 ∧
    5_000 * 40 = 200_000 ∧
    10_000 * 20 = 200_000 := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro o
  cases o with
  | s5A_failureToReportOrHandOver => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | s17_placeOfWorshipDesecration | s19_destructionOrDamage
  | s20_unauthorisedRepairOrAlteration | s23_advertisementsOrCables
  | s24_counterfeitingOrForgery | s25_unlicensedDealing | s27_internalTraffic
  | s28_miningOrQuarrying | s29_unlicensedExcavation | s32_residualContravention
  | s37_3_rulesOrLicenceCondition =>
      exact ⟨fun h => ForfeitureKind.noConfusion h, fun h => AntiquityOffence.noConfusion h⟩


/-! ## 11. Cross-Statute Comparative Synthesis -/

/-- The ten Pakistani statutes formalized in this module (nine federal enactments plus the
West Pakistan Maintenance of Public Order Ordinance, 1960, a West Pakistan provincial ordinance
by origin continued in force in ICT and the Provinces). -/
inductive TenStatute where
  | fairTrial2013
  | gasTheft2016
  | ipo2012
  | registeredDesigns2000
  | preventionOfSmuggling1977
  | westPakistanMpo1960
  | pressRegistration2002
  | federalEmployeesBenevolent1969
  | petroleum1934
  | antiquities1975
  deriving DecidableEq, Repr

/-- Primary **day-denominated** statutory appeal / representation filing deadline printed in the
statute itself (`none` where no day-denominated appeal/representation clock is printed in-Act:
- `registeredDesigns2000` prints High Court appeals under ss. 5(6) & 10(2) with no in-Act clock;
- `federalEmployeesBenevolent1969` prints no statutory appeal clock;
- `antiquities1975` prints a **3-month** written representation clock under s. 11(1) and a High
  Court arbitration-award appeal right under s. 16(2)(e) with no in-Act day deadline). -/
def primaryAppealClockDays : TenStatute → Option Nat
  | .fairTrial2013                  => some iftaMisuseRepresentationDays
  | .gasTheft2016                   => some gasAppealDays
  | .ipo2012                        => some ipoTribunalAppealDays
  | .registeredDesigns2000          => none
  | .preventionOfSmuggling1977      => some posaCh4AppealDays
  | .westPakistanMpo1960            => some mpoS7RepresentationDays
  | .pressRegistration2002          => some pressAppealFileDays
  | .federalEmployeesBenevolent1969 => none
  | .petroleum1934                  => some petConfiscationAppealDays
  | .antiquities1975                => none

/-- Lowest judicial trial / special-jurisdiction forum expressly printed in the statute.
Note: `magistrateFirstClass` in Press Ord. s. 36 and Antiquities Act s. 33 is a statutory
*minimum floor* (`"No Court inferior to that of a Magistrate of the first class"`), not an
exclusive bar against higher courts; `specialJudge` in POSA 1977 ss. 44–45 is a Sessions-Judge-
qualified Special Judge appointed by the Federal Government. -/
inductive CriminalTrialForum where
  | magistrateFirstClass
  | courtOfSessions
  | specialJudge
  | gasUtilityCourt
  | ipTribunal
  deriving DecidableEq, Repr

def printedCriminalForum : TenStatute → Option CriminalTrialForum
  | .gasTheft2016              => some .gasUtilityCourt
  | .ipo2012                   => some .ipTribunal
  | .preventionOfSmuggling1977 => some .specialJudge
  | .pressRegistration2002     => some .magistrateFirstClass
  | .petroleum1934             => some .courtOfSessions
  | .antiquities1975           => some .magistrateFirstClass
  | _                          => none

/-- **Cross-statute synthesis (every claim verified directly in the theorem):**
1. Six of the ten statutes converge on an exact **30-day** day-denominated primary appeal or
   representation clock (IFTA s. 29(3), Gas Theft s. 13(1), IPO s. 19 [nominal], POSA ss. 29(1)
   & 43(1) [nominal under Limitation Act 1908], Press Ord. s. 20(1), Petroleum ss. 23(3B) &
   24(2)), whereas the Registered Designs Ordinance, 2000 prints no in-Act appeal clock and the
   Antiquities Act, 1975 prints a 3-month representation clock (s. 11(1)) plus an untimed High
   Court arbitration-award appeal (s. 16(2)(e)).
2. **Forum vs. gravity inversion:** the Petroleum Act, 1934 (as amended through 2025) prints
   **zero imprisonment** across all s. 23 rupee-penalty offences (alongside fines up to Rs. 100M,
   mandatory licence cancellation under s. 23(3C), and mandatory smuggling-conveyance
   confiscation under s. 23(3D)), yet vests trial jurisdiction in the **Court of Sessions**
   (s. 25); by contrast, the Antiquities Act, 1975 sets a **Magistrate of the First Class** as
   its minimum trial court floor (s. 33) even for 3-year offences — specifically s. 5A(4)
   (`≤ 3 years` unspecified imprisonment + mandatory forfeiture) and s. 19(2) (`≤ 3 years`
   rigorous imprisonment, no printed forfeiture). POSA 1977 expressly establishes a **Special
   Judge** forum (ss. 44–45).
3. **Preventive detention divergence:** POSA 1977 (post-1973) tracks Constitution Art. 10's
   3-judge Board, 15-day grounds clock, and repeated 3-month review cycles (while invoking
   Art. 10(7)'s anti-national carve-out), whereas the pre-1973 West Pakistan MPO 1960 PDF
   diverges on ALL FOUR quantitative guardrails: Board size (`2` vs. `3`), extension cycle
   (`6` vs. `3` months), grounds ceiling (`none` vs. `some 15` days), and 24-month public-order
   aggregate ceiling (`none` vs. `some 8` months). -/
theorem cross_statute_synthesis :
    primaryAppealClockDays .fairTrial2013 = some 30 ∧
    primaryAppealClockDays .gasTheft2016 = some 30 ∧
    primaryAppealClockDays .ipo2012 = some 30 ∧
    primaryAppealClockDays .preventionOfSmuggling1977 = some 30 ∧
    primaryAppealClockDays .pressRegistration2002 = some 30 ∧
    primaryAppealClockDays .petroleum1934 = some 30 ∧
    primaryAppealClockDays .registeredDesigns2000 = none ∧
    primaryAppealClockDays .antiquities1975 = none ∧
    antProtectionReprMonths = 3 ∧
    printedCriminalForum .preventionOfSmuggling1977 = some .specialJudge ∧
    printedCriminalForum .petroleum1934 = some .courtOfSessions ∧
    (∀ o : PetroleumRupeeOffence, (petroleumRupeePenalty o).hasImprisonment = false) ∧
    petMandatoryLicenceCancellation .s23_3C_smuggledPetroleumLicensedFacility = true ∧
    petS23Sub3DConveyanceConfiscation = .mandatory ∧
    printedCriminalForum .antiquities1975 = some .magistrateFirstClass ∧
    (antiquityPenalty .s5A_failureToReportOrHandOver).maxMonths = 36 ∧
    (antiquityPenalty .s5A_failureToReportOrHandOver).imprisonmentKind = .unspecified ∧
    (antiquityPenalty .s5A_failureToReportOrHandOver).forfeiture = .mandatory ∧
    (antiquityPenalty .s19_destructionOrDamage).maxMonths = 36 ∧
    (antiquityPenalty .s19_destructionOrDamage).imprisonmentKind = .rigorous ∧
    (antiquityPenalty .s19_destructionOrDamage).forfeiture = .notPrinted ∧
    posaReviewBoardMembers = constArt10PublicOrderGuardrails.boardTotalMembers ∧
    posaDetentionReviewMonths = constArt10PublicOrderGuardrails.extensionCycleMonths ∧
    some posaGroundsMaxDays = constArt10PublicOrderGuardrails.groundsMaxDays ∧
    mpoPrintedGuardrails.boardTotalMembers ≠ constArt10PublicOrderGuardrails.boardTotalMembers ∧
    mpoPrintedGuardrails.extensionCycleMonths ≠ constArt10PublicOrderGuardrails.extensionCycleMonths ∧
    mpoPrintedGuardrails.groundsMaxDays ≠ constArt10PublicOrderGuardrails.groundsMaxDays ∧
    mpoPrintedGuardrails.publicOrderCapIn24Mo ≠ constArt10PublicOrderGuardrails.publicOrderCapIn24Mo := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro o
  cases o <;> rfl

end Statutes.SurveillanceEnergyIPAndPublicOrder
