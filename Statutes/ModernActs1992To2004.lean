import Statutes.Source

/-!
# Modern Federal Statutes (1992–2004): Governance, Clocks, Transfers, and Offences

Formalizes exact statutory rules, governance compositions, quorums, terms, procedural,
transfer, and licensing clocks, and criminal offence/penalty bands across **14 modern
federal statutes (1993–2004)** directly from the official primary-source PDFs in
`src-data/pdfs/`:

1. **Injured Persons (Medical Aid) Act, 2004 (XII of 2004)** — whole-of-Pakistan extent;
   notified hospital / rural health centre eligibility (`s. 7`); priority treatment over
   medico-legal formalities and absolute bar on taking an injured person to a police station
   before treatment (`ss. 3, 8`); written-permission + investigation-necessity gate for
   police entry (`s. 4`); emergency consent dispensation (`s. 5`) and stabilization /
   records / escort conditions for shifting (`s. 6`); Good Samaritan 3-day NIC clock and
   non-absolution proviso (`s. 9`); penalty band (`≤ 24` months or fine `≥ Rs. 10,000` or
   both, no express ceiling — PPC s. 63 non-excessiveness applies), mandatory **half-fine**
   victim compensation split, PMDC deregistration (`s. 11`), written-complaint cognizance,
   and 30-day authorized-officer notification clock (`s. 12`).
2. **Karachi Port Security Force Ordinance, 2002 (LXXXIV of 2002)** — Karachi Port limits
   extent (`s. 1(2)`, First Schedule); total labour-law exclusion (`s. 7`); **BS-16**
   minimum rank floor for warrantless arrest (`s. 8(1)(f), (h)`); four special offence bands
   (`ss. 9–12`) plus equal abetment punishment (`s. 13`) and mandatory forfeiture to the
   Chairman (`s. 12`); cognizability and Fourth Schedule MFC jurisdiction (`ss. 14–15`);
   30-day Port Magistrate trial conclusion clock (`s. 14(2)(b)`); 3-week (21-day) eviction
   notice clock (`s. 14(3)`); and Second Schedule Recruiting Roll discharge eligibility
   (3-month waiting period, active-duty bar, and exact `1/10` unit-vacancy ceiling).
3. **Cotton Standardization Ordinance, 2002 (LXIV of 2002, amended by Act II of 2009)** —
   standard lint-cotton bale net weight (`170 kg ± 3%` = `164.9–175.1 kg` at `8.5%`
   moisture, `s. 2(b)`); Board of Directors composition (`20–23` members including 2009
   Ministry of Textile Industry insertion/Chairmanship) and 2-year grower terms (`s. 5`);
   meeting interval ceiling (`≤ 6` months), annual floor (`≥ 2`/year), 7-member / 15-day
   requisition clock, 7-member quorum, Chairman's casting vote (`s. 6`), non-voting invitees
   (`s. 7`), and 5-member Executive Committee (`2` public + `1` private + Vice-Chairman +
   Director, `s. 8`).
4. **Transfer of Offenders Ordinance, 2002 (XXXVII of 2002)** — five cumulative transfer
   conditions including dual-citizenship tolerance and strict `> 6` months remaining-term
   (or unspecified-period) rule (`s. 6`); written-language-information warrant precondition
   and same-day IGP warrant service (`s. 7`); post-warrant consent irrevocability together
   with the **`s. 8` ("final and revocable")** and **`s. 9(1)` (citing s. 4 instead of
   s. 5(2))** statutory drafting anomalies; pre-transfer remission and Article 45 pardon
   preservation (`s. 12`); and total bar on Pakistani appeal or revision (`s. 13`).
5. **National Judicial (Policy Making) Committee Ordinance, 2002 (LXXI of 2002, amended by
   Act III of 2014)** — Committee composition (`2 + numHighCourts`, yielding `7` with 5 High
   Courts under `s. 3` as amended by Act III of 2014, s. 2, which prints `[* *]` before
   `"High Courts"`); sub-committee `≥ 1` member floor (`s. 6`); LJCP funding and
   Secretariat (`ss. 5, 8`); and annual reporting to the President (`s. 7`).
6. **Private Security Companies Ordinance, 2001 (VI of 2001)** — ICT-only extent and
   exemptions (`ss. 1(2), 3, 20–21`); mandatory licence bars and 30-day appeal to Secretary
   Interior (`ss. 6(4), 7`); revocation `≥ 30`-day show-cause notice and 30-day appeal from
   receipt (`s. 10(2), (4)`); guard disqualification and written NOC gate (`s. 12(2)–(3)`);
   warrant/written-authorization + Inspector / female-police-officer / BPS-16 search &
   enquiry safeguards (`s. 15(1)–(4)`); and three criminal penalty bands (`s. 9` with 1-year
   default imprisonment exceeding PPC s. 65's 1/4 cap, `s. 14(2)` conjunctive
   ID-impersonation band, `s. 15(5)` obstruction band) with enhanced MFC sentencing power
   (`s. 17`).
7. **Foreign Currency Accounts (Protection) Ordinance, 2001 (L of 2001)** — strict
   post-28-May-1998 opening cut-off (`s. 2(c)`); protection of 8 account operations
   (unqualified hold/operate plus 6 lawful disposition operations, `s. 3`); and override of
   FERA 1947 / Customs Act 1969 / ITO 1979 cumulative with Protection of Economic Reforms
   Act, 1992 (`s. 5`).
8. **Protection of Communal Properties of Minorities Ordinance, 2001 (Ord. No. V of 2002)**
   — short-title year (`2001`) vs promulgation year (`2002`) anomaly; Federal NOC ban (on
   NCM recommendation) with approved minority Housing Scheme and Evacuee Trust Pool
   carve-outs (`ss. 3–4`); and conjunctive penalty (`≤ 7` years + fine `≥ Rs. 100,000`,
   no express ceiling) plus civil nullity (`s. 5`).
9. **Non-Performing Assets and Rehabilitation of Industrial Undertakings (Legal Proceedings)
   Ordinance, 2000 (LVIII of 2000)** — NPA thresholds (`> 365` days arrears AND
   `> Rs. 30,000,000` obligation, subject to gazette alteration, `s. 2(1)(g)`); HC Bench
   floor (`≥ 1`) and 90-day trial clock (`ss. 4(3), 7`); execution cash-satisfaction (`30`
   days), sealed-tender notice (`≥ 30` days), proceeds accounting (`15` days), and
   winding-up sale-advertisement / sale (`30` days) clocks (`ss. 10–11`); deficiency/surplus
   and syndicated inter-creditor payout (`ss. 12–13`); dynamic-value & general offences,
   cheque defence, and bailable/non-cognizable/compoundable status (`s. 14`); 2-year /
   18-of-24-month non-functioning closure rule (`s. 17`); and two-tier appeals (`30`-day
   Larger Bench `≥ 2` Judges, stay-deposit / installment-default formula, `90`-day decision,
   interlocutory bar, and `30`-day Supreme Court appeal, `s. 18`).
10. **Marriage Functions (Prohibition of Ostentatious Displays and Wasteful Expenses)
    Ordinance, 2000 (II of 2000, amended by Act IV of 2006)** — ostentatious display ban
    with ordinary-lighting exception (`s. 3`); 2006 one-dish rule and house-meal exception
    (`s. 4`) together with the **unamended `s. 5` venue/caterer clash**; simple-only
    imprisonment (`≤ 1` month) / `Rs. 100,000–500,000` fine band (`s. 6`); and
    non-cognizable written-complaint / enhanced MFC jurisdiction (`s. 7`).
11. **Export Development Fund Act, 1999 (VI of 1999, amended by Finance Act 2022 & Act XI
    of 2026)** — non-lapsable fund & April 30 annual estimates deadline (`s. 3`); 16-member
    baseline Board (`10` private + `6` public, BPS-21 nominee floor, SME & non-overlap
    provisos, private Chairmanship/presiding, and strict private-sector majority invariant
    under additional appointments, `s. 5`); quorum (`4`), `≥ 7`-day notice (emergent
    carve-out), `≥ 2` meetings/FY (1 July–30 June), majority of members present with casting
    vote, and circulation dual-approval (`s. 8`); and annual report window (after 30 June
    and strictly before 31 December) with National Assembly laying (`s. 20`).
12. **Pakistan Fish Inspection and Quality Control Act, 1997 (XXXV of 1997)** — 3-member
    Inspection Committee (`s. 5(1)`), registration/certificate/contagious-disease gates &
    warrantless arrest (`ss. 3, 4, 6(2), 8, 12(3)`), `s. 4(2)` copy-paste anomaly; 4-tier
    escalating conviction ladder (`Rs. 50k / 100k / 200k` fine-only; 4th+ `≤ 1` year **or**
    `≤ Rs. 300k` exclusively without "or with both", `s. 12`); written-complaint cognizance
    (`s. 11`); and 30-day Federal Government revision clock (`s. 15`).
13. **National Fund for Cultural Heritage Act, 1994 (VIII of 1994, amended by Ord. LXXXVII
    of 2002)** — non-lapsable fund (`s. 5(2)`) and tax-exemption override (`s. 7`);
    15-member Board (`5` ex-officio + `10` private, exact `2/3` private share), 3-year
    default term with Federal override & re-appointment eligibility, and vacancy-savings
    clause (`s. 6`).
14. **National Archives Act, 1993 (VI of 1993, amended by Act XXIX of 2026)** — Advisory
    Board (`4–17` members with mandatory 2 MPs, `s. 4(1)`) and 4-member Destruction
    Committee (`s. 7(2)`); strict `> 5`-year non-current record transfer rule (`s. 5`) and
    surrender dual provisos (`s. 6`); 20-year public access rule (`s. 8(1)`) together with
    the literal **`s. 8(1)` national-security proviso deadline inversion ("within twenty
    years", guaranteeing unexempted release by year 20 vs. ordinary records after 20
    years)**; and `≤ 3`-month / unexpressed-ceiling fine penalty (`s. 9`) with
    written-complaint cognizance (`s. 10`).

Conventions. Every timeliness predicate enforces chronological order (`trigger ≤ action`)
and stays in the statute's own unit without calendar conversion. Base statutory appeal and
revision clocks are formalized from the Act/Ordinance itself; external Limitation Act, 1908
overlays (ss. 4, 5, 12, 29(2)) are noted where relevant and not imported unless enacted.
Where a statute fixes no express upper rupee ceiling on a fine, PPC s. 63 non-excessiveness
governs via General Clauses Act, 1897 s. 25. Every formalized rule sits immediately beneath
its verbatim `StatutoryText`, and every public theorem is kernel-checked with zero axioms.
-/

namespace Statutes.ModernActs1992To2004

private def ipPdf : String :=
  "pdfs/administrator5685f6fb8e684afa7ddb8d906f3dea94-47874066159c.pdf"

private def kpsfPdf : String :=
  "pdfs/administrator99323b24414042ba1fad2619af9fec4f-c47d804aa0f5.pdf"

private def cottonPdf : String :=
  "pdfs/administratorf8fbfffb15da92c4dd1282606586985e-c4e9b071a411.pdf"

private def transferPdf : String :=
  "pdfs/administrator0daaa131d570092a61ee8a44b69fa8e7-f45a4a5219ce.pdf"

private def njpmcPdf : String :=
  "pdfs/administrator1add8207d5de52b637c91e729f4f98e8-c286851fa245.pdf"

private def pscPdf : String :=
  "pdfs/administratorafc4418d23915a0f096218584e031127-bf35acb4bcee.pdf"

private def fcaPdf : String :=
  "pdfs/administratora75de95f515a09d4de8eb9d31ab5af0d-09cef71e53f2.pdf"

private def cpmPdf : String :=
  "pdfs/administratorec3ee90d7c8aef5ea43c2de8369e71a3-5d89dcb721bd.pdf"

private def npaPdf : String :=
  "pdfs/administrator03c531e7f7d81cd4c6261f24b42be93a-b30ee4255537.pdf"

private def mfPdf : String :=
  "pdfs/administrator15e53c2db484572b555fac3ad9b24893-e977c35fbbe0.pdf"

private def edfPdf : String :=
  "pdfs/administrator0d44c47240a49b15178c9dc939f490bf-7d75636a088c.pdf"

private def fishPdf : String :=
  "pdfs/administratorc8803548fbfe346d380935fb63ac2cd0-8395b79b8f1a.pdf"

private def nfchPdf : String :=
  "pdfs/administrator137760b6514f08227cd187d4660d6da5-c9511e12376e.pdf"

private def archPdf : String :=
  "pdfs/administratordfd455a3106327ca3f1c51b7d86c4840-c4cbf58a85a8.pdf"

/-! ## 0. Shared Zero-Axiom Boolean, Clock, Date, Governance, and Penalty Primitives

Modelling infrastructure only; every statutory rule below sits directly beneath its own
verbatim `StatutoryText`. -/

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

private theorem z_and_true_right (a : Bool) : (a && true) = a := by
  cases a <;> rfl

private theorem z_or_true_right (a : Bool) : (a || true) = true := by
  cases a <;> rfl

private theorem z_or_false_right (a : Bool) : (a || false) = a := by
  cases a <;> rfl

private theorem z_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ b ih => exact Nat.le_trans ih (Nat.le_succ (a + b))

private theorem z_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

private theorem z_lt_of_add_lt_add_right {a b k : Nat} (h : a + k < b + k) : a < b := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Nat.lt_of_succ_lt_succ h)

private theorem z_div_go_mul_le (k : Nat) (hk : 0 < k) :
    ∀ f a (ha : a < f), k * Nat.div.go k hk f a ha ≤ a := by
  intro f
  induction f with
  | zero => intro a ha; exact absurd ha (Nat.not_lt_zero a)
  | succ f ih =>
    intro a ha
    have hsub : ∀ hka : k ≤ a, a - k < f := fun hka => by
      have hle : a ≤ f := Nat.le_of_succ_le_succ ha
      have h1 : a - k + 1 ≤ a - k + k := Nat.add_le_add_left hk (a - k)
      rw [z_sub_add_cancel hka] at h1
      exact Nat.le_trans h1 hle
    change k * (if h : k ≤ a then Nat.div.go k hk f (a - k) (hsub h) + 1 else 0) ≤ a
    by_cases hka : k ≤ a
    · rw [dif_pos hka, Nat.mul_succ]
      have h1 := ih (a - k) (hsub hka)
      have h2 := Nat.add_le_add_right h1 k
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
    have hsub : ∀ hka : k ≤ a, a - k < f := fun hka => by
      have hle : a ≤ f := Nat.le_of_succ_le_succ ha
      have h1 : a - k + 1 ≤ a - k + k := Nat.add_le_add_left hk (a - k)
      rw [z_sub_add_cancel hka] at h1
      exact Nat.le_trans h1 hle
    change a < k * ((if h : k ≤ a then Nat.div.go k hk f (a - k) (hsub h) + 1 else 0) + 1)
    by_cases hka : k ≤ a
    · rw [dif_pos hka, Nat.mul_succ]
      have h1 := ih (a - k) (hsub hka)
      have h2 := Nat.add_lt_add_right h1 k
      rw [z_sub_add_cancel hka] at h2
      exact h2
    · rw [dif_neg hka, Nat.zero_add, Nat.mul_one]
      exact Nat.lt_of_not_ge hka

private theorem z_lt_mul_div_succ {k : Nat} (hk : 0 < k) (a : Nat) :
    a < k * (a / k + 1) := by
  change a < k * (a.div k + 1)
  rw [Nat.div.eq_def a k, dif_pos hk]
  exact z_div_go_lt_mul_succ k hk (a + 1) a (Nat.lt_succ_self a)

/-- An action at `action` after a statutory trigger at `trigger` is timely under an
inclusive clock of `limit` units iff `trigger ≤ action ≤ trigger + limit`. The chronological
lower bound stops any pre-trigger act from testing as timely. -/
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

/-- **Timeliness monotonicity:** acting earlier (while still on or after `trigger`)
preserves timeliness. -/
theorem withinWindow_earlier {t a₁ a₂ limit : Nat} (ht : t ≤ a₁) (hle : a₁ ≤ a₂)
    (h : withinWindow t a₂ limit = true) : withinWindow t a₁ limit = true :=
  z_and_intro (decide_eq_true ht)
    (decide_eq_true (Nat.le_trans hle (of_decide_eq_true (z_and_right h))))

/-- **Minimum-waiting / minimum-notice gate:** an action at `action` satisfies a statutory
`"not less than minGap"` or `"after minGap"` requirement from `trigger` iff
`trigger + minGap ≤ action`. -/
def atLeastAfter (trigger action minGap : Nat) : Bool :=
  decide (trigger + minGap ≤ action)

/-- **Minimum-gap boundary:** `trigger + minGap` satisfies the minimum gap; for `minGap > 0`,
`trigger + (minGap - 1)` is too early. -/
theorem atLeastAfter_boundary (t minGap : Nat) (hpos : 0 < minGap) :
    atLeastAfter t (t + minGap) minGap = true ∧
    atLeastAfter t (t + (minGap - 1)) minGap = false := by
  refine ⟨decide_eq_true (Nat.le_refl (t + minGap)), ?_⟩
  apply decide_eq_false
  have h1 : minGap - 1 + 1 = minGap := z_sub_add_cancel hpos
  have hlt : t + (minGap - 1) < t + minGap := by
    rw [← h1, ← Nat.add_assoc]
    exact Nat.lt_succ_self (t + (minGap - 1))
  exact Nat.not_le_of_gt hlt

/-- **Minimum-gap monotonicity:** waiting longer preserves compliance. -/
theorem atLeastAfter_later {t a₁ a₂ minGap : Nat} (hle : a₁ ≤ a₂)
    (h : atLeastAfter t a₁ minGap = true) : atLeastAfter t a₂ minGap = true :=
  decide_eq_true (Nat.le_trans (of_decide_eq_true h) hle)

/-- A calendar date, ordered lexicographically by `(year, month, day)`. No cross-month
day-count arithmetic is attempted. -/
structure Date where
  year  : Nat
  month : Nat
  day   : Nat
  deriving DecidableEq, Repr

/-- `a` falls strictly before `b`. -/
def Date.strictlyBefore (a b : Date) : Bool :=
  decide (a.year < b.year) ||
    (decide (a.year = b.year) &&
      (decide (a.month < b.month) || (decide (a.month = b.month) && decide (a.day < b.day))))

/-- `a` falls on or before `b`. -/
def Date.onOrBefore (a b : Date) : Bool :=
  Date.strictlyBefore a b || decide (a = b)

/-- **Calendar ordering sanity** across adjacent days, months, and years. -/
theorem date_order_sanity :
    Date.strictlyBefore ⟨1998, 5, 28⟩ ⟨1998, 5, 28⟩ = false ∧
    Date.onOrBefore ⟨1998, 5, 28⟩ ⟨1998, 5, 28⟩ = true ∧
    Date.strictlyBefore ⟨1998, 5, 28⟩ ⟨1998, 5, 29⟩ = true ∧
    Date.strictlyBefore ⟨1998, 5, 29⟩ ⟨1998, 5, 28⟩ = false ∧
    Date.strictlyBefore ⟨1998, 5, 31⟩ ⟨1998, 6, 1⟩ = true ∧
    Date.strictlyBefore ⟨1998, 12, 31⟩ ⟨1999, 1, 1⟩ = true := by
  decide +kernel

/-- Strict majority test with positivity guard (`0 < total ∧ total < 2 * votes`). -/
def hasStrictMajority (votes total : Nat) : Bool :=
  decide (0 < total) && decide (total < 2 * votes)

/-- **Strict majority rejects a zero-member body and a 50/50 split.** -/
theorem hasStrictMajority_guard_and_tie (k : Nat) :
    hasStrictMajority k 0 = false ∧ hasStrictMajority k (2 * k) = false := by
  refine ⟨rfl, ?_⟩
  show (decide (0 < 2 * k) && decide (2 * k < 2 * k)) = false
  rw [decide_eq_false (Nat.lt_irrefl (2 * k)), z_and_false_right]

/-- Board resolution vote with Chairman's casting vote on equality of votes: passes iff
`forVotes > againstVotes`, or (`forVotes = againstVotes` and Chairman votes in favour). -/
def votePassesWithCasting (forVotes againstVotes : Nat) (chairVotesFor : Bool) : Bool :=
  decide (againstVotes < forVotes) || (decide (forVotes = againstVotes) && chairVotesFor)

/-- **Casting-vote decision rule:** strict majority wins regardless of Chair; exact tie
turns solely on the Chairman's casting vote. -/
theorem votePassesWithCasting_tie (n : Nat) :
    votePassesWithCasting n n true = true ∧
    votePassesWithCasting n n false = false ∧
    votePassesWithCasting (n + 1) n false = true ∧
    votePassesWithCasting n (n + 1) true = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (decide (n < n) || (decide (n = n) && true)) = true
    rw [decide_eq_false (Nat.lt_irrefl n), decide_eq_true rfl]; rfl
  · show (decide (n < n) || (decide (n = n) && false)) = false
    rw [decide_eq_false (Nat.lt_irrefl n), decide_eq_true rfl]; rfl
  · show (decide (n < n + 1) || (decide (n + 1 = n) && false)) = true
    rw [decide_eq_true (Nat.lt_succ_self n)]; rfl
  · show (decide (n + 1 < n) || (decide (n = n + 1) && true)) = false
    have h1 : ¬ (n + 1 < n) := Nat.not_lt_of_ge (Nat.le_succ n)
    have h2 : ¬ (n = n + 1) := fun h => by
      have hlt : n < n + 1 := Nat.lt_succ_self n
      rw [← h] at hlt
      exact Nat.lt_irrefl n hlt
    rw [decide_eq_false h1, decide_eq_false h2]; rfl

/-- Description of imprisonment imposed. -/
inductive ImprisonmentKind where
  | simple
  | rigorous
  deriving DecidableEq, Repr

/-- Description of imprisonment required or permitted by an offence section. -/
inductive RequiredImprisonmentKind where
  | eitherDescription
  | simpleOnly
  | rigorousOnly
  deriving DecidableEq, Repr

/-- How imprisonment and fine combine under an offence section.
* `both`: conjunctive (`imprisonment AND fine`).
* `eitherOrBoth`: disjunctive-inclusive (`imprisonment OR fine OR both`).
* `eitherOnly`: exclusive (`imprisonment OR fine`, without `"or with both"` — e.g. Pakistan
  Fish Inspection and Quality Control Act, 1997 s. 12(1)(iv)).
* `imprisonmentOnly`: no fine authorized.
* `fineOnly`: no imprisonment authorized. -/
inductive SentenceMode where
  | both
  | eitherOrBoth
  | eitherOnly
  | imprisonmentOnly
  | fineOnly
  deriving DecidableEq, Repr

/-- Statutory sentencing band (imprisonment in months; fine in rupees). `maxFineRs = none`
records that the statute expresses no numeric upper rupee ceiling (PPC s. 63 non-excessiveness
governs via General Clauses Act, 1897 s. 25). -/
structure SentenceBand where
  minTermMonths : Nat
  maxTermMonths : Nat
  minFineRs     : Nat
  maxFineRs     : Option Nat
  reqKind       : RequiredImprisonmentKind
  mode          : SentenceMode
  deriving DecidableEq, Repr

def kindAllowed (req : RequiredImprisonmentKind) (actual : ImprisonmentKind) : Bool :=
  match req with
  | .eitherDescription => true
  | .simpleOnly        => actual == .simple
  | .rigorousOnly      => actual == .rigorous

/-- Whether a positive whole-month imprisonment term `(termMonths, kind)` lies within `b`.
**Whole-month granularity note:** `SentenceBand` models imprisonment terms in whole months
(`0 < termMonths`), so a band with `minTermMonths := 0` and `maxTermMonths := 1` checks
whole-month terms (`1` month). Under Pakistani sentencing provisions phrased `"may extend
to ..."` (e.g., Private Security Companies Ordinance s. 14(2), Marriage Functions Ordinance
s. 6, and KPSF Ordinance s. 9), positive sub-month sentences (such as 15 days) are also
legally permitted and are finer than this whole-month representation. -/
def termWithinBand (b : SentenceBand) (termMonths : Nat) (kind : ImprisonmentKind) : Bool :=
  decide (0 < termMonths) && decide (b.minTermMonths ≤ termMonths) &&
    decide (termMonths ≤ b.maxTermMonths) && kindAllowed b.reqKind kind

def fineWithinBand (b : SentenceBand) (fineRs : Nat) : Bool :=
  decide (0 < fineRs) && decide (b.minFineRs ≤ fineRs) &&
    match b.maxFineRs with
    | none       => true
    | some maxRs => decide (fineRs ≤ maxRs)

/-- Whether a concrete sentence `(termMonths, kind, fineRs)` falls within `b`. A `0` entry
signifies that that component is omitted. -/
def sentenceWithinBand (b : SentenceBand) (termMonths : Nat) (kind : ImprisonmentKind)
    (fineRs : Nat) : Bool :=
  match b.mode with
  | .both =>
      termWithinBand b termMonths kind && fineWithinBand b fineRs
  | .eitherOrBoth =>
      (termWithinBand b termMonths kind && decide (fineRs = 0)) ||
      (decide (termMonths = 0) && fineWithinBand b fineRs) ||
      (termWithinBand b termMonths kind && fineWithinBand b fineRs)
  | .eitherOnly =>
      (termWithinBand b termMonths kind && decide (fineRs = 0)) ||
      (decide (termMonths = 0) && fineWithinBand b fineRs)
  | .imprisonmentOnly =>
      termWithinBand b termMonths kind && decide (fineRs = 0)
  | .fineOnly =>
      decide (termMonths = 0) && fineWithinBand b fineRs

/-- **Mode invariants:** a `fineOnly` band never admits positive imprisonment; a `both`
band rejects omitting either component; an `eitherOnly` band rejects combining positive
imprisonment with a positive fine. -/
theorem sentenceWithinBand_mode_guards (b : SentenceBand) (t f : Nat) (k : ImprisonmentKind)
    (ht : 0 < t) (hf : 0 < f) :
    (b.mode = .fineOnly → sentenceWithinBand b t k f = false) ∧
    (b.mode = .both → sentenceWithinBand b 0 k f = false ∧ sentenceWithinBand b t k 0 = false) ∧
    (b.mode = .eitherOnly → sentenceWithinBand b t k f = false) := by
  have ht0 : ¬ (t = 0) := fun h => Nat.lt_irrefl 0 (h ▸ ht)
  have hf0 : ¬ (f = 0) := fun h => Nat.lt_irrefl 0 (h ▸ hf)
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    dsimp only [sentenceWithinBand]
    rw [hm]
    show (decide (t = 0) && fineWithinBand b f) = false
    rw [decide_eq_false ht0]; rfl
  · intro hm
    refine ⟨?_, ?_⟩
    · dsimp only [sentenceWithinBand]
      rw [hm]
      show (termWithinBand b 0 k && fineWithinBand b f) = false
      dsimp only [termWithinBand]
      rfl
    · dsimp only [sentenceWithinBand]
      rw [hm]
      show (termWithinBand b t k && false) = false
      exact z_and_false_right _
  · intro hm
    dsimp only [sentenceWithinBand]
    rw [hm]
    show ((termWithinBand b t k && decide (f = 0)) ||
          (decide (t = 0) && fineWithinBand b f)) = false
    rw [decide_eq_false hf0, decide_eq_false ht0, z_and_false_right]; rfl

/-! ## 1. Injured Persons (Medical Aid) Act, 2004 (Act No. XII of 2004) -/

def ipShortTitleText : StatutoryText :=
  { act := "Injured Persons (Medical Aid) Act, 2004 (XII of 2004)"
    citation := "s. 1(1)-(3)"
    pdfFile := ipPdf
    pdfPage := 2
    verbatim := "1. Short title, extent and commencement.___ (1) This Act may be called the Injured Persons (Medical Aid) Act, 2004. | (2) It extends to the whole of Pakistan. | (3) It shall come into force at once." }

def ipHospitalNotifyText : StatutoryText :=
  { act := "Injured Persons (Medical Aid) Act, 2004 (XII of 2004)"
    citation := "s. 7 & proviso"
    pdfFile := ipPdf
    pdfPage := 3
    verbatim := "7. Hospitals to be notified. ___ The Government shall, by notification in the official Gazette, notify the Government hospitals having in-patient beds and also having facilities to deal with the emergencies to provide medical aid and treatment to the injured persons: Provided that in areas where above referred facility is not available, a rural health center established by a Government or a local government in that area having facility to deal with the emergencies, may be notified as hospital for the purposes of this Act." }

/-- Facility class considered for Gazette notification as a "hospital" under s. 7. -/
inductive IpFacilityKind where
  | governmentHospital
  | governmentOrLocalRHC
  | privateClinic
  deriving DecidableEq, Repr

/-- Section 7 & proviso: eligibility of a health facility for Gazette notification as a
"hospital" under the Act. A Government hospital needs in-patient beds AND emergency
facilities; a Government or local-government Rural Health Centre with emergency facilities
is eligible ONLY in areas where no such Government hospital facility is available. -/
def ipHospitalNotifiable (kind : IpFacilityKind) (hasInPatientBeds hasEmergencyFacility
    govtHospitalAvailableInArea : Bool) : Bool :=
  match kind with
  | .governmentHospital   => hasInPatientBeds && hasEmergencyFacility
  | .governmentOrLocalRHC => (!govtHospitalAvailableInArea) && hasEmergencyFacility
  | .privateClinic        => false

/-- **Hospital notification rules:** Government hospital requires both beds and emergency
facility; RHC fallback applies only where no qualifying Government hospital is available;
private clinics are not notifiable under s. 7. -/
theorem ipHospitalNotifiable_cases :
    ipHospitalNotifiable .governmentHospital true true true = true ∧
    ipHospitalNotifiable .governmentHospital true false true = false ∧
    ipHospitalNotifiable .governmentHospital false true true = false ∧
    ipHospitalNotifiable .governmentOrLocalRHC false true false = true ∧
    ipHospitalNotifiable .governmentOrLocalRHC false true true = false ∧
    ipHospitalNotifiable .governmentOrLocalRHC false false false = false ∧
    ipHospitalNotifiable .privateClinic true true false = false := by
  decide +kernel

def ipPriorityAndPoliceText : StatutoryText :=
  { act := "Injured Persons (Medical Aid) Act, 2004 (XII of 2004)"
    citation := "ss. 3, 4 & proviso"
    pdfFile := ipPdf
    pdfPage := 2
    verbatim := "3. Injured persons to be treated on priority basis.___ Where an injured person is brought to a hospital, he shall be provided medical aid without delay on priority basis over all other medico-legal formalities. | 4. Non-interference by the police.___ No police official or officer shall interrupt or interfere during the period an injured person is under treatment in a hospital except with the written permission of the Incharge of the hospital: Provided that such permission shall not be given unless it is necessary in connection with an investigation which may be carried out in the hospital so long as the injured person is under treatment." }

def ipPoliceStationBarText : StatutoryText :=
  { act := "Injured Persons (Medical Aid) Act, 2004 (XII of 2004)"
    citation := "s. 8(1)-(2)"
    pdfFile := ipPdf
    pdfPage := 3
    verbatim := "8. The injured person not to be taken to a police station.___ (1) Under no circumstances an injured person be taken to a police station before necessary medical aid and treatment is given. | (2) The police officer is bound to ensure that the injured person is treated in a hospital as provided in this Act before any medico-legal procedure is undertaken. The police officer shall not in any way influence the doctor or to give any opinion about the type and details of injury of the injured person." }

/-- Section 4 & proviso: police may enter/interfere while an injured person is under
hospital treatment ONLY with the written permission of the Incharge of the hospital, which
itself may only be granted when necessary for an investigation capable of being conducted
in the hospital during treatment. -/
def ipPoliceHospitalInterventionLawful (underTreatment writtenPermissionOfIncharge
    necessaryForInHospitalInvestigation : Bool) : Bool :=
  (!underTreatment) || (writtenPermissionOfIncharge && necessaryForInHospitalInvestigation)

/-- Section 8(1): taking an injured person to a police station is unconditionally prohibited
("under no circumstances") until necessary medical aid and treatment has been given. -/
def ipTakingToPoliceStationLawful (necessaryMedicalAidGiven : Bool) : Bool :=
  necessaryMedicalAidGiven

/-- **Police-restraint invariants:** during treatment, written permission alone without
investigative necessity is insufficient (and vice versa); before medical aid, taking an
injured person to a police station is never lawful. -/
theorem ipPoliceRestraints_sound :
    ipPoliceHospitalInterventionLawful true true true = true ∧
    ipPoliceHospitalInterventionLawful true true false = false ∧
    ipPoliceHospitalInterventionLawful true false true = false ∧
    ipTakingToPoliceStationLawful false = false ∧
    ipTakingToPoliceStationLawful true = true := by
  decide +kernel

def ipConsentAndShiftingText : StatutoryText :=
  { act := "Injured Persons (Medical Aid) Act, 2004 (XII of 2004)"
    citation := "ss. 5 & proviso, 6(1)-(2) & proviso"
    pdfFile := ipPdf
    pdfPage := 3
    verbatim := "5. Consent of relatives not required in certain cases.___ Where an injured person requires emergency treatment or operation, the doctor treating or operating the injured person need not wait for the consent of the relatives: Provided that if the relatives are present it would be preferable that such treatment or operation may be carried out with the consent of such relatives. | 6. Shifting of an injured person to another hospital.___(1) An injured person shall not be shifted from a hospital until he is stabilized or the requisite treatment is not available in such hospital and while shifting him to another hospital, the doctor concerned shall complete the relevant documents with regard to the clinical conditions of the patient and hand over such documents to the concerned doctor of the receiving hospital. | (2) The record referred to in sub-section (1) shall be maintained by the referring hospital as well as the receiving hospital and the Incharge of the hospital shall be responsible for ensuring that such record is kept in a safe custody where it cannot be tampered with: Provided that where necessary an injured person shall not be shifted unless he is accompanied by a doctor of the referring hospital." }

/-- Section 5: emergency treatment or operation may proceed without awaiting relatives'
consent (though obtaining consent is preferable if relatives are present). -/
def ipEmergencyTreatmentPermitted (emergencyRequired relativesConsentGiven : Bool) : Bool :=
  emergencyRequired || relativesConsentGiven

/-- Section 6(1)–(2) & proviso: shifting an injured person to another hospital is lawful
iff (a) the patient is stabilized OR requisite treatment is unavailable at the referring
hospital, (b) clinical condition documents are completed and handed to the receiving
doctor, and (c) where medically necessary, a doctor of the referring hospital accompanies
the patient. -/
def ipShiftingLawful (stabilized requisiteTreatmentAvailable clinicalDocsHandedOver
    doctorEscortNecessary accompaniedByReferringDoctor : Bool) : Bool :=
  (stabilized || (!requisiteTreatmentAvailable)) &&
    clinicalDocsHandedOver &&
    ((!doctorEscortNecessary) || accompaniedByReferringDoctor)

/-- **Consent and shifting boundaries:** emergency care proceeds even without relatives'
consent; shifting an unstabilized patient when requisite treatment IS available is barred,
as is shifting without clinical records or without a required doctor escort. -/
theorem ipConsentAndShifting_cases :
    ipEmergencyTreatmentPermitted true false = true ∧
    ipShiftingLawful false true true false false = false ∧
    ipShiftingLawful true true true false false = true ∧
    ipShiftingLawful false false true false false = true ∧
    ipShiftingLawful true true false false false = false ∧
    ipShiftingLawful true true true true false = false ∧
    ipShiftingLawful true true true true true = true := by
  decide +kernel

def ipHelperProtectionText : StatutoryText :=
  { act := "Injured Persons (Medical Aid) Act, 2004 (XII of 2004)"
    citation := "s. 9 & proviso"
    pdfFile := ipPdf
    pdfPage := 3
    verbatim := "9. The person bringing the injured person to hospital not to be harassed.___ The person who on humanitarian basis, in particular in traffic accident cases, brings an injured person to a hospital shall not be harassed and shall be shown due respect and acknowledged for helping the injured. He should be allowed to leave the hospital after taking down his name, address, telephone number and he shall provide a copy of his National Identity Card within three days; if the same is not immediately available with him or any other proof to the satisfaction of Incharge of the hospital: Provided that nothing herein contained shall absolve the person bringing an injured person to hospital from any liability under any law for the time being in force for causing injury to such person." }

/-- Section 9: 3-day clock for a Good Samaritan who did not have his NIC immediately
available to provide a copy of his NIC (or other proof satisfactory to the hospital
Incharge). -/
def ipHelperNicTimely (broughtDay nicProvidedDay : Nat) : Bool :=
  withinWindow broughtDay nicProvidedDay 3

/-- Section 9 proviso: bringing an injured person to hospital never absolves the helper of
liability under any other law for causing the injury. -/
def ipHelperAbsolvedOfCausingInjury : Bool := false

/-- **3-day NIC clock and non-absolution proviso.** -/
theorem ipHelper_clock_and_proviso (d : Nat) :
    ipHelperNicTimely d (d + 3) = true ∧
    ipHelperNicTimely d (d + 4) = false ∧
    (∀ a, a < d → ipHelperNicTimely d a = false) ∧
    ipHelperAbsolvedOfCausingInjury = false := by
  have hb := withinWindow_boundary d 3
  exact ⟨hb.1, hb.2, fun a ha => withinWindow_before_trigger ha, rfl⟩

def ipPenaltyText : StatutoryText :=
  { act := "Injured Persons (Medical Aid) Act, 2004 (XII of 2004)"
    citation := "s. 11 & provisos"
    pdfFile := ipPdf
    pdfPage := 4
    verbatim := "11. Penalty.___ Whoever contravenes or violates the provisions of this Act or the rules made there under shall be punishable with imprisonment which may extend to two years, or with fine not less than ten thousand rupees, or with both, in addition to any other penalty to which he may be liable under any other law for the time being in force: Provided that where penalty of fine is imposed half of such fine shall be paid to injured person or his heirs, as the case may be, as compensation: Provided further that the Court may direct the Medical and Dental Council under the Medical and Dental Council Ordinance, 1962 (XXXII of 1962) to cancel the registration of a doctor convicted by the Court." }

/-- Section 11 penalty band: imprisonment up to 24 months (2 years), OR fine not less than
Rs. 10,000 (no express upper rupee ceiling — PPC s. 63 non-excessiveness applies via
General Clauses Act s. 25), OR both. -/
def ipPenaltyBand : SentenceBand :=
  { minTermMonths := 0
    maxTermMonths := 24
    minFineRs     := 10000
    maxFineRs     := none
    reqKind       := .eitherDescription
    mode          := .eitherOrBoth }

/-- Section 11 first proviso: where a fine `fineRs` is imposed, half of such fine is paid
to the injured person or his heirs as compensation. -/
def ipVictimCompensationRs (fineRs : Nat) : Nat := fineRs / 2

/-- Section 11 second proviso: upon conviction of a registered doctor, the Court may
direct the PMDC (Ord. XXXII of 1962) to cancel the doctor's registration. -/
def ipDoctorDeregistrationOrderAvailable (convictedIsRegisteredDoctor : Bool) : Bool :=
  convictedIsRegisteredDoctor

/-- **Section 11 sentencing boundaries, 50% victim-compensation invariant, and doctor
deregistration:** a fine below Rs. 10,000 is illegal; Rs. 10,000 yields Rs. 5,000 victim
compensation; and in general `2 * comp ≤ fineRs ∧ fineRs < 2 * (comp + 1)`. -/
theorem ipPenalty_and_half_split (fineRs : Nat) :
    sentenceWithinBand ipPenaltyBand 24 .rigorous 0 = true ∧
    sentenceWithinBand ipPenaltyBand 25 .simple 0 = false ∧
    sentenceWithinBand ipPenaltyBand 0 .simple 9999 = false ∧
    sentenceWithinBand ipPenaltyBand 0 .simple 10000 = true ∧
    sentenceWithinBand ipPenaltyBand 24 .simple 50000 = true ∧
    ipVictimCompensationRs 10000 = 5000 ∧
    2 * ipVictimCompensationRs fineRs ≤ fineRs ∧
    fineRs < 2 * (ipVictimCompensationRs fineRs + 1) ∧
    ipDoctorDeregistrationOrderAvailable true = true ∧
    ipDoctorDeregistrationOrderAvailable false = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, z_mul_div_le 2 fineRs,
    z_lt_mul_div_succ (by decide +kernel) fineRs, rfl, rfl⟩

def ipCognizanceText : StatutoryText :=
  { act := "Injured Persons (Medical Aid) Act, 2004 (XII of 2004)"
    citation := "s. 12(1)-(2)"
    pdfFile := ipPdf
    pdfPage := 4
    verbatim := "12. Cognizance of cases.___ (1) No Court shall take cognizance of a case under this Act, except upon a complaint made by an officer authorized in writing in this behalf by the Government. | (2) The Government shall notify authorized officers under sub section (1) within thirty days of the commencement of this Act." }

/-- Section 12(1): court cognizance requires a complaint by an officer authorized in writing
by Government. -/
def ipCognizancePermitted (complaintByWrittenAuthorizedOfficer : Bool) : Bool :=
  complaintByWrittenAuthorizedOfficer

/-- Section 12(2): 30-day statutory clock from commencement (15 Dec 2004) to notify
authorized officers. -/
def ipNotifyAuthorizedOfficersTimely (commencementDay notifyDay : Nat) : Bool :=
  withinWindow commencementDay notifyDay 30

/-- **Cognizance bar and 30-day notification clock.** -/
theorem ipCognizance_and_clock (c : Nat) :
    ipCognizancePermitted false = false ∧
    ipCognizancePermitted true = true ∧
    ipNotifyAuthorizedOfficersTimely c (c + 30) = true ∧
    ipNotifyAuthorizedOfficersTimely c (c + 31) = false := by
  have hb := withinWindow_boundary c 30
  exact ⟨rfl, rfl, hb.1, hb.2⟩

/-! ## 2. Karachi Port Security Force Ordinance, 2002 (Ordinance No. LXXXIV of 2002) -/

def kpsfScopeText : StatutoryText :=
  { act := "Karachi Port Security Force Ordinance, 2002 (LXXXIV of 2002)"
    citation := "s. 1(2)"
    pdfFile := kpsfPdf
    pdfPage := 3
    verbatim := "(2) It extends to the Ports limits of Karachi Port as defined under the First Schedule of this Ordinance." }

def kpsfLabourExclusionText : StatutoryText :=
  { act := "Karachi Port Security Force Ordinance, 2002 (LXXXIV of 2002)"
    citation := "s. 7"
    pdfFile := kpsfPdf
    pdfPage := 6
    verbatim := "7. Industrial Relations Ordinance, 1969 (XXIII of 1969) or any other labour law not to apply to the Port Security Force.___ Nothing contained in the Industrial Relations Ordinance, 1969 (XXIII of 1969) or any other labour law which is for the time being in force, shall apply to, or in relation to, the Port Security Force or any person appointed under this Ordinance." }

/-- Section 7: neither IRO 1969 nor any other labour law applies to the KPSF or any person
appointed under the Ordinance. -/
def kpsfLabourLawApplies (isKpsfMemberOrForce : Bool) : Bool :=
  !isKpsfMemberOrForce

def kpsfArrestRankFloorText : StatutoryText :=
  { act := "Karachi Port Security Force Ordinance, 2002 (LXXXIV of 2002)"
    citation := "s. 8(1)(f) & (h) provisos"
    pdfFile := kpsfPdf
    pdfPage := 7
    verbatim := "(f) search and arrest without warrant any person who is suspected of endangering, or attempting to endanger, or having endangered, the safety of the Port or may be necessary in the discharge of the aforesaid duties: Provided that no person shall be arrested by an officer below the rank of BS- 16; | (h) search, detain or arrest any person, vehicle or vessel toy prevent or detect any offence under this Ordinance or any other enactment in respect of the vessel, or by any person on board the vessel, the vehicle or any person in the vehicle Provided that no person shall be arrested by an officer below the rank of BS 16." }

/-- Section 8(1)(f) & (h) provisos: warrantless arrest is permitted ONLY by an officer of
rank BS-16 or above (`officerBps ≥ 16`). -/
def kpsfOfficerMayArrest (officerBps : Nat) : Bool :=
  decide (16 ≤ officerBps)

/-- **Labour-law exclusion and BS-16 arrest rank floor.** -/
theorem kpsfLabourExclusion_and_arrestFloor :
    kpsfLabourLawApplies true = false ∧
    kpsfOfficerMayArrest 15 = false ∧
    kpsfOfficerMayArrest 16 = true ∧
    kpsfOfficerMayArrest 17 = true := by
  decide +kernel

def kpsfSection9OpeningText : StatutoryText :=
  { act := "Karachi Port Security Force Ordinance, 2002 (LXXXIV of 2002)"
    citation := "s. 9 (opening)"
    pdfFile := kpsfPdf
    pdfPage := 7
    verbatim := "9. False pretense of membership of unlawful purpose.___ Any person who, not being a member or officer of the Force, puts on the dress or take the name, designation or character of a member or officer of the Force for the purpose of obtaining admission into any house, vessel or other" }

def kpsfOffencesText : StatutoryText :=
  { act := "Karachi Port Security Force Ordinance, 2002 (LXXXIV of 2002)"
    citation := "ss. 9-13"
    pdfFile := kpsfPdf
    pdfPage := 8
    verbatim := "shall be guilty of an offence and, notwithstanding any other penalty to which he may be liable, shall be liable to a fine of rupees ten thousand and to imprisonment for six months. | 10. Assaulting Officer or member in execution of duty, etc.___Any person who assaults or resists any officer or member in the execution of his duty | shall be guilty of an offence and shall be liable to a fine of rupees twenty five thousand or with imprisonment for six months or both. | 11. Offences relating to disobedience of orders, obstruction and refusal of information. | supplies any information, withholds such information or gives information which he knows to be false, if no other penalty is provided for the offence, shall be punishable with imprisonment term which may extend to six months or fine which shall not be less than rupees ten thousand and may extend to rupees twenty five thousand or with both. | 12. Offences relating to prohibited appliances. Whoever carries or is found in possession of any items the carrying or possession of which is prohibited by rules made under this Ordinance, shall be punished with fine which shall not be less than rupees ten thousand and may extend to rupees twenty five thousand and such items shall be forfeited to the Chairman. | 13. Punishment for abetment of certain offences. Whoever aids or abets the commission of any offence under this Ordinance, its rules or regulations shall be punishable with the punishment provided for the offence under Ordinance." }

/-- Special offences enumerated in Chapter IV (ss. 9–12). Note drafting quirk in s. 11:
the PDF literally prints `"supplies any information, withholds such information or gives
information which he knows to be false"` (apparently omitting "refuses to" before
"supplies"). -/
inductive KpsfOffence where
  | falsePretenseMembership   -- s. 9
  | assaultingOrMisleading    -- s. 10
  | disobedienceOrObstruction -- s. 11 (residual)
  | prohibitedAppliances      -- s. 12
  deriving DecidableEq, Repr

/-- Statutory sentence bands for ss. 9–12. In Pakistani sentencing usage, `"shall be liable
to a fine of X and/or imprisonment for Y"` (ss. 9–10) fixes the statutory maximum without
an express minimum floor (unlike ss. 11–12's `"shall not be less than rupees ten thousand
and may extend to rupees twenty five thousand"`). Section 9 is conjunctive (`and`); s. 12
is fine-only plus mandatory forfeiture to the Chairman. -/
def kpsfOffenceBand : KpsfOffence → SentenceBand
  | .falsePretenseMembership =>
      { minTermMonths := 0, maxTermMonths := 6, minFineRs := 0, maxFineRs := some 10000,
        reqKind := .eitherDescription, mode := .both }
  | .assaultingOrMisleading =>
      { minTermMonths := 0, maxTermMonths := 6, minFineRs := 0, maxFineRs := some 25000,
        reqKind := .eitherDescription, mode := .eitherOrBoth }
  | .disobedienceOrObstruction =>
      { minTermMonths := 0, maxTermMonths := 6, minFineRs := 10000, maxFineRs := some 25000,
        reqKind := .eitherDescription, mode := .eitherOrBoth }
  | .prohibitedAppliances =>
      { minTermMonths := 0, maxTermMonths := 0, minFineRs := 10000, maxFineRs := some 25000,
        reqKind := .eitherDescription, mode := .fineOnly }

/-- Section 12: mandatory forfeiture of prohibited appliances to the Chairman. -/
def kpsfMandatoryForfeitureToChairman : KpsfOffence → Bool
  | .prohibitedAppliances => true
  | _                     => false

/-- Section 13: aiding or abetting any offence under the Ordinance carries the identical
punishment band as the principal offence. -/
def kpsfAbetmentBand (off : KpsfOffence) : SentenceBand := kpsfOffenceBand off

/-- **Chapter IV sentencing & forfeiture invariants:** s. 9 requires both imprisonment and
fine (`≤ Rs. 10,000`); s. 10 raises the fine ceiling to `Rs. 25,000`; s. 11 adds a
`Rs. 10,000` fine floor; s. 12 bars imprisonment and mandates forfeiture; s. 13 matches the
principal offence. -/
theorem kpsfOffences_bands_and_abetment (off : KpsfOffence) :
    sentenceWithinBand (kpsfOffenceBand .falsePretenseMembership) 6 .simple 10000 = true ∧
    sentenceWithinBand (kpsfOffenceBand .falsePretenseMembership) 0 .simple 10000 = false ∧
    sentenceWithinBand (kpsfOffenceBand .falsePretenseMembership) 6 .simple 10001 = false ∧
    sentenceWithinBand (kpsfOffenceBand .assaultingOrMisleading) 0 .simple 25000 = true ∧
    sentenceWithinBand (kpsfOffenceBand .disobedienceOrObstruction) 0 .simple 9999 = false ∧
    sentenceWithinBand (kpsfOffenceBand .disobedienceOrObstruction) 0 .simple 10000 = true ∧
    sentenceWithinBand (kpsfOffenceBand .prohibitedAppliances) 1 .simple 15000 = false ∧
    sentenceWithinBand (kpsfOffenceBand .prohibitedAppliances) 0 .simple 25000 = true ∧
    kpsfMandatoryForfeitureToChairman .prohibitedAppliances = true ∧
    kpsfAbetmentBand off = kpsfOffenceBand off := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl⟩

def kpsfAdjudicationClocksText : StatutoryText :=
  { act := "Karachi Port Security Force Ordinance, 2002 (LXXXIV of 2002)"
    citation := "ss. 14(2)(b) proviso, 14(3) proviso, 15(a)-(c)"
    pdfFile := kpsfPdf
    pdfPage := 9
    verbatim := "Provided that the Port Magistrate shall conclude the proceeding within thirty days of the commencement of the proceedings. | Provided that in the matter of unauthorised occupation of land or buildings or unauthorised occupancy, notice in writing shall be given by the Board to the trespassers, unauthorised occupants or lessees of demised leases with the Karachi Port, to vacate the properties of the Board within three weeks, to remove unauthorised structure if any, and deliver vacant possession to the Board. | 15. Jurisdiction and procedure.___ Notwithstanding anything contained in the Code of Criminal Procedure, 1898 (Act V of 1898) ___ (a) an offence under this Ordinance shall be cognizable. | (c) a Magistrate appointed under section,14 shall have Jurisdiction to try offences as per the Fourth Schedule." }

def kpsfFourthScheduleText : StatutoryText :=
  { act := "Karachi Port Security Force Ordinance, 2002 (LXXXIV of 2002)"
    citation := "Fourth Schedule"
    pdfFile := kpsfPdf
    pdfPage := 11
    verbatim := "FOURTH SCHEDULE SCHEDULE OF OFFENCES All offences under Pakistan Penal Code (Act XLV of 1860) triable by Magistrate of the First Class." }

/-- Section 14(2)(b) proviso: Port Magistrate must conclude proceedings within 30 days of
commencement. -/
def kpsfPortMagistrateTrialTimely (startDay concludeDay : Nat) : Bool :=
  withinWindow startDay concludeDay 30

/-- Section 14(3) proviso: written notice to unauthorised occupants of KPT property grants
3 weeks (21 days) to vacate and remove unauthorised structures before the Board files a
complaint before a Magistrate. -/
def kpsfEvictionVacateTimely (noticeDay vacateDay : Nat) : Bool :=
  withinWindow noticeDay vacateDay 21

/-- Section 15(a): all offences under the Ordinance are cognizable. -/
def kpsfOffenceCognizable : Bool := true

/-- **Port Magistrate 30-day clock, 3-week (21-day) eviction notice, and cognizability.** -/
theorem kpsfAdjudication_clocks (d : Nat) :
    kpsfPortMagistrateTrialTimely d (d + 30) = true ∧
    kpsfPortMagistrateTrialTimely d (d + 31) = false ∧
    kpsfEvictionVacateTimely d (d + 21) = true ∧
    kpsfEvictionVacateTimely d (d + 22) = false ∧
    kpsfOffenceCognizable = true := by
  have h30 := withinWindow_boundary d 30
  have h21 := withinWindow_boundary d 21
  exact ⟨h30.1, h30.2, h21.1, h21.2, rfl⟩

def kpsfSecondScheduleDischargeText : StatutoryText :=
  { act := "Karachi Port Security Force Ordinance, 2002 (LXXXIV of 2002)"
    citation := "Second Schedule (Recruiting Roll)"
    pdfFile := kpsfPdf
    pdfPage := 10
    verbatim := "After you have served in the Port Security Force for such period as has been fixed under the Karachi Port Security Ordinance, 2002, you may at any time when not on active duty, apply for your' discharge through the officer to whom you may be subordinate, to the Commandant, and you will be granted your discharge after three months from the date of your application unless our discharge would cause the vacancies in that unit of the Port Security Force to exceed one-tenth of the sanctioned strength, in which case you shall be bound to remain until this objection is waived or removed. But when on active duty, you shall have no claim to a discharge, and you shall be bound to remain to do your duty until the necessity for retaining you in the Port Security Force ceases, when you may make your application in the manner mentioned above." }

/-- Second Schedule (Recruiting Roll): discharge is claimable iff (a) fixed service period
is completed, (b) member is NOT on active duty, (c) at least 3 months have elapsed since
the discharge application, and (d) either the vacancy objection is waived/removed OR
`0 < sanctionedStrength` and discharging this member will NOT push unit vacancies above
one-tenth of sanctioned strength (`10 * (currentVacancies + 1) ≤ sanctionedStrength`). -/
def kpsfDischargeEligible (fixedPeriodServed onActiveDuty : Bool)
    (applicationMonth dischargeMonth currentVacancies sanctionedStrength : Nat)
    (vacancyObjectionWaived : Bool) : Bool :=
  fixedPeriodServed &&
    (!onActiveDuty) &&
    atLeastAfter applicationMonth dischargeMonth 3 &&
    (vacancyObjectionWaived ||
      (decide (0 < sanctionedStrength) &&
       decide (10 * (currentVacancies + 1) ≤ sanctionedStrength)))

/-- **Active-duty absolute bar and exact 1/10 vacancy cap (Second Schedule):** on active
duty, no claim to discharge exists even if the vacancy objection were waived; when
sanctioned strength is `0` (degenerate denominator), the unwaived vacancy test fails; and
at `S = 100`, `V = 9` (10% post-discharge) passes while `V = 10` (11% > 1/10) fails. -/
theorem kpsfDischarge_guards (s : Bool) (am dm v str : Nat) (w : Bool) :
    kpsfDischargeEligible s true am dm v str w = false ∧
    kpsfDischargeEligible true false 10 12 0 100 false = false ∧
    kpsfDischargeEligible true false 10 13 9 100 false = true ∧
    kpsfDischargeEligible true false 10 13 10 100 false = false ∧
    kpsfDischargeEligible true false 10 13 10 100 true = true ∧
    kpsfDischargeEligible true false 10 13 1 25 false = true ∧
    kpsfDischargeEligible true false 10 13 2 25 false = false ∧
    kpsfDischargeEligible true false 10 13 0 0 false = false := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  cases s <;> rfl

/-- **Exact 1/10 vacancy characterization (Second Schedule):** for a member who has
completed the fixed period, is off active duty, has waited ≥ 3 months, and has no waiver
in a unit of positive sanctioned strength `S > 0`, discharge is eligible iff
`10 * (V + 1) ≤ S`. -/
theorem kpsfDischarge_oneTenth_iff (am v s : Nat) (hs : 0 < s) :
    kpsfDischargeEligible true false am (am + 3) v s false = decide (10 * (v + 1) ≤ s) := by
  dsimp only [kpsfDischargeEligible, atLeastAfter]
  rw [decide_eq_true (Nat.le_refl (am + 3)), decide_eq_true hs]
  rfl

/-! ## 3. Cotton Standardization Ordinance, 2002 (Ordinance No. LXIV of 2002, amended 2009) -/

def cottonBaleDefinitionText : StatutoryText :=
  { act := "Cotton Standardization Ordinance, 2002 (LXIV of 2002)"
    citation := "s. 2(b)"
    pdfFile := cottonPdf
    pdfPage := 3
    verbatim := "(b) “bale” means any pressed package of lint cotton with standard average net weight of one hundred and seventy kilograms with variation of three percent plus or minus at eight and half percent moisture content;" }

/-- Standard lint-cotton bale average net weight in grams (`170 kg = 170,000 g`), tolerance
(`±3%` = `±5,100 g`, giving `164,900 g` to `175,100 g`), and the statutory reference
moisture content in per mille (`8.5% = 85‰`). In s. 2(b), `8.5%` moisture is the
**reference moisture condition** at which the `"standard average net weight"` is specified
(not a hard pass/fail rejection of every individual bale whose ambient moisture is e.g.
`8.6%` prior to moisture adjustment or lot averaging). -/
def cottonStandardBaleGrams : Nat := 170000
def cottonBaleMinGrams : Nat := 164900
def cottonBaleMaxGrams : Nat := 175100
def cottonStandardMoisturePerMille : Nat := 85

/-- Section 2(b): whether the standard average net weight (evaluated at the statutory
reference moisture condition of `8.5%` = `cottonStandardMoisturePerMille`) lies within the
`170 kg ± 3%` (`164,900–175,100 g`) band. -/
def cottonBaleWeightValid (avgNetWeightAtRefMoistureGrams : Nat) : Bool :=
  decide (cottonBaleMinGrams ≤ avgNetWeightAtRefMoistureGrams) &&
    decide (avgNetWeightAtRefMoistureGrams ≤ cottonBaleMaxGrams)

/-- **Exact `170 kg ± 3%` bale arithmetic at the `8.5%` (`85‰`) reference moisture
condition:** `97%` of `170,000 g` is `164,900 g` and `103%` is `175,100 g`; boundaries
pass and 1-gram excursions fail. -/
theorem cottonBale_exact_bounds :
    cottonStandardBaleGrams * 97 / 100 = cottonBaleMinGrams ∧
    cottonStandardBaleGrams * 103 / 100 = cottonBaleMaxGrams ∧
    cottonStandardMoisturePerMille = 85 ∧
    cottonBaleWeightValid 164900 = true ∧
    cottonBaleWeightValid 164899 = false ∧
    cottonBaleWeightValid 175100 = true ∧
    cottonBaleWeightValid 175101 = false := by
  decide +kernel

def cottonBoardCompositionText : StatutoryText :=
  { act := "Cotton Standardization Ordinance, 2002 (LXIV of 2002, as amended by Act II of 2009)"
    citation := "s. 5(1)-(3)"
    pdfFile := cottonPdf
    pdfPage := 5
    verbatim := "(a) The Chairman; (b) one representative each of the Ministry of Textile Industry, Ministry of Food, Agriculture and Livestock, Ministry of Commerce and Ministry of Finance, Government of Pakistan; Members. (c) one representative each of the Agriculture Departments of the Punjab, Sindh, NWFP and Balochistan; Members. (d) one representative each of the Pakistan Central Cotton Committee (PCCC), Trading Corporation of Pakistan (TCP), Karachi Cotton Association (KCA), All Pakistan Textile Mill's Association (APTMA), Pakistan Cotton Ginner's Association (PCGA) and Textile Commissioner’s Organization (TCO); Members. (e) one grower each to be nominated far a tern of two years by the Provincial Agriculture Departments of Punjab, Sindh, NWFP and Balochistan; Members. (f) such other growers not exceeding three, to be nominated by the Federal Government for a terns of two years; and Members. (g) Director, Pakistan Cotton Standards Institute (PCSI). Member. (2) The Secretary, Ministry of Textile Industry shall be the Chairman and the Director, Pakistan Cotton Standards Institute shall be ex officio Secretary of the Board. (3) The Federal Government shall, from the Ministry of Commerce, Government of Pakistan, appoint a member to be the Vice-Chairman of the Board." }

/-- Fixed Board seats under s. 5(1)(a)–(e), (g) as amended by Act II of 2009:
Chairman (1, Secretary Ministry of Textile Industry per s. 5(2)) + 4 Federal Ministry
representatives (Ministry of Textile Industry [inserted by Act II of 2009 as a distinct
clause-(b) seat alongside clause (a)], Food/Agri/Livestock, Commerce, Finance) +
4 Provincial Agriculture Departments + 6 cotton/trade bodies (PCCC, TCP, KCA, APTMA, PCGA,
TCO) + 4 provincially nominated growers + Director PCSI (1) = 20. -/
def cottonBoardFixedSeats : Nat := 1 + 4 + 4 + 6 + 4 + 1

/-- Total PCSI Board size given `fedGrowers` nominated by the Federal Government under
s. 5(1)(f) (`≤ 3`). -/
def cottonBoardSize (fedGrowers : Nat) : Nat := cottonBoardFixedSeats + fedGrowers

/-- Validity of `fedGrowers` count under s. 5(1)(f) (`not exceeding three`). -/
def cottonFedGrowersValid (fedGrowers : Nat) : Bool := decide (fedGrowers ≤ 3)

/-- Section 5(1)(e)–(f): statutory term of nominated growers (2 years). -/
def cottonGrowerTermYears : Nat := 2

/-- **Board size range (`20` to `23`) and 2-year grower term.** -/
theorem cottonBoard_composition (g : Nat) (hg : cottonFedGrowersValid g = true) :
    cottonBoardFixedSeats = 20 ∧
    20 ≤ cottonBoardSize g ∧
    cottonBoardSize g ≤ 23 ∧
    cottonGrowerTermYears = 2 := by
  have hle : g ≤ 3 := of_decide_eq_true hg
  exact ⟨rfl, z_le_add_right 20 g, Nat.add_le_add_left hle 20, rfl⟩

def cottonMeetingsAndInviteesText : StatutoryText :=
  { act := "Cotton Standardization Ordinance, 2002 (LXIV of 2002)"
    citation := "s. 6(1) proviso"
    pdfFile := cottonPdf
    pdfPage := 5
    verbatim := "Provided that not more than a period of six months shall intervene between two meetings of the Board and at least two meetings of the Board shall be held each year." }

def cottonMeetingsQuorumVotingText : StatutoryText :=
  { act := "Cotton Standardization Ordinance, 2002 (LXIV of 2002)"
    citation := "ss. 6(2)-(4), 7"
    pdfFile := cottonPdf
    pdfPage := 6
    verbatim := "(2) On a written requisition of at least seven members, the Chairman shall, within a period of fifteen days from receipt of such requisition, summon a meeting of the Board. | (3) Seven members of the Board shall constitute a quorum for a meeting of the Board. | (4) All decisions of the Board shall be taken by majority vote and, in the event of equality of votes, the Chairman shall have the casting vote. | 7. Power of Board to associate other persons. The Board may, in such manner and on such terms as it may deem fit, seek the advice or assistance of any person in carrying out the purposes of this Ordinance and invite any person to take part in discussions during any of its meeting without the right to vote." }

/-- Section 6(1) proviso: max 6 months between consecutive Board meetings (`m1 ≤ m2 ≤ m1 + 6`)
and at least 2 meetings per year. -/
def cottonMeetingGapCompliant (prevMonth nextMonth : Nat) : Bool :=
  withinWindow prevMonth nextMonth 6

def cottonAnnualMeetingsCompliant (meetingsInYear : Nat) : Bool :=
  decide (2 ≤ meetingsInYear)

/-- Section 6(2): written requisition requires at least 7 members; Chairman must summon the
meeting within 15 days from receipt. -/
def cottonRequisitionValid (requisitioningMembers : Nat) : Bool :=
  decide (7 ≤ requisitioningMembers)

def cottonRequisitionSummonTimely (receiptDay summonDay : Nat) : Bool :=
  withinWindow receiptDay summonDay 15

/-- Section 6(3): quorum is 7 Board members. -/
def cottonBoardQuorumMet (presentMembers : Nat) : Bool :=
  decide (7 ≤ presentMembers)

/-- Section 6(4): majority decision with Chairman's casting vote on equality. -/
def cottonBoardDecisionPasses (forVotes againstVotes : Nat) (chairVotesFor : Bool) : Bool :=
  votePassesWithCasting forVotes againstVotes chairVotesFor

/-- Section 7: invited/associated advisers participate without the right to vote. -/
def cottonInviteeHasVote : Bool := false

/-- **Cotton Board meeting clocks, 7-member quorum/requisition, casting vote, and non-voting
invitees.** -/
theorem cottonMeetings_rules (d : Nat) :
    cottonMeetingGapCompliant d (d + 6) = true ∧
    cottonMeetingGapCompliant d (d + 7) = false ∧
    cottonAnnualMeetingsCompliant 1 = false ∧
    cottonAnnualMeetingsCompliant 2 = true ∧
    cottonRequisitionValid 6 = false ∧
    cottonRequisitionValid 7 = true ∧
    cottonRequisitionSummonTimely d (d + 15) = true ∧
    cottonRequisitionSummonTimely d (d + 16) = false ∧
    cottonBoardQuorumMet 6 = false ∧
    cottonBoardQuorumMet 7 = true ∧
    7 ≤ cottonBoardFixedSeats ∧
    cottonInviteeHasVote = false := by
  have h6 := withinWindow_boundary d 6
  have h15 := withinWindow_boundary d 15
  exact ⟨h6.1, h6.2, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, h15.1, h15.2, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl⟩

def cottonExecCommitteeText : StatutoryText :=
  { act := "Cotton Standardization Ordinance, 2002 (LXIV of 2002)"
    citation := "s. 8(1)"
    pdfFile := cottonPdf
    pdfPage := 6
    verbatim := "8. Executive Committee.⎯ (1) There shall be an Executive Committee which shall consist of the following members, namely:⎯ (a) the Vice-Chairman; (b) three members of the Board of whom two members from the public sector and one member from the private sector, to be nominated by the Board; and (c) the Director, Pakistan Cotton Standards Institute." }

/-- Section 8(1): Executive Committee = Vice-Chairman (1) + 2 public-sector Board nominees +
1 private-sector Board nominee + Director PCSI (1) = 5 members. -/
def cottonExecCommitteeSize : Nat := 1 + 2 + 1 + 1

def cottonExecCommitteeNomineesValid (publicNominees privateNominees : Nat) : Bool :=
  decide (publicNominees = 2) && decide (privateNominees = 1)

/-- **Executive Committee exact composition (`5` members; `2` public + `1` private nominees).** -/
theorem cottonExecCommittee_composition :
    cottonExecCommitteeSize = 5 ∧
    cottonExecCommitteeNomineesValid 2 1 = true ∧
    cottonExecCommitteeNomineesValid 1 2 = false ∧
    cottonExecCommitteeNomineesValid 3 0 = false := by
  decide +kernel

/-! ## 4. Transfer of Offenders Ordinance, 2002 (Ordinance No. XXXVII of 2002) -/

def toIncomingAppText : StatutoryText :=
  { act := "Transfer of Offenders Ordinance, 2002 (XXXVII of 2002)"
    citation := "s. 5(1)-(2)"
    pdfFile := transferPdf
    pdfPage := 3
    verbatim := "5. Application to be made by an appropriate authority:___ (1) An application made to the Competent Authority by an appropriate authority of specified country for the transfer to Pakistan of an offender who claims to be a citizen of Pakistan shall be entertained if- (a) such application is made in the form prescribed for that purpose; (b) a copy of the order, decision or judgment by which such offender was sentenced to the term of imprisonment, certified as correct by the appropriate authority of such specified country, is attached to the application. (2) Where the Competent Authority, by order, allows an application made under sub-section (1), the copy of the order, decision or judgment, as the case may be, attached to an application shall be proof of the facts stated therein and shall have effect as if it were an order, decision or judgment, as the case may be, passed by a court of competent jurisdiction in Pakistan." }

/-- Section 5(1): an incoming application from a specified country's appropriate authority
is entertainable ONLY if submitted in the prescribed form AND accompanied by a certified
copy of the sentencing order/decision/judgment. -/
def toIncomingApplicationEntertainable (prescribedForm certifiedSentenceCopyAttached : Bool) :
    Bool :=
  prescribedForm && certifiedSentenceCopyAttached

/-- **Incoming-application admissibility (s. 5(1)).** -/
theorem toIncomingApplication_gates :
    toIncomingApplicationEntertainable true true = true ∧
    toIncomingApplicationEntertainable true false = false ∧
    toIncomingApplicationEntertainable false true = false := by
  decide +kernel

def toConditionsText : StatutoryText :=
  { act := "Transfer of Offenders Ordinance, 2002 (XXXVII of 2002)"
    citation := "s. 6(a)-(e)"
    pdfFile := transferPdf
    pdfPage := 4
    verbatim := "(a) that the offender is a citizen of Pakistan or of the specified country, notwithstanding he may also be a citizen of any other country; (b) that the order, decision or judgment by which the sentence of imprisonment was imposed on the offender is a final order, decision or judgment; (c) that at the time of the application for the transfer is made, the offender concerned has more than six months left to serve of the term of imprisonment imposed on him or that the term of imprisonment imposed was for an unspecified period; (d) that the offender consents to the transfer or where, in view of his age or physical or mental status, he is unable to give his consent, the consent shall be given by such other person who is designated either by the Competent Authority or the appropriate authority of a specified country as being competent to give consent on behalf of the offender; and (e) that both the Competent Authority and the appropriate authority of the specified country consent to his transfer." }

/-- Remaining term of imprisonment at the time of a transfer application under s. 6(c).
`fixedMonths` is modelled at whole-month granularity (`monthsLeft : Nat`); exact
anniversary / sub-month excess (e.g., 6 months and 1 day) is finer than whole months. -/
inductive ToRemainingSentence where
  | fixedMonths (monthsLeft : Nat)
  | unspecifiedPeriod
  deriving DecidableEq, Repr

/-- Section 6(a)–(e): all five cumulative transfer conditions.
* Dual citizenship with a third country (`alsoThirdCountryCitizen`) does NOT disqualify
  under s. 6(a).
* Under s. 6(c), a fixed remaining term must be **strictly more than 6 months** (`6 < m`
  at whole-month granularity, where the smallest passing whole-month value is `7`; on exact
  calendar/anniversary counting, any remaining term strictly over 6 months such as 6 months
  and 1 day also satisfies s. 6(c)); an unspecified period always satisfies s. 6(c). -/
def toTransferConditionsMet (citizenOfPakistanOrSpecified _alsoThirdCountryCitizen
    sentenceFinal : Bool) (remaining : ToRemainingSentence)
    (offenderConsents unableDueToAgeOrStatus designatedPersonConsents
     competentAuthorityConsents appropriateAuthorityConsents : Bool) : Bool :=
  citizenOfPakistanOrSpecified &&
    sentenceFinal &&
    (match remaining with
     | .fixedMonths m     => decide (6 < m)
     | .unspecifiedPeriod => true) &&
    (offenderConsents || (unableDueToAgeOrStatus && designatedPersonConsents)) &&
    competentAuthorityConsents &&
    appropriateAuthorityConsents

/-- **Section 6 transfer conditions:** dual citizenship is irrelevant; exactly 6 months
remaining fails while 7 months or an unspecified period passes; substitute consent applies
only when the offender is unable due to age or physical/mental status; both States'
authorities must consent. -/
theorem toTransferConditions_boundaries (dual : Bool) :
    toTransferConditionsMet true dual true (.fixedMonths 7) true false false true true = true ∧
    toTransferConditionsMet true dual true (.fixedMonths 6) true false false true true = false ∧
    toTransferConditionsMet true dual true .unspecifiedPeriod true false false true true = true ∧
    toTransferConditionsMet true dual true (.fixedMonths 12) false true true true true = true ∧
    toTransferConditionsMet true dual true (.fixedMonths 12) false false true true true = false ∧
    toTransferConditionsMet true dual true (.fixedMonths 12) true false false true false = false ∧
    toTransferConditionsMet true dual false (.fixedMonths 12) true false false true true = false := by
  cases dual <;> decide +kernel

def toWarrantAndIrrevocabilityText : StatutoryText :=
  { act := "Transfer of Offenders Ordinance, 2002 (XXXVII of 2002)"
    citation := "ss. 7(3)-(4), 8, 9(1)"
    pdfFile := transferPdf
    pdfPage := 4
    verbatim := "(3) The Competent Authority shall not issue a warrant under sub-section (1) unless it is satisfied that all reasonable steps have been taken to inform the offender being transferred, in writing, in his own language, or a language he understands, of the effects and consequences of such transfer in relation to such offender. (4) The Competent Authority shall on the date of issuing of a warrant under subsection (1) cause a copy thereof to be served on the concerned Inspector-General of Prisons. | 8. No withdrawal of consent after issue of warrant:___ On or after he issue of a warrant under section 7, the consent given under clause (d) of section 6 by the offender, in respect of whom such warrant was issued, shall be final and revocable and any purported withdrawal of a consent given after the issue of a wan-ant shall not affect the validity of such warrant or any directions given in relation to such warrant. | 9. Inspector-General of Prisons to have the custody of an offender transferred to Pakistan:___ (1) Every offender being transferred to Pakistan from any specified country, upon an order under section 4 shall be formally handed over to the Inspector-General of Prisons so nominated by the Competent Authority" }

/-- Section 7(3): warrant issuance precondition (written notice of transfer consequences in
offender's own language or a language understood). -/
def toWarrantIssuancePermitted (informedInWritingInUnderstoodLanguage : Bool) : Bool :=
  informedInWritingInUnderstoodLanguage

/-- Section 7(4): copy of warrant must be served on the concerned IGP on the exact date of
issuing the warrant (`withinWindow issueDay serviceDay 0`). -/
def toWarrantIgpServiceTimely (issueDay serviceDay : Nat) : Bool :=
  withinWindow issueDay serviceDay 0

/-- Section 8 operative rule: once a warrant has been issued (`warrantDay ≤ withdrawalDay`),
any purported withdrawal of consent does NOT affect the validity of the warrant (`true`);
prior to warrant issuance (`withdrawalDay < warrantDay`), withdrawal revokes consent.
(**Drafting anomaly in s. 8:** the printed text says `"final and revocable"` — an evident
misprint for `"irrevocable"`, directly contradicted by its own heading `"No withdrawal of
consent after issue of warrant"` and the operative non-invalidation clause.) -/
def toWarrantValidAfterPurportedWithdrawal (warrantDay withdrawalDay : Nat) : Bool :=
  decide (warrantDay ≤ withdrawalDay)

/-- **Drafting anomaly in s. 9(1):** s. 9(1) governs incoming transfers *to Pakistan*, yet
cites `"upon an order under section 4"` (which governs *outgoing* requests from Pakistan);
the order allowing an incoming transfer to Pakistan is enacted in **s. 5(2)**. -/
def toIncomingOrderSectionCited : Nat := 4
def toIncomingOrderSectionEnacted : Nat := 5

/-- **Warrant precondition, same-day IGP service, post-warrant validity, and s. 9(1)
cross-reference anomaly.** -/
theorem toWarrant_and_anomalies (d : Nat) :
    toWarrantIssuancePermitted false = false ∧
    toWarrantIgpServiceTimely d d = true ∧
    toWarrantIgpServiceTimely d (d + 1) = false ∧
    toWarrantValidAfterPurportedWithdrawal d d = true ∧
    toWarrantValidAfterPurportedWithdrawal d (d + 1) = true ∧
    toWarrantValidAfterPurportedWithdrawal (d + 1) d = false ∧
    toIncomingOrderSectionCited ≠ toIncomingOrderSectionEnacted := by
  have h0 := withinWindow_boundary d 0
  refine ⟨rfl, h0.1, h0.2, decide_eq_true (Nat.le_refl d),
    decide_eq_true (Nat.le_succ d), decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self d)),
    by decide +kernel⟩

def toAdaptationRemissionAndNoAppealText : StatutoryText :=
  { act := "Transfer of Offenders Ordinance, 2002 (XXXVII of 2002)"
    citation := "ss. 9(3)-(4), 12(1)-(2), 13"
    pdfFile := transferPdf
    pdfPage := 5
    verbatim := "(3) Notwithstanding anything contained in sub-section (2) the Competent Authority shall, unless otherwise specified in the agreement, be bound by the legal nature and duration of the sentence of imprisonment imposed on any offender transferred to Pakistan under sub-section (1). (4) Where the legal nature and duration of the sentence of imprisonment imposed on any offender transferred under sub-section (1), is incompatible with any law of Pakistan, it shall be lawful for a court of competent jurisdiction in Pakistan to adopt such sentence to make it compatible with laws of Pakistan provided however that the sentence as adopted by such court in Pakistan corresponds, as far as practicable, to the sentence imposed on such offender in the specified country from which such offender was transferred to Pakistan. | 12. Remission and President's powers to grant pardon:___ (1) An offender who is transferred to Pakistan in terms of section 9 shall be subject to any remission of the sentence of imprisonment, imposed on him in the specified country where he was convicted, to which he may have become entitled to on the date of his transfer in accordance with the laws relating to remission of a sentence in force in such specified country. (2) Nothing in this Ordinance shall be so construed as to limit or take away the power of the President to grant pardon or remission of sentence to any offender under Article 45 of the Constitution of the Islamic Republic of Pakistan or by any other authority under any law of Pakistan for the time being in force. | 13. No appeal or revision of a sentence of imprisonment imposed upon an offender who is a citizen of Pakistan:___ The sentence of imprisonment imposed on any offender who is a citizen of Pakistan in any specified country shall not be subject to any appeal or revision in any court in Pakistan," }

/-- Section 9(3)–(4): Pakistani court adaptation of a transferred foreign sentence is
authorized ONLY where the foreign sentence's legal nature or duration is incompatible with
Pakistani law (and must correspond as far as practicable to the foreign sentence). -/
def toSentenceAdaptationPermitted (incompatibleWithPakistanLaw : Bool) : Bool :=
  incompatibleWithPakistanLaw

/-- Section 12(1): net remaining sentence in Pakistan after crediting pre-transfer foreign
remission earned on the date of transfer. -/
def toEffectiveSentenceAfterRemission (foreignSentenceDays preTransferRemissionDays : Nat) : Nat :=
  foreignSentenceDays - preTransferRemissionDays

/-- Section 12(2): Article 45 Presidential pardon/remission power is preserved. -/
def toArticle45PowerPreserved : Bool := true

/-- Section 13: NO appeal or revision lies in any Pakistani court against a foreign sentence
imposed on a transferred Pakistani citizen. -/
def toPakistanAppealOrRevisionLies : Bool := false

/-- **Sentence-adaptation gate, remission preservation, Article 45 savings, and absolute
bar on domestic appeal or revision.** -/
theorem toRemission_and_noAppeal (sent rem : Nat) (h : rem ≤ sent) :
    toSentenceAdaptationPermitted false = false ∧
    toSentenceAdaptationPermitted true = true ∧
    toEffectiveSentenceAfterRemission sent rem + rem = sent ∧
    toArticle45PowerPreserved = true ∧
    toPakistanAppealOrRevisionLies = false :=
  ⟨rfl, rfl, z_sub_add_cancel h, rfl, rfl⟩

/-! ## 5. National Judicial (Policy Making) Committee Ordinance, 2002 (Ordinance No. LXXI of 2002, amended 2014) -/

def njpmcCompositionAndSubcommitteeText : StatutoryText :=
  { act := "National Judicial (Policy Making) Committee Ordinance, 2002 (LXXI of 2002, as amended by Act III of 2014)"
    citation := "ss. 3, 5, 6, 7, 8"
    pdfFile := njpmcPdf
    pdfPage := 3
    verbatim := "3. Establishment of National Judicial (Policy Making) Committee.⎯ There shall be a National Judicial (Policy Making) Committee headed by Chief Justice of Pakistan, who shall be the Chairman of the Committee, and comprising the Chief Justice, Federal Shariat Court and Chief Justices of * * High Courts as its Members. | 5. Finances.⎯ The Commission shall, from its Fund, provide finances to the Committee for the discharge of its functions under this Ordinance. | 6. Constitution of sub-committees.⎯ The Committee may constitute sub-committees consisting of its one or more Members, as it deems fit, and may assign them any matter relevant to the functions of the Committee. | 7. Reports.⎯ The Committee shall publish annual report of its activities and such other periodic or special reports relating to its functioning as it deems fit. The reports shall be submitted to the President of Pakistan. | 8. Secretariat assistance. ⎯ Secretariat assistance to the Committee shall be provided by the Secretariat of the Commission and Secretary of the Commission shall act as the Secretary of the Committee." }

/-- Section 3 (as amended by Act III of 2014, s. 2 — the official PDF prints
`"Chief Justices of [* *] High Courts"` with footnote `"Omitted by the National Judicial
(Policy Making) Committee (Amendment) Act, 2014 (III of 2014) s.2"`, leaving `"High Courts"`
unqualified so all High Courts are included): Chief Justice of Pakistan (Chairman, 1) +
Chief Justice of the Federal Shariat Court (1) + Chief Justices of all `numHighCourts` High
Courts. (No numeric quorum or fixed term is enacted in the Ordinance: members sit ex officio
and procedure is governed by s. 9 rules.) -/
def njpmcTotalMembers (numHighCourts : Nat) : Nat := 1 + 1 + numHighCourts

/-- Section 6: a sub-committee must comprise at least 1 Member of the Committee (`1 ≤ subMembers`).
**Upper-bound reading note (`6` vs. `7` with 5 High Courts):** this predicate bounds
`subMembers` by `njpmcTotalMembers numHighCourts` (`7` for 5 High Courts), treating the
Chairman (Chief Justice of Pakistan) as counting among `"its Members"` in s. 6; under a
stricter reading of s. 3's phrasing (`"headed by Chief Justice of Pakistan, who shall be the
Chairman of the Committee, and comprising the Chief Justice, Federal Shariat Court and Chief
Justices of [* *] High Courts as its Members"`), `"its Members"` excluding the Chairman
would yield an upper bound of `1 + numHighCourts` (`6` for 5 High Courts). -/
def njpmcSubCommitteeValid (subMembers numHighCourts : Nat) : Bool :=
  decide (1 ≤ subMembers) && decide (subMembers ≤ njpmcTotalMembers numHighCourts)

/-- **NJPMC size formula (`2 + numHighCourts`; `7` with Pakistan's 5 High Courts) and
sub-committee membership bounds.** -/
theorem njpmc_composition_and_subcommittee (h : Nat) :
    2 ≤ njpmcTotalMembers h ∧
    njpmcTotalMembers 5 = 7 ∧
    njpmcSubCommitteeValid 0 5 = false ∧
    njpmcSubCommitteeValid 1 5 = true ∧
    njpmcSubCommitteeValid 7 5 = true ∧
    njpmcSubCommitteeValid 8 5 = false := by
  exact ⟨z_le_add_right 2 h, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-! ## 6. Private Security Companies Ordinance, 2001 (Ordinance No. VI of 2001) -/

def pscExtentText : StatutoryText :=
  { act := "Private Security Companies Ordinance, 2001 (VI of 2001)"
    citation := "s. 1(1)-(3)"
    pdfFile := pscPdf
    pdfPage := 3
    verbatim := "1. Short title, extent and commencement. (1) This Ordinance may be called the Private Security Companies Ordinance, 2001. (2) It extends to the whole of the Islamabad Capital Territory, Islamabad. (3) It shall come into force at once." }

def pscExemptionsText : StatutoryText :=
  { act := "Private Security Companies Ordinance, 2001 (VI of 2001)"
    citation := "s. 3(1)(a)-(b)"
    pdfFile := pscPdf
    pdfPage := 4
    verbatim := "3. Ordinance not to apply to Civil and Armed Forces, etc.__ (1) The provisions of this Ordinance shall not apply to___ (a) any member of Armed Forces, police or any civil armed force; and (b) any inspector, guard, watchman, or other persons employed by an individual employer for inspection, protection, guarding of his residence or commercial or business premises or for the protection of persons or property of such employer who is not engaged in the business of private security company." }

def pscNonPoliceAndNonMilitaryText : StatutoryText :=
  { act := "Private Security Companies Ordinance, 2001 (VI of 2001)"
    citation := "ss. 20-21"
    pdfFile := pscPdf
    pdfPage := 10
    verbatim := "20. Licensees or their employees not exercise powers exercisable by a certain Government functionaries.__ Nothing in this Ordinance shall be construed as conferring on a licensee or his employees any of the powers which by any law are conferred on or exercisable by a police officer or officers of customs, immigration, prisons, or any other public officer. 21. Private security company not to be private military organization.___ The private security company shall not be construed as private military organization for the purposes of Private Military Organization (Abolition and Prohibition) Act, 1974(IV of 1974)." }

/-- Category of security personnel evaluated for applicability of the Ordinance (ss. 1(2), 3). -/
inductive PscEntityKind where
  | commercialPrivateSecurityCo
  | armedOrPoliceOrCivilArmedForce
  | individualEmployerInHouseGuard
  deriving DecidableEq, Repr

/-- Sections 1(2) & 3(1): the Ordinance applies ONLY within Islamabad Capital Territory and
ONLY to commercial private security companies (exempting Armed/Police/Civil Armed Forces
and an individual employer's in-house guards). -/
def pscOrdinanceApplies (inICT : Bool) (kind : PscEntityKind) : Bool :=
  inICT &&
    match kind with
    | .commercialPrivateSecurityCo    => true
    | .armedOrPoliceOrCivilArmedForce => false
    | .individualEmployerInHouseGuard => false

/-- Sections 20–21: licensees exercise NO public-officer powers, and a private security
company is NOT a private military organization under Act IV of 1974. -/
def pscConfersPublicOfficerPowers : Bool := false
def pscIsPrivateMilitaryOrg : Bool := false

/-- **Territorial scope (ICT-only), s. 3 exemptions, and ss. 20–21 legal-status rules.** -/
theorem pscScope_and_exemptions :
    pscOrdinanceApplies true .commercialPrivateSecurityCo = true ∧
    pscOrdinanceApplies false .commercialPrivateSecurityCo = false ∧
    pscOrdinanceApplies true .armedOrPoliceOrCivilArmedForce = false ∧
    pscOrdinanceApplies true .individualEmployerInHouseGuard = false ∧
    pscConfersPublicOfficerPowers = false ∧
    pscIsPrivateMilitaryOrg = false := by
  decide +kernel

def pscLicenceBarsAndAppealText : StatutoryText :=
  { act := "Private Security Companies Ordinance, 2001 (VI of 2001)"
    citation := "ss. 6(4), 7"
    pdfFile := pscPdf
    pdfPage := 5
    verbatim := "(4) A licence shall not granted if (a) satisfactory evidence has not been produced of the good moral character of the officer of the company holding managerial or executive positions or any of its officers holding a managerial or an executive positions has been convicted of an offence involving fraud or moral turpitude; (b) it is not in the public interest to do so; (c) security-clearance is not provided as may be prescribed; or (d) the private security company is not registered under the company Ordinance, 1984(XLVII of 1984); Provided that the reasons for refusal to grant a licence shall be recorded in writing and shall be communicated to the applicant. | 7. Appeal.__ Any person aggrieved by any order made by the Licensing Officer under section 6 may, within thirty days, appeal against such order to the Secretary, Ministry of Interior, Government of Pakistan, whose decision shall be final" }

/-- Section 6(4): a licence is eligible to be granted ONLY if none of the four mandatory
statutory bars applies. -/
def pscLicenceEligible (goodCharacterEvidenceProduced noFraudOrMoralTurpitudeConviction
    inPublicInterest securityClearanceProvided registeredUnderCompaniesOrd : Bool) : Bool :=
  goodCharacterEvidenceProduced && noFraudOrMoralTurpitudeConviction &&
    inPublicInterest && securityClearanceProvided && registeredUnderCompaniesOrd

/-- Section 7: base 30-day administrative appeal clock to Secretary, Ministry of Interior
(decision final; no Limitation Act overlay enacted). -/
def pscSection6AppealTimely (orderDay appealDay : Nat) : Bool :=
  withinWindow orderDay appealDay 30

/-- **Section 6(4) four mandatory bars and s. 7 30-day appeal clock.** -/
theorem pscLicenceBars_and_appeal (d : Nat) :
    pscLicenceEligible true true true true true = true ∧
    pscLicenceEligible false true true true true = false ∧
    pscLicenceEligible true false true true true = false ∧
    pscLicenceEligible true true false true true = false ∧
    pscLicenceEligible true true true false true = false ∧
    pscLicenceEligible true true true true false = false ∧
    pscSection6AppealTimely d (d + 30) = true ∧
    pscSection6AppealTimely d (d + 31) = false := by
  have h30 := withinWindow_boundary d 30
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, h30.1, h30.2⟩

def pscRevocationShowCauseText : StatutoryText :=
  { act := "Private Security Companies Ordinance, 2001 (VI of 2001)"
    citation := "s. 10(2)"
    pdfFile := pscPdf
    pdfPage := 6
    verbatim := "(2) The Licensing Officer shall, before revoking any licence under sub-section (1), give the licensee a notice to show cause in writing specifying a date, not less than thirty days from the date of the notice, on which the revocation shall take effect unless the licensee satisfies the Licensing Officer that the licence was not liable to be revoked." }

def pscRevocationAppealAndGuardsText : StatutoryText :=
  { act := "Private Security Companies Ordinance, 2001 (VI of 2001)"
    citation := "ss. 10(4), 12(2)-(3)"
    pdfFile := pscPdf
    pdfPage := 7
    verbatim := "(4) The person whose licence has been revoked may, within thirty days of the receipt of the notice referred to in sub-section (3), prefer appeal in writing against the revocation to the Secretary Ministry of Interior whose decision thereon shall be final. | (2) The licensee shall not employ as a security guard any person who__ (a) has been convicted of any offence involving moral turpitude or dismissed from Government service on charges of misconduct; and (b) is, in the opinion of the Licensing Officer, not a fit and proper person to be employed as security guard. (3) Notwithstanding anything contained in sub-section (1), no person shall be employed by a licence as a security guard until he has submitted to the Licensing Officer a statement containing complete particular and other information of such person in the prescribed form and the Licensing Officer has conveyed his no objection in writing to the recruitment of such security guard by the licensee." }

/-- Section 10(2): revocation show-cause notice must specify an effective date not less
than 30 days from the notice date (`noticeDay + 30 ≤ effectiveDay`). -/
def pscRevocationNoticeSufficient (noticeDay effectiveDay : Nat) : Bool :=
  atLeastAfter noticeDay effectiveDay 30

/-- Section 10(4): appeal against revocation lies within 30 days of *receipt* of the
s. 10(3) revocation notice (decision of Secretary, Ministry of Interior is final). -/
def pscRevocationAppealTimely (receiptDay appealDay : Nat) : Bool :=
  withinWindow receiptDay appealDay 30

/-- Section 12(2)–(3): a person may be employed as a security guard ONLY if he has NOT been
convicted of moral turpitude, NOT been dismissed from Government service on misconduct
charges, is considered fit and proper by the Licensing Officer, AND the Licensing Officer
has conveyed written no-objection after submission of prescribed particulars.
**Statutory-construction note on s. 12(2):** the printed text joins clauses `(a)` and `(b)`
with literal `"and"` (which, read conjunctively inside the prohibition, would bar only a
person matching *both* `(a)` and `(b)` simultaneously). This formalization adopts the
standard disjunctive/purposive reading treating `(a)` and `(b)` as independent
disqualifications (consistent with s. 12(3)'s mandatory Licensing Officer written NOC gate). -/
def pscGuardEmploymentPermitted (convictedMoralTurpitude dismissedGovtMisconduct
    unfitInOfficerOpinion writtenNocConveyed : Bool) : Bool :=
  (!convictedMoralTurpitude) && (!dismissedGovtMisconduct) &&
    (!unfitInOfficerOpinion) && writtenNocConveyed

/-- **Revocation clocks (`≥ 30` show-cause notice; `≤ 30` appeal from receipt) and guard
recruitment vetting.** -/
theorem pscRevocation_and_guardVetting (d : Nat) :
    pscRevocationNoticeSufficient d (d + 29) = false ∧
    pscRevocationNoticeSufficient d (d + 30) = true ∧
    pscRevocationAppealTimely d (d + 30) = true ∧
    pscRevocationAppealTimely d (d + 31) = false ∧
    pscGuardEmploymentPermitted false false false true = true ∧
    pscGuardEmploymentPermitted true false false true = false ∧
    pscGuardEmploymentPermitted false true false true = false ∧
    pscGuardEmploymentPermitted false false true true = false ∧
    pscGuardEmploymentPermitted false false false false = false := by
  have hmin := atLeastAfter_boundary d 30 (by decide +kernel)
  have h30 := withinWindow_boundary d 30
  exact ⟨hmin.2, hmin.1, h30.1, h30.2, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def pscSearchSafeguardsText : StatutoryText :=
  { act := "Private Security Companies Ordinance, 2001 (VI of 2001)"
    citation := "s. 15(1), (2) proviso, (4)"
    pdfFile := pscPdf
    pdfPage := 8
    verbatim := "15. Power to inspect and search.__ (1) Where the Licensing Officer is satisfied, upon receipt of any information or after such enquiry as he may think necessary, that there is sufficient reason to believe that any premises is used for carrying on business of a private security company by a person who is not the holder of a licence, he may, be warrant or writing under his hand, authorize any person named therein, or any police officer not below the rank of an Inspector, with such assistance and by such force as is necessary to enter for searching the premises and all persons found therein | Provided that no female shall be searched except by a female Police Officer. | (4) For the purposes of any enquiry, the Licensing Officer or any person authorized by him not below an officer of BPS-16 may, for furtherance or such enquiry__" }

/-- Police rank ordering for s. 15(1) search authority ("not below the rank of an
Inspector"). -/
inductive PscPoliceRank where
  | constable | headConstable | asi | subInspector | inspector | dsp | sp
  deriving DecidableEq, Repr

/-- Section 15(1): upon satisfaction (after information or enquiry) that there is
**sufficient reason to believe** premises are used for unlicensed private security company
business, the Licensing Officer may, **by warrant or writing under his hand**
(`warrantOrWrittenAuthFromLicensingOfficer`), authorize either a person named therein
(`namedInWarrant`) OR a police officer not below the rank of Inspector to enter and search.
An Inspector with NO warrant or written authorization from the Licensing Officer is NOT
authorized under s. 15(1) (compare s. 15(2), which separately empowers the District
Magistrate or SP ICT personally or through a police officer authorized in writing). -/
def pscPremisesSearcherAuthorized (warrantOrWrittenAuthFromLicensingOfficer
    namedInWarrant : Bool) (rank : PscPoliceRank) : Bool :=
  warrantOrWrittenAuthFromLicensingOfficer &&
    (namedInWarrant ||
      match rank with
      | .inspector | .dsp | .sp => true
      | _                       => false)

/-- Section 15(2) proviso: no female may be searched except by a female Police Officer. -/
def pscSearchGenderCompliant (searchedPersonIsFemale searcherIsFemalePoliceOfficer : Bool) : Bool :=
  (!searchedPersonIsFemale) || searcherIsFemalePoliceOfficer

/-- Section 15(4): an authorized enquiry/inspection officer (other than the Licensing
Officer himself) must be not below BPS-16 (`officerBps ≥ 16`). -/
def pscEnquiryOfficerQualified (isLicensingOfficer : Bool) (officerBps : Nat) : Bool :=
  isLicensingOfficer || decide (16 ≤ officerBps)

/-- **Warrant/written-authorization + Inspector search floor, female-search safeguard, and
BPS-16 enquiry officer floor:** an Inspector lacking a warrant or written authorization
from the Licensing Officer is NOT authorized under s. 15(1). -/
theorem pscSearch_safeguards :
    pscPremisesSearcherAuthorized true false .subInspector = false ∧
    pscPremisesSearcherAuthorized true false .inspector = true ∧
    pscPremisesSearcherAuthorized false false .inspector = false ∧
    pscPremisesSearcherAuthorized false true .inspector = false ∧
    pscPremisesSearcherAuthorized true true .constable = true ∧
    pscSearchGenderCompliant true false = false ∧
    pscSearchGenderCompliant true true = true ∧
    pscSearchGenderCompliant false false = true ∧
    pscEnquiryOfficerQualified false 15 = false ∧
    pscEnquiryOfficerQualified false 16 = true ∧
    pscEnquiryOfficerQualified true 0 = true := by
  decide +kernel

def pscSection9PenaltyText : StatutoryText :=
  { act := "Private Security Companies Ordinance, 2001 (VI of 2001)"
    citation := "s. 9"
    pdfFile := pscPdf
    pdfPage := 6
    verbatim := "Shall be punishable with imprisonment for a term which may extend to three years or with fine which may extend to two hundred thousand rupees, or with both, and in case of default in payment of fine, the offender shall be liable to imprisonment which may extend to one year." }

def pscIdImpersonationPenaltyText : StatutoryText :=
  { act := "Private Security Companies Ordinance, 2001 (VI of 2001)"
    citation := "s. 14(2)"
    pdfFile := pscPdf
    pdfPage := 8
    verbatim := "(2) Any person, other than security guard, or who has ceased to be a security guard, carrying identification papers of a security guard shall, in addition to any other punishment to which he may be liable under any other law for impersonation, be punishable with imprisonment for a term which may extend to one month and fine which may extend to thirty thousand rupees." }

def pscObstructionCorporateAndJurisdictionText : StatutoryText :=
  { act := "Private Security Companies Ordinance, 2001 (VI of 2001)"
    citation := "ss. 15(5), 16, 17"
    pdfFile := pscPdf
    pdfPage := 9
    verbatim := "Shall be punished with imprisonment for a term which may extend to one year, or fine which may extend two hundred thousand rupees, or with both. 16. Liability of directors officers, etc.___ Where an offence under this Ordinance has been committed by the Company or any person who at the time of the commission of the offence was a director, secretary, manager, partner or an officer of the company or who was purporting to act in any such capacity, shall, unless he proves that the offence was committed without his consent or knowledge and that on learning he exercised due diligence to prevent the commission of the offence, be deemed to have abetted such offence. 17. Cognizance of offences.___ Notwithstanding anything in the Code of Criminal Procedure, 1898(Act V of 1898)- (a) an offence punishable under this Ordinance shall be triable by a Magistrate of the first class; and (b) it shall be lawful for any Magistrate of the first class to pass any sentence authorised by this Ordinance." }

/-- Section 9 penalty band: imprisonment up to 36 months (3 years), OR fine up to
Rs. 200,000, OR both. -/
def pscSection9Band : SentenceBand :=
  { minTermMonths := 0, maxTermMonths := 36, minFineRs := 0, maxFineRs := some 200000,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- Section 9 express fine-default imprisonment ceiling: 12 months (1 year), which exceeds
the general PPC s. 65 one-fourth ceiling (`36 / 4 = 9` months). -/
def pscSection9DefaultImprisonmentMaxMonths : Nat := 12

def pscSection9DefaultTermValid (fineImposed defaultMonths : Nat) : Bool :=
  decide (0 < fineImposed) && decide (defaultMonths ≤ pscSection9DefaultImprisonmentMaxMonths)

/-- Section 14(2) penalty band (carrying security-guard ID papers by non-guard / ex-guard):
conjunctive imprisonment up to 1 month AND fine up to Rs. 30,000. -/
def pscSection14Band : SentenceBand :=
  { minTermMonths := 0, maxTermMonths := 1, minFineRs := 0, maxFineRs := some 30000,
    reqKind := .eitherDescription, mode := .both }

/-- Section 15(5) penalty band (obstruction / refusal of entry or information):
imprisonment up to 12 months (1 year), OR fine up to Rs. 200,000, OR both. -/
def pscSection15Band : SentenceBand :=
  { minTermMonths := 0, maxTermMonths := 12, minFineRs := 0, maxFineRs := some 200000,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- Section 16: corporate officer/director/manager/partner is deemed to have abetted a
company offence UNLESS he proves BOTH that it occurred without his consent/knowledge AND
that upon learning he exercised due diligence to prevent it. -/
def pscCorporateOfficerDeemedAbettor (companyCommittedOffence
    withoutConsentOrKnowledge exercisedDueDiligenceOnLearning : Bool) : Bool :=
  companyCommittedOffence && (!(withoutConsentOrKnowledge && exercisedDueDiligenceOnLearning))

/-- **Three PSC penalty bands, s. 9 fine-default term exceeding PPC s. 65's 1/4 cap, and
s. 16 corporate-officer vicarious abetment defence.** -/
theorem pscPenalties_bands :
    sentenceWithinBand pscSection9Band 36 .rigorous 200000 = true ∧
    sentenceWithinBand pscSection9Band 37 .simple 0 = false ∧
    sentenceWithinBand pscSection9Band 0 .simple 200001 = false ∧
    pscSection9Band.maxTermMonths / 4 < pscSection9DefaultImprisonmentMaxMonths ∧
    pscSection9DefaultTermValid 100000 12 = true ∧
    pscSection9DefaultTermValid 100000 13 = false ∧
    pscSection9DefaultTermValid 0 12 = false ∧
    sentenceWithinBand pscSection14Band 1 .simple 30000 = true ∧
    sentenceWithinBand pscSection14Band 0 .simple 30000 = false ∧
    sentenceWithinBand pscSection14Band 2 .simple 10000 = false ∧
    sentenceWithinBand pscSection15Band 12 .simple 200000 = true ∧
    sentenceWithinBand pscSection15Band 13 .simple 0 = false ∧
    pscCorporateOfficerDeemedAbettor true true true = false ∧
    pscCorporateOfficerDeemedAbettor true true false = true ∧
    pscCorporateOfficerDeemedAbettor true false true = true := by
  decide +kernel

/-! ## 7. Foreign Currency Accounts (Protection) Ordinance, 2001 (Ordinance No. L of 2001) -/

def fcaCutoffAndProtectionText : StatutoryText :=
  { act := "Foreign Currency Accounts (Protection) Ordinance, 2001 (L of 2001)"
    citation := "ss. 2(b)-(c), 3"
    pdfFile := fcaPdf
    pdfPage := 2
    verbatim := "(b) “foreign currency” means the foreign currency other than the Pakistan currency; (c) “foreign currency accounts” means a foreign currency account opened with an authorized dealer after the 28th May, 1998; | 3. Protection of foreign currency accounts.___ No person holding a foreign currency account shall be deprived of his right to hold or operate such account or in any manner be restricted temporarily or permanently to lawfully sell, withdraw, remit, transfer, use as security or take out foreign currency there form within or outside Pakistan." }

def fcaOverrideAndPeraText : StatutoryText :=
  { act := "Foreign Currency Accounts (Protection) Ordinance, 2001 (L of 2001)"
    citation := "s. 5(1)-(2)"
    pdfFile := fcaPdf
    pdfPage := 3
    verbatim := "5. Ordinance to override other laws.___ (1) Subject to subsection (2), the provisions of this Ordinance shall have effect notwithstanding anything contained in the Foreign Exchange Regulation Act, 1947 (VII of 1947) the Customs Act, 1969 (IV of 1969), the Income Tax Ordinance, 1979 (XXXI of 1979) or any other law for the time being in force. (2) The protection provided to a foreign currency account holder under this Ordinance shall be in addition to, and not in derogation of, the protection provided under the Protection of Economic Reforms Act, 1992 (XII of 1992)." }

/-- The statutory cut-off date in s. 2(c): 28th May, 1998 (the date of the post-Chagai
foreign-currency freeze). Accounts must be opened **strictly after** this date. -/
def fcaCutoffDate : Date := ⟨1998, 5, 28⟩

/-- Section 2(a)–(c): eligibility of an account for protection under the Ordinance. -/
def fcaAccountProtected (nonPakistaniCurrency withAuthorizedDealer : Bool)
    (openedDate : Date) : Bool :=
  nonPakistaniCurrency && withAuthorizedDealer && Date.strictlyBefore fcaCutoffDate openedDate

/-- The 8 account operations protected by s. 3: the unqualified right to `.hold` or
`.operate` the account (first clause, not qualified by `"lawfully"`), and the six
disposition operations (`.lawfullySell`, `.withdraw`, `.remit`, `.transfer`,
`.useAsSecurity`, `.takeOut`) protected against temporary or permanent restriction when
performed `"lawfully"` (second clause). -/
inductive FcaOperation where
  | hold | operate | lawfullySell | withdraw | remit | transfer | useAsSecurity | takeOut
  deriving DecidableEq, Repr

/-- Section 3: for a protected account, depriving the holder of the right to `.hold` or
`.operate` the account is unconditionally barred (`false`, regardless of `lawfulOperation`),
whereas temporary or permanent restriction of the six disposition operations (within or
outside Pakistan) is barred (`false`) when `lawfulOperation = true` (`"to lawfully sell,
withdraw, remit, transfer, use as security or take out"`). -/
def fcaRestrictionLawful (accountIsProtected : Bool) (op : FcaOperation)
    (lawfulOperation _temporaryOnly _outsidePakistan : Bool) : Bool :=
  match op with
  | .hold | .operate => !accountIsProtected
  | _                => !(accountIsProtected && lawfulOperation)

/-- Section 5(1)–(2): statutory override preserves Protection of Economic Reforms Act, 1992
protections cumulatively (`in addition to, and not in derogation of`). -/
def fcaOverridesPera1992 : Bool := false

/-- **Strict post-28-May-1998 cut-off, s. 3 protection (unqualified `.hold`/`.operate` and
lawful disposition operations), and s. 5(2) PERA non-derogation.** -/
theorem fcaProtection_cutoff_and_scope (op : FcaOperation) (temp ext : Bool) :
    fcaAccountProtected true true ⟨1998, 5, 27⟩ = false ∧
    fcaAccountProtected true true ⟨1998, 5, 28⟩ = false ∧
    fcaAccountProtected true true ⟨1998, 5, 29⟩ = true ∧
    fcaAccountProtected false true ⟨2001, 9, 28⟩ = false ∧
    fcaAccountProtected true false ⟨2001, 9, 28⟩ = false ∧
    fcaRestrictionLawful true op true temp ext = false ∧
    fcaRestrictionLawful true .hold false temp ext = false ∧
    fcaRestrictionLawful true .operate false temp ext = false ∧
    fcaRestrictionLawful true .withdraw false temp ext = true ∧
    fcaOverridesPera1992 = false := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by cases op <;> rfl, rfl, rfl, rfl, rfl⟩

/-! ## 8. Protection of Communal Properties of Minorities Ordinance, 2001 (Ordinance No. V of 2002) -/

def cpmTitleAndBanText : StatutoryText :=
  { act := "Protection of Communal Properties of Minorities Ordinance, 2001 (Ord. No. V of 2002)"
    citation := "Preamble, ss. 1(1), 1(4), 3(1)"
    pdfFile := cpmPdf
    pdfPage := 2
    verbatim := "THE PROTECTION OF COMMUNAL PROPERTIES OF MINORITIES ORDINANCE, 2001 | 22nd January, 2002 | 1. Short title, extent, commencement and application.- (1) This Ordinance may be called the Protection of Communal Properties of Minorities Ordinance, 2001. | (4) It shall apply to properties belonging to the minority communities in Pakistan meant for their communal use. | 3. Ban on sale or transfer of minority communities properties.- (1) No property of a minority community meant for its communal use shall be bought, sold or transferred by any person without NOC from the Federal Government:" }

def cpmExceptionsAndPenaltyText : StatutoryText :=
  { act := "Protection of Communal Properties of Minorities Ordinance, 2001 (Ord. No. V of 2002)"
    citation := "ss. 3(1) proviso, 3(2), 4, 5"
    pdfFile := cpmPdf
    pdfPage := 3
    verbatim := "Provided that nothing contained herein shall apply to a property bought, sold or transferred for a Housing Scheme, meant for a minority community, approved by a Provincial or Federal Government. (2) The N.O.C. referred to in sub-section (1) may be given by the Federal Government on the recommendation of the National Commission for Minorities. 4. Ordinance not to apply to evacuee trust properties.___ Nothing in this Ordinance shall apply to the evacuee trust properties forming party of Trust Pool and vested in the Federal Government under the Evacuee Trust Properties (Management and Disposal) Act, 1975 (XIII of 1975). 5. Punishment.-Whoever buys, sells or transfers any property belonging to a minority community meant for its communal use in violation of section 3, shall be punishable with imprisonment of either description which may extend to seven years and shall also be liable to fine which shall not be less than one hundred thousand rupees and the sale or transfer transaction shall be of no legal effect." }

/-- **Drafting anomaly (short title vs promulgation year):** s. 1(1) names the statute the
`"Ordinance, 2001"`, yet it was promulgated as **Ordinance No. V of 2002** on
`22nd January, 2002`. -/
def cpmShortTitleYear : Nat := 2001
def cpmPromulgationYear : Nat := 2002

/-- Sections 1(4), 3(1)–(2) & proviso, and 4: whether a purchase, sale, or transfer of a
property is lawful under this Ordinance.
* Outside scope if NOT a minority communal property, OR if part of the Evacuee Trust Pool
  vested in the Federal Government under Act XIII of 1975 (s. 4).
* Exempt under s. 3(1) proviso if transacted for a Federal/Provincial-approved Housing
  Scheme meant for a minority community.
* Otherwise requires Federal Government NOC (which may be granted on recommendation of the
  National Commission for Minorities, s. 3(2)). -/
def cpmTransactionLawful (isMinorityCommunalProperty isEvacueeTrustPool
    forApprovedMinorityHousingScheme hasFederalGovtNoc : Bool) : Bool :=
  (!isMinorityCommunalProperty) || isEvacueeTrustPool ||
    forApprovedMinorityHousingScheme || hasFederalGovtNoc

/-- Section 3(2): Federal Government NOC under s. 3(1) may be granted on the
recommendation of the National Commission for Minorities. -/
def cpmNocIssuancePermitted (ncmRecommended : Bool) : Bool := ncmRecommended

/-- Section 5 civil consequence: a contravening sale or transfer is of NO legal effect. -/
def cpmTransactionHasLegalEffect (isMinorityCommunalProperty isEvacueeTrustPool
    forApprovedMinorityHousingScheme hasFederalGovtNoc : Bool) : Bool :=
  cpmTransactionLawful isMinorityCommunalProperty isEvacueeTrustPool
    forApprovedMinorityHousingScheme hasFederalGovtNoc

/-- Section 5 criminal penalty band: conjunctive imprisonment of either description up to
84 months (7 years) AND fine not less than Rs. 100,000 (no express upper rupee ceiling —
PPC s. 63 non-excessiveness governs via General Clauses Act s. 25). -/
def cpmPenaltyBand : SentenceBand :=
  { minTermMonths := 0, maxTermMonths := 84, minFineRs := 100000, maxFineRs := none,
    reqKind := .eitherDescription, mode := .both }

/-- **Title-year anomaly, NCM-recommendation gate, carve-outs, civil nullity, and s. 5
conjunctive penalty band.** -/
theorem cpm_rules_and_anomaly :
    cpmShortTitleYear ≠ cpmPromulgationYear ∧
    cpmNocIssuancePermitted false = false ∧
    cpmNocIssuancePermitted true = true ∧
    cpmTransactionLawful true false false false = false ∧
    cpmTransactionHasLegalEffect true false false false = false ∧
    cpmTransactionLawful true false false true = true ∧
    cpmTransactionLawful true false true false = true ∧
    cpmTransactionLawful true true false false = true ∧
    sentenceWithinBand cpmPenaltyBand 84 .rigorous 100000 = true ∧
    sentenceWithinBand cpmPenaltyBand 85 .simple 100000 = false ∧
    sentenceWithinBand cpmPenaltyBand 12 .simple 99999 = false ∧
    sentenceWithinBand cpmPenaltyBand 0 .simple 100000 = false ∧
    sentenceWithinBand cpmPenaltyBand 12 .simple 0 = false := by
  decide +kernel

/-! ## 9. Non-Performing Assets and Rehabilitation of Industrial Undertakings (Legal Proceedings) Ordinance, 2000 (Ordinance No. LVIII of 2000) -/

def npaThresholdText : StatutoryText :=
  { act := "Non-Performing Assets and Rehabilitation of Industrial Undertakings (Legal Proceedings) Ordinance, 2000 (LVIII of 2000)"
    citation := "s. 2(1)(f)-(g)"
    pdfFile := npaPdf
    pdfPage := 3
    verbatim := "(f) “financial institution” means any bank or other financial institution operating in Pakistan wherein the Federal Government hold any equity, as specified in the Schedule; (g) “non-performing asset” means any financial asset- (a) which is held as an asset on the books of a financial institution; (b) with respect to which the obligor has been in arrears on any payment obligation for a period more than three hundred and sixty-five days | and (c) with respect to which the obligor’s outstanding payment obligation to any financial institution exceeds thirty million rupees: Provided that the Federal Government may, by notification in the official Gazette, alter, reduce or increase the said amount as and when it deems fit;" }

/-- Default statutory obligation threshold under s. 2(1)(g)(c): Rs. 30,000,000 (alterable by
Federal Government Gazette notification under the proviso). -/
def npaDefaultObligationThresholdRs : Nat := 30000000

/-- Section 2(1)(f)–(g): a financial asset qualifies as a "non-performing asset" iff held on
the books of a scheduled financial institution with Federal Government equity, obligor is
in arrears **strictly more than 365 days**, AND outstanding obligation **strictly exceeds**
`thresholdRs` (default Rs. 30,000,000). -/
def npaQualifies (heldOnScheduledFiBooks : Bool) (arrearsDays obligationRs : Nat)
    (thresholdRs : Nat := npaDefaultObligationThresholdRs) : Bool :=
  heldOnScheduledFiBooks && decide (365 < arrearsDays) && decide (thresholdRs < obligationRs)

/-- **Strict NPA qualification thresholds:** 365 days fails while 366 passes; Rs. 30,000,000
exact fails while Rs. 30,000,001 passes. -/
theorem npaQualifies_boundaries :
    npaQualifies true 365 30000001 = false ∧
    npaQualifies true 366 30000000 = false ∧
    npaQualifies true 366 30000001 = true ∧
    npaQualifies false 500 50000000 = false := by
  decide +kernel

def npaBenchAndTrialClockText : StatutoryText :=
  { act := "Non-Performing Assets and Rehabilitation of Industrial Undertakings (Legal Proceedings) Ordinance, 2000 (LVIII of 2000)"
    citation := "s. 4(3)"
    pdfFile := npaPdf
    pdfPage := 4
    verbatim := "(3) For the purposes of this Ordinance there shall be one or more Benches in the High Court consisting of one or more Judges to be constituted by the Chief Justice to adjudicate the cases under this Ordinance." }

def npaNinetyDayConclusionText : StatutoryText :=
  { act := "Non-Performing Assets and Rehabilitation of Industrial Undertakings (Legal Proceedings) Ordinance, 2000 (LVIII of 2000)"
    citation := "s. 7"
    pdfFile := npaPdf
    pdfPage := 7
    verbatim := "7. Institution of suits etc, by the Corporation:___ The Corporation may institute, file, conduct and defend any suit or legal proceeding or appeal under, and in accordance with, the provisions of this Ordinance and the High Court shall conclude such suit or legal proceeding within a period of ninety days." }

/-- Section 4(3): original High Court Bench requires at least 1 Judge (`≥ 1`). -/
def npaOriginalBenchValid (judges : Nat) : Bool := decide (1 ≤ judges)

/-- Section 7: High Court must conclude suit or legal proceeding within 90 days. -/
def npaSuitConclusionTimely (filedDay concludedDay : Nat) : Bool :=
  withinWindow filedDay concludedDay 90

def npaExecutionClocksPage8Text : StatutoryText :=
  { act := "Non-Performing Assets and Rehabilitation of Industrial Undertakings (Legal Proceedings) Ordinance, 2000 (LVIII of 2000)"
    citation := "s. 10(2)"
    pdfFile := npaPdf
    pdfPage := 8
    verbatim := "(2) On the passing of the order for the execution of the decree under sub-section (1), the decree holder shall give an opportunity to the judgement-debtor to satisfy the decree in cash within a period of thirty days." }

def npaExecutionClocksPage9Text : StatutoryText :=
  { act := "Non-Performing Assets and Rehabilitation of Industrial Undertakings (Legal Proceedings) Ordinance, 2000 (LVIII of 2000)"
    citation := "ss. 10(6)-(7), 11(1)"
    pdfFile := npaPdf
    pdfPage := 9
    verbatim := "(6) Where the Corporation wishes to sell a collateral property by inviting sealed tenders, it shall invite offers through advertisements in one English and one Urdu newspaper which are circulated widely in the city in which the property is situated or located giving not less than thirty days time after publication of advertisement for submitting offers. | (7) Where the collateral property has been sold by the Corporation under sub-section (6), the Corporation shall present a proper account of the proceeds to the Court within fifteen days from the date of the realization of the proceeds. | On the passing of the said order by the Court, the liquidator or the co-liquidator or the Official Assignee, as the case may be, shall advertise in one English and one Urdu newspaper which is circulated widely in the city in which the collateral is situated or located for the sale of the collateral within a period of thirty days subject to the order of confirmation by the High Court." }

/-- Section 10(2): judgment-debtor's 30-day cash-satisfaction window after execution order. -/
def npaCashSatisfactionTimely (execOrderDay paymentDay : Nat) : Bool :=
  withinWindow execOrderDay paymentDay 30

/-- Section 10(6): sealed-tender sale requires advertisement in 1 English + 1 Urdu
newspaper AND not less than 30 days between publication and tender submission deadline. -/
def npaSealedTenderNoticeValid (englishAd urduAd : Bool) (pubDay closeDay : Nat) : Bool :=
  englishAd && urduAd && atLeastAfter pubDay closeDay 30

/-- Section 10(7): Corporation must present account of proceeds to High Court within 15 days
from realization of proceeds. -/
def npaProceedsAccountTimely (realizationDay accountDay : Nat) : Bool :=
  withinWindow realizationDay accountDay 15

/-- Section 11(1): winding-up collateral sale advertisement (1 English + 1 Urdu newspaper)
and 30-day statutory clock from the High Court's sale order. The statutory text reads
`"shall advertise in one English and one Urdu newspaper ... for the sale of the collateral
within a period of thirty days"`, which can be read as governing the advertisement or the
advertised sale within 30 days of the order; `adOrSaleDay` denotes that 30-day deadline
event (`orderDay ≤ adOrSaleDay ≤ orderDay + 30`). -/
def npaWindingUpSaleAdTimely (englishAd urduAd : Bool) (orderDay adOrSaleDay : Nat) : Bool :=
  englishAd && urduAd && withinWindow orderDay adOrSaleDay 30

/-- **Trial, execution, tender, accounting, and winding-up clocks (ss. 4(3), 7, 10–11).** -/
theorem npaProcedural_clocks (d : Nat) :
    npaOriginalBenchValid 0 = false ∧
    npaOriginalBenchValid 1 = true ∧
    npaSuitConclusionTimely d (d + 90) = true ∧
    npaSuitConclusionTimely d (d + 91) = false ∧
    npaCashSatisfactionTimely d (d + 30) = true ∧
    npaCashSatisfactionTimely d (d + 31) = false ∧
    npaSealedTenderNoticeValid true true d (d + 29) = false ∧
    npaSealedTenderNoticeValid true true d (d + 30) = true ∧
    npaSealedTenderNoticeValid true false d (d + 30) = false ∧
    npaProceedsAccountTimely d (d + 15) = true ∧
    npaProceedsAccountTimely d (d + 16) = false ∧
    npaWindingUpSaleAdTimely true true d (d + 30) = true ∧
    npaWindingUpSaleAdTimely true true d (d + 31) = false := by
  have h90 := withinWindow_boundary d 90
  have h30 := withinWindow_boundary d 30
  have hmin30 := atLeastAfter_boundary d 30 (by decide +kernel)
  have h15 := withinWindow_boundary d 15
  exact ⟨by decide +kernel, by decide +kernel, h90.1, h90.2, h30.1, h30.2,
    by show (true && true && atLeastAfter d (d + 29) 30) = false; rw [hmin30.2]; rfl,
    by show (true && true && atLeastAfter d (d + 30) 30) = true; rw [hmin30.1]; rfl,
    by show (true && false && atLeastAfter d (d + 30) 30) = false; rfl, h15.1, h15.2,
    by show (true && true && withinWindow d (d + 30) 30) = true; rw [h30.1]; rfl,
    by show (true && true && withinWindow d (d + 31) 30) = false; rw [h30.2]; rfl⟩

def npaDeficiencyAndSyndicateText : StatutoryText :=
  { act := "Non-Performing Assets and Rehabilitation of Industrial Undertakings (Legal Proceedings) Ordinance, 2000 (LVIII of 2000)"
    citation := "ss. 12(1)-(2), 13"
    pdfFile := npaPdf
    pdfPage := 10
    verbatim := "12. Outstanding liability and entitlement of obligor:___ (1) In case the decretal amount is not satisfied after the sale of the collateral or industrial undertaking, the obligor shall remain liable for the amount remained unsatisfied under the decree. (2) In case the amount received from the sale of the collateral is in excess of the decretal amount, such excess shall be returned to the obligor after deducting necessary expenses and subject to any restriction imposed under any other law for the time being in force. 13. Inter Creditor matters:___ | the Corporation shall compensate the non-financial institution having an interest in the syndicated finance or loan facility proportionate to their registered interest in the net proceeds realised from the sale, lease or other disposition of any collateral in respect of the non-performing asset subject to the confirmation of the High Court" }

/-- Section 12(1): unsatisfied decretal deficiency remaining on the obligor after sale. -/
def npaRemainingLiability (decretalAmount saleProceeds : Nat) : Nat :=
  decretalAmount - saleProceeds

/-- Section 12(2): net surplus returned to obligor after satisfying the decree and
deducting necessary expenses (subject to any other legal restriction). -/
def npaSurplusToObligor (decretalAmount saleProceeds necessaryExpenses : Nat) : Nat :=
  (saleProceeds - decretalAmount) - necessaryExpenses

/-- Section 13: proportionate compensation to a syndicated non-financial creditor, guarded
by `0 < totalRegisteredInterest` (returns `none` if total registered interest is 0). -/
def npaSyndicatedCreditorShare (creditorInterest totalRegisteredInterest netProceeds : Nat) :
    Option Nat :=
  if 0 < totalRegisteredInterest then
    some (creditorInterest * netProceeds / totalRegisteredInterest)
  else
    none

/-- **Deficiency/surplus accounting and syndicated share bound:** when proceeds fall short
of the decree, surplus is `0` and `saleProceeds + deficiency = decretalAmount`; when
`creditorInterest ≤ totalRegisteredInterest` (`> 0`), the syndicated creditor's floor share
never exceeds `netProceeds`. -/
theorem npaAccounting_and_syndicate (dec proc exp cred tot net : Nat)
    (hshort : proc ≤ dec) (htot : 0 < tot) (hct : cred ≤ tot) :
    npaSurplusToObligor dec proc exp = 0 ∧
    npaRemainingLiability dec proc + proc = dec ∧
    (match npaSyndicatedCreditorShare cred tot net with
     | some share => share ≤ net
     | none       => False) := by
  have hzero : proc - dec = 0 := by
    induction proc generalizing dec with
    | zero => exact Nat.zero_sub dec
    | succ p ih =>
      cases dec with
      | zero => exact absurd hshort (Nat.not_succ_le_zero p)
      | succ d =>
        rw [Nat.succ_sub_succ_eq_sub]
        exact ih d (Nat.le_of_succ_le_succ hshort)
  refine ⟨?_, z_sub_add_cancel hshort, ?_⟩
  · show (proc - dec) - exp = 0
    rw [hzero]
    exact Nat.zero_sub exp
  · dsimp only [npaSyndicatedCreditorShare]
    rw [if_pos htot]
    have hmul : cred * net ≤ tot * net := Nat.mul_le_mul_right net hct
    have hdiv : cred * net / tot ≤ tot * net / tot := z_div_le_div_right tot hmul
    have heq : tot * net / tot ≤ net := by
      by_cases hle : tot * net / tot ≤ net
      · exact hle
      · have hgt : net + 1 ≤ tot * net / tot := Nat.lt_of_not_ge hle
        have hm1 : tot * (net + 1) ≤ tot * (tot * net / tot) := Nat.mul_le_mul_left tot hgt
        have hm2 : tot * (tot * net / tot) ≤ tot * net := z_mul_div_le tot (tot * net)
        have hcontra : tot * net + tot ≤ tot * net := by
          rw [Nat.mul_succ] at hm1
          exact Nat.le_trans hm1 hm2
        have hpos : tot * net < tot * net + tot := Nat.lt_add_of_pos_right htot
        exact absurd hcontra (Nat.not_le_of_gt hpos)
    exact Nat.le_trans hdiv heq

def npaOffencesPage10Text : StatutoryText :=
  { act := "Non-Performing Assets and Rehabilitation of Industrial Undertakings (Legal Proceedings) Ordinance, 2000 (LVIII of 2000)"
    citation := "s. 14(1)"
    pdfFile := npaPdf
    pdfPage := 10
    verbatim := "be punishable with imprisonment of either description for a term which may extend to one year or fine equal in value to the property or security or cheque, as the case may be, or with both and may be ordered by the High Court trying the offence to also deliver up, refund or pay within a time to be fixed by the High Court, the property or the value of the property or security or cheque so dealt with." }

def npaOffencesPage11Text : StatutoryText :=
  { act := "Non-Performing Assets and Rehabilitation of Industrial Undertakings (Legal Proceedings) Ordinance, 2000 (LVIII of 2000)"
    citation := "s. 14(2)-(4), (6)"
    pdfFile := npaPdf
    pdfPage := 11
    verbatim := "(2) Whoever knowingly made a statement which was false in material respects in an application for finance or loan pertaining to the non-performing assets | shall be guilty of an offence punishable with imprisonment of either description for a term which may extend to one year, or with fine, or with both. (3) Whoever resists or obstructs, either by himself or on behalf of the judgement debtor, through the use of force, the execution of a decree in respect of non-performing assets, shall be punishable with imprisonment which may extend to one year, or with fine, or with both. (4) Whoever dishonestly issues a cheque in respect of non-performing assets, which is dishonoured, shall be punishable with imprisonment which may extend to one year, or with fine or with both, unless he can establish, for which the burden of proof shall rest on him, that he had made arrangements with his bank to ensure that the cheque would be honoured and that the bank was at fault in not honouring the cheque. | (6) All offences under this Ordinance shall be bailable, non-cognizable and compoundable." }

/-- Section 14(1) dynamic-valuation penalty band: imprisonment up to 12 months, OR fine
equal in value to the dealt-with property/security/cheque (`assetValueRs`), OR both. -/
def npaSection14_1Band (assetValueRs : Nat) : SentenceBand :=
  { minTermMonths := 0, maxTermMonths := 12,
    minFineRs := assetValueRs, maxFineRs := some assetValueRs,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- Sections 14(2)–(4) general offence band: imprisonment up to 12 months, OR fine (no
express rupee ceiling — PPC s. 63 non-excessiveness governs), OR both. -/
def npaSection14GeneralBand : SentenceBand :=
  { minTermMonths := 0, maxTermMonths := 12, minFineRs := 0, maxFineRs := none,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- Section 14(4): dishonoured-cheque reverse-burden statutory defence succeeds iff the
accused proves BOTH that arrangements were made with the bank AND that the bank was at
fault in dishonouring the cheque. -/
def npaChequeDefenceEstablished (bankArrangementsProved bankFaultProved : Bool) : Bool :=
  bankArrangementsProved && bankFaultProved

/-- Section 14(6): procedural classification of EVERY offence under the Ordinance. -/
def npaOffencesBailable : Bool := true
def npaOffencesCognizable : Bool := false
def npaOffencesCompoundable : Bool := true

/-- **Section 14 sentencing, reverse-burden cheque defence, and procedural status.** -/
theorem npaOffences_rules :
    sentenceWithinBand (npaSection14_1Band 500000) 0 .simple 500000 = true ∧
    sentenceWithinBand (npaSection14_1Band 500000) 0 .simple 499999 = false ∧
    sentenceWithinBand (npaSection14_1Band 500000) 0 .simple 500001 = false ∧
    sentenceWithinBand npaSection14GeneralBand 12 .rigorous 0 = true ∧
    sentenceWithinBand npaSection14GeneralBand 13 .simple 0 = false ∧
    npaChequeDefenceEstablished true true = true ∧
    npaChequeDefenceEstablished true false = false ∧
    npaChequeDefenceEstablished false true = false ∧
    npaOffencesBailable = true ∧
    npaOffencesCognizable = false ∧
    npaOffencesCompoundable = true := by
  decide +kernel

def npaNonFunctioningPage11Text : StatutoryText :=
  { act := "Non-Performing Assets and Rehabilitation of Industrial Undertakings (Legal Proceedings) Ordinance, 2000 (LVIII of 2000)"
    citation := "s. 17"
    pdfFile := npaPdf
    pdfPage := 11
    verbatim := "17. Non-functioning assets:___ Notwithstanding anything contained in this Ordinance or any other law for the time being in force, where a non-performing asset or an industrial undertaking is closed and non-functioning for the last two years or more, the High Court, keeping in view the facts and circumstances of each case and the purposes of this Ordinance, may order on the application of" }

def npaNonFunctioningExplAndAppealText : StatutoryText :=
  { act := "Non-Performing Assets and Rehabilitation of Industrial Undertakings (Legal Proceedings) Ordinance, 2000 (LVIII of 2000)"
    citation := "ss. 17 Explanation, 18(1), (3)-(6)"
    pdfFile := npaPdf
    pdfPage := 12
    verbatim := "Explanation:___ For the purposes of the above period of closure it would be deemed to be sufficient for the purpose of this Ordinance that the non-periforming asset or the industrial undertaking remained closed for a total period of eighteen months out of twenty-four months. 18. Appeal:___ (1) Any person aggrieved by a decree, or an order including an order refusing to set aside a decree, or an order permitting or preventing the sale of property, or a sentence passed by a High Court may, within thirty days of such order, decree or sentence, prefer an appeal to the larger Bench of the High Court, within whose jurisdiction the order, Judgment, decree or sentence is passed: Provided that the admission of the appeal shall not perse operate as a stay, and nor shall any stay be granted therein unless the appellant deposits in cash with the High Court an amount equivalent to the amount due, or, at the discretion of the High Court, furnishes security equal in value to such amount; and in the event of a stay being granted for a part of the decretal amount only the requirement for a deposit in cash or furnishing of security shall stand reduced accordingly: Provided further that where the claim of the decree-holder is based on the default of the defendant in payment of agreed installments, the deposit shall be made or, as the case may be, the security furnished to the extent of the amount of installments in default. | (3) An appeal under sub-section (1) shall be heard by a bench of not less than two Judges and, in case the appeal is admitted, it shall be decided within ninety days from the date of admission. (4) An appeal may be preferred under this section from a decree passed ex parte. (5) No appeal, review or revision shall lie against any interlocutory order of the High Court. (6) Any person aggrieved by a final order, judgment, decree or sentence passed under the appeal before a bench of not less than two Judges may, within thirty days of such order, judgment, decree or sentence prefer an appeal to the Supreme Court." }

/-- Section 17 & Explanation: non-functioning asset closure trigger. Satisfied if the asset
or industrial undertaking has been continuously closed for `≥ 24` months ("two years or
more"), OR (Explanation) closed for a total of `≥ 18` months out of the last `24` months
(`18 ≤ closedMonthsInLast24 ≤ 24`). -/
def npaNonFunctioningClosureMet (continuousClosedMonths closedMonthsInLast24 : Nat) : Bool :=
  decide (24 ≤ continuousClosedMonths) ||
    (decide (18 ≤ closedMonthsInLast24) && decide (closedMonthsInLast24 ≤ 24))

/-- Section 18(1) provisos: mandatory cash deposit or security required before a stay may
be granted on appeal.
* Base ceiling: `installmentsInDefault` on an installment-default claim (second proviso),
  otherwise full `amountDue` (first proviso).
* Partial stay (first proviso, `"shall stand reduced accordingly"`): for a non-installment
  decree, reduced to `min stayedAmount amountDue`. Where a partial stay coincides with an
  installment-default claim (second proviso), `min stayedAmount installmentsInDefault`
  represents **one reading** (the capped-part reading); note that an alternative
  **proportional reading** of `"reduced accordingly"` would scale `installmentsInDefault`
  proportionately by `stayedAmount / amountDue`. -/
def npaRequiredStayDeposit (isInstallmentDefaultClaim isPartialStay : Bool)
    (amountDue stayedAmount installmentsInDefault : Nat) : Nat :=
  let base := if isInstallmentDefaultClaim then installmentsInDefault else amountDue
  if isPartialStay then min stayedAmount base else base

/-- Section 18(1) first proviso: mere admission of an appeal never operates as a stay; a
stay requires an express stay order backed by cash deposit or security at least equal to
`requiredDeposit`. -/
def npaStayGrantedLawful (expressStayOrdered : Bool)
    (depositOrSecurityFurnished requiredDeposit : Nat) : Bool :=
  expressStayOrdered && decide (requiredDeposit ≤ depositOrSecurityFurnished)

/-- Section 18(1), (3), (5), (6): appeal clocks, Larger Bench floor (`≥ 2` Judges), and
interlocutory bar. (Base Ordinance clocks; note s. 3 non-obstante override.) -/
def npaLargerBenchAppealTimely (orderDay appealDay : Nat) : Bool :=
  withinWindow orderDay appealDay 30

def npaLargerBenchValid (judges : Nat) : Bool := decide (2 ≤ judges)

def npaAdmittedAppealDecisionTimely (admissionDay decisionDay : Nat) : Bool :=
  withinWindow admissionDay decisionDay 90

def npaSupremeCourtAppealTimely (largerBenchFinalDay scAppealDay : Nat) : Bool :=
  withinWindow largerBenchFinalDay scAppealDay 30

def npaInterlocutoryRemedyLies : Bool := false
def npaExParteDecreeAppealable : Bool := true

/-- **18-of-24-month closure rule, stay-deposit formula, two-tier appeal clocks, ≥ 2-Judge
Larger Bench, and interlocutory bar.** -/
theorem npaClosure_and_appeals (d : Nat) :
    npaNonFunctioningClosureMet 17 17 = false ∧
    npaNonFunctioningClosureMet 12 18 = true ∧
    npaNonFunctioningClosureMet 36 24 = true ∧
    npaRequiredStayDeposit false false 50000000 10000000 2000000 = 50000000 ∧
    npaRequiredStayDeposit false true 50000000 10000000 2000000 = 10000000 ∧
    npaRequiredStayDeposit true false 50000000 10000000 2000000 = 2000000 ∧
    npaRequiredStayDeposit true true 50000000 1500000 2000000 = 1500000 ∧
    npaStayGrantedLawful false 50000000 50000000 = false ∧
    npaStayGrantedLawful true 49999999 50000000 = false ∧
    npaStayGrantedLawful true 50000000 50000000 = true ∧
    npaLargerBenchValid 1 = false ∧
    npaLargerBenchValid 2 = true ∧
    npaLargerBenchAppealTimely d (d + 30) = true ∧
    npaLargerBenchAppealTimely d (d + 31) = false ∧
    npaAdmittedAppealDecisionTimely d (d + 90) = true ∧
    npaAdmittedAppealDecisionTimely d (d + 91) = false ∧
    npaSupremeCourtAppealTimely d (d + 30) = true ∧
    npaSupremeCourtAppealTimely d (d + 31) = false ∧
    npaInterlocutoryRemedyLies = false ∧
    npaExParteDecreeAppealable = true := by
  have h30 := withinWindow_boundary d 30
  have h90 := withinWindow_boundary d 90
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    h30.1, h30.2, h90.1, h90.2, h30.1, h30.2, rfl, rfl⟩

/-! ## 10. Marriage Functions (Prohibition of Ostentatious Displays and Wasteful Expenses) Ordinance, 2000 (Ordinance No. II of 2000, amended by Act IV of 2006) -/

def mfOstentatiousAndHostMealPage2Text : StatutoryText :=
  { act := "Marriage Functions (Prohibition of Ostentatious Displays and Wasteful Expenses) Ordinance, 2000 (II of 2000)"
    citation := "ss. 3(1)-(2), 4(1)"
    pdfFile := mfPdf
    pdfPage := 2
    verbatim := "3 Prohibition of ostentatious celebrations.-(1) Subject to sub-section (2) no person celebrating his marriage or the marriage of any other person shall (a) decorate or cause to be decorated any house or building including any space appertaining thereto, street, road or other place whether owned by him or otherwise with lights or illumination; (b) explode or allow any one to explode cracker or other explosive device including firing by firearm; or (c) display or allow any one to display fire-works. (2) Nothing contained in sub-section (1) shall prohibit the use of such lights as are ordinarily necessary to light the house or any other place being the site of marriage. 4. Restriction on wasteful expenses.___(1) No person celebrating his or the marriage of any other person shall serve or allow any one to serve meals or other edibles to persons participating in the marriage in a club, hotel, restaurant, wedding hall, community centre or any other place except" }

def mfOneDishVenueAndPenaltyPage3Text : StatutoryText :=
  { act := "Marriage Functions (Prohibition of Ostentatious Displays and Wasteful Expenses) Ordinance, 2000 (II of 2000, as amended by Act IV of 2006)"
    citation := "ss. 4(1)-(2), 5, 6, 7(1)-(3)"
    pdfFile := mfPdf
    pdfPage := 3
    verbatim := "one dish, which means one salan, rice with roti and one sweet dish with hot and cold soft drinks. (2) Nothing contained in sub-section (1) shall apply to the eating of meals within the house by the members of family celebrating the marriage or the house guests. 5. Application of the Ordinance to hotels, restaurants, etc. No person owning or running a hotel, restaurant, wedding hall, community centre, or club being the site of a marriage ceremony or any caterer shall serve or allow any one to serve any meals or edibles to the persons participating in the marriage ceremony other than hot and cold soft drinks. 6. Offences. Whoever contravenes the provisions of section 3, section 4 or section 5 shall be guilty of an offence punishable with simple imprisonment for a term which may extend to one month or with fine which shall be not less than one hundred thousand rupees and not more than five hundred thousand rupees or with both. 7. Cognizance of offences.-(1) The offences under this Ordinance shall be noncognizable and no court shall take cognizance of an offence under this Ordinance except on a complaint in writing by an officer or agency as the Federal Government or a Provincial Government may, by notification in the official Gazette, appoint. (2) No court inferior to that of the Magistrate of the first class shall try an offence under this Ordinance. (3) Notwithstanding anything contained in section 32 of the Code of Criminal Procedure, 1898, (Act V of 1898) it shall be lawful for any Magistrate of the first class to pass any sentence authorized by this Ordinance even if such sentence exceeds his power under the said section 32." }

/-- Section 3(1)–(2): compliance of marriage lighting and celebratory displays. Ordinary
necessary lighting is exempt under s. 3(2); crackers/firearm firing and fireworks are
unconditionally prohibited. -/
def mfCelebrationCompliant (hasDecorativeLights lightsOnlyOrdinarilyNecessary
    hasCrackersOrFiring hasFireworks : Bool) : Bool :=
  ((!hasDecorativeLights) || lightsOnlyOrdinarilyNecessary) &&
    (!hasCrackersOrFiring) && (!hasFireworks)

/-- Menu served at a marriage ceremony. -/
structure MfMenu where
  salanCount       : Nat
  servesRiceOrRoti : Bool
  sweetDishCount   : Nat
  hasExtraEdibles  : Bool
  deriving DecidableEq, Repr

/-- Section 4(1)–(2) (as amended by Act IV of 2006, s. 2): host's serving compliance.
Family/house-guest meals eaten within the house are exempt (s. 4(2)); otherwise, at most
one dish (`salanCount ≤ 1`, `sweetDishCount ≤ 1`, rice/roti allowed, no extra edibles)
plus hot/cold soft drinks. -/
def mfHostMenuLawful (withinHouseFamilyOrHouseGuests : Bool) (m : MfMenu) : Bool :=
  withinHouseFamilyOrHouseGuests ||
    (decide (m.salanCount ≤ 1) && decide (m.sweetDishCount ≤ 1) && (!m.hasExtraEdibles))

/-- Section 5 (UNAMENDED by Act IV of 2006!): strict literal rule governing every hotel,
restaurant, wedding hall, community centre, club, or caterer — bars ALL meals or edibles
other than hot and cold soft drinks (`salanCount = 0`, `sweetDishCount = 0`, no rice/roti,
no extra edibles). -/
def mfVenueOrCatererMenuLawful (m : MfMenu) : Bool :=
  decide (m.salanCount = 0) && decide (m.sweetDishCount = 0) &&
    (!m.servesRiceOrRoti) && (!m.hasExtraEdibles)

/-- Canonical "one dish" menu expressly legalized for hosts by Act IV of 2006, s. 2. -/
def mfCanonicalOneDish : MfMenu :=
  { salanCount := 1, servesRiceOrRoti := true, sweetDishCount := 1, hasExtraEdibles := false }

/-- **Statutory drafting clash (Act IV of 2006 omission to amend s. 5):** the canonical
"one dish" menu (`1 salan + rice with roti + 1 sweet dish`) served at a wedding hall is
**lawful for the host under amended s. 4(1)** yet **literally unlawful for the wedding
hall or caterer under unamended s. 5**; only drinks-only menus satisfy s. 5. -/
theorem mf_oneDish_host_vs_venue_conflict :
    mfCelebrationCompliant true true false false = true ∧
    mfCelebrationCompliant true false false false = false ∧
    mfCelebrationCompliant false false true false = false ∧
    mfHostMenuLawful false mfCanonicalOneDish = true ∧
    mfVenueOrCatererMenuLawful mfCanonicalOneDish = false ∧
    mfHostMenuLawful true ⟨5, true, 3, true⟩ = true ∧
    mfVenueOrCatererMenuLawful ⟨0, false, 0, false⟩ = true := by
  decide +kernel

/-- Section 6 penalty band: **simple imprisonment only** (`≤ 1` month), OR fine from
Rs. 100,000 to Rs. 500,000, OR both. -/
def mfPenaltyBand : SentenceBand :=
  { minTermMonths := 0, maxTermMonths := 1, minFineRs := 100000, maxFineRs := some 500000,
    reqKind := .simpleOnly, mode := .eitherOrBoth }

/-- Section 7(1)–(2): offences are non-cognizable, require a written complaint by a
Government-notified officer or agency, and cannot be tried by a court inferior to a
Magistrate of the First Class. -/
def mfOffenceCognizable : Bool := false

def mfCognizancePermitted (writtenComplaintByNotifiedOfficerOrAgency : Bool) : Bool :=
  writtenComplaintByNotifiedOfficerOrAgency

/-- **Section 6 simple-imprisonment-only & Rs. 100k–500k fine band, and s. 7 status:**
rigorous imprisonment of even 1 month is illegal; fine below Rs. 100,000 or above
Rs. 500,000 is illegal. -/
theorem mfPenalty_and_cognizance :
    sentenceWithinBand mfPenaltyBand 1 .simple 0 = true ∧
    sentenceWithinBand mfPenaltyBand 1 .rigorous 0 = false ∧
    sentenceWithinBand mfPenaltyBand 2 .simple 0 = false ∧
    sentenceWithinBand mfPenaltyBand 0 .simple 99999 = false ∧
    sentenceWithinBand mfPenaltyBand 0 .simple 100000 = true ∧
    sentenceWithinBand mfPenaltyBand 0 .simple 500000 = true ∧
    sentenceWithinBand mfPenaltyBand 0 .simple 500001 = false ∧
    sentenceWithinBand mfPenaltyBand 1 .simple 500000 = true ∧
    mfOffenceCognizable = false ∧
    mfCognizancePermitted false = false ∧
    mfCognizancePermitted true = true := by
  decide +kernel

/-! ## 11. Export Development Fund Act, 1999 (Act No. VI of 1999, amended 2022 & 2026) -/

def edfFundAndEstimatesText : StatutoryText :=
  { act := "Export Development Fund Act, 1999 (VI of 1999, as amended by Finance Act, 2022)"
    citation := "s. 3(3)-(4)"
    pdfFile := edfPdf
    pdfPage := 4
    verbatim := "(3) Each year, the Principal Accounting Officer (PAO) with the approval of the Board, shall prepare annual estimates of receipts into and plan-based payments out of the Fund and shall submit the same to the Finance Division, by end of April, for inclusion in the Annual Budget Statement. (4) The Fund shall be non-lapsable and shall be maintained in the Public Account of the Federation, in accordance with the provisions of the Public Finance Management Act, 2019, and the Rules, Regulations and Procedures made thereunder." }

/-- Section 3(3): annual estimates for the budget cycle whose deadline falls in
`budgetPrepYear` must be approved by the Board and submitted by the PAO to the Finance
Division on or before April 30 (`submitDate ≤ Apr 30`). The statute states an upper
deadline only (`"by end of April"`), with no Jan 1 lower cut-off — early submission (e.g.,
15 Dec of the preceding year) is timely. -/
def edfAnnualEstimatesTimely (boardApproved : Bool) (budgetPrepYear : Nat)
    (submitDate : Date) : Bool :=
  boardApproved && Date.onOrBefore submitDate ⟨budgetPrepYear, 4, 30⟩

/-- Section 3(4): the Fund is non-lapsable at financial year-end. -/
def edfFundLapsesAtYearEnd : Bool := false

/-- **April 30 estimates deadline (no invented Jan 1 lower bound) and non-lapsability.** -/
theorem edfFund_estimates_and_nonLapsable :
    edfAnnualEstimatesTimely true 2026 ⟨2025, 12, 15⟩ = true ∧
    edfAnnualEstimatesTimely true 2026 ⟨2026, 4, 30⟩ = true ∧
    edfAnnualEstimatesTimely true 2026 ⟨2026, 5, 1⟩ = false ∧
    edfAnnualEstimatesTimely false 2026 ⟨2026, 4, 15⟩ = false ∧
    edfFundLapsesAtYearEnd = false := by
  decide +kernel

def edfBoardPage5Text : StatutoryText :=
  { act := "Export Development Fund Act, 1999 (VI of 1999, as amended by Act XI of 2026)"
    citation := "s. 5(1)(a)-(k)"
    pdfFile := edfPdf
    pdfPage := 5
    verbatim := "5. Board of Administrators of Export Development Fund. -(1) There shall be a Board of Administrators, to be appointed by the Federal Government. consisting of the following members, namely:- (a) top four exporters based on previous three years data Member (b) one top non-textile and apparel exporter based on previous three-year data Member (c) one each from the Agriculture, IT, and industry sectors to be nominated by the Division to which business of this Act stands allocated Members (d) Chairperson of Pakistan Business Council Member (e) President of Federation of Pakistan Chamber of Commerce and Industry Member (f) Secretary of the Division to which the business of Finance is allocated or his representative not below BPS-21 Member (g) Secretary of the Division to which the business of Commerce is allocated or his representative not below BS-21 Member (h) Secretary of the Division to which the business of National Food Security & Research is allocated or his representative not below BS-21 Member (i) Secretary of the Division concerned to which the business of Industries and Production is allocated or his representative not below BS-21 Member (j) Chief Executive, Trade Development Authority of Pakistan Member (k) Executive Director, Export Development Fund Member" }

def edfBoardPage6Text : StatutoryText :=
  { act := "Export Development Fund Act, 1999 (VI of 1999, as amended by Act XI of 2026)"
    citation := "s. 5(1) provisos, 5(2)-(5)"
    pdfFile := edfPdf
    pdfPage := 6
    verbatim := "Provided further that one of the three members nominated under clause (c) shall be from the Small and Medium Enterprises (SME): Provided also that exporters nominated under clause (c) shall not be amongst the sectors represented in paragraphs (a) and (b). (2) The Chairman of the Board shall be appointed by the Federal Government from amongst the private members. (3) The Secretary to the Board shall be appointed by the Board from amongst its’ members. (4) The Federal Government may appoint additional members as and when considered necessary provided that the majority of the Board members shall be from private sector. (5) Meeting of the Board shall be presided over by the Chairman and, in his absence, by a private member elected by the Board." }

/-- Section 5(1) (as substituted by Act XI of 2026, s. 3): baseline private-sector members =
4 top exporters (3-year data) + 1 top non-textile/apparel exporter (3-year data) +
3 nominated Agriculture/IT/Industry members + Chairperson PBC + President FPCCI = 10. -/
def edfBasePrivateMembers : Nat := 4 + 1 + 3 + 1 + 1

/-- Section 5(1)(f)–(k): baseline public-sector members = 4 Federal Secretaries (or
representatives not below BPS-21) + Chief Executive TDAP + Executive Director EDF = 6. -/
def edfBasePublicMembers : Nat := 4 + 1 + 1

def edfBaseTotalMembers : Nat := edfBasePrivateMembers + edfBasePublicMembers

/-- Section 5(1)(f)–(i): minimum pay scale for a Federal Secretary's representative is
BPS-21 (`repBps ≥ 21`). -/
def edfSecretaryRepQualified (isSecretaryItself : Bool) (repBps : Nat) : Bool :=
  isSecretaryItself || decide (21 ≤ repBps)

/-- Section 5(1) second & third provisos: among the 3 clause-(c) nominees (Agriculture, IT,
Industry), at least 1 must be from SMEs (`smeCount ≥ 1`), and none may belong to sectors
already represented under clauses (a) and (b). -/
def edfClauseCNomineesValid (smeCount : Nat) (nonOverlappingWithAB : Bool) : Bool :=
  decide (1 ≤ smeCount) && decide (smeCount ≤ 3) && nonOverlappingWithAB

/-- Section 5(2) & (5): the Chairman must be appointed from amongst the private members,
and in the Chairman's absence a meeting is presided over by a private member elected by
the Board. (In the official PDF, s. 8(1) prints `"Every meeting of the Board shall be
presided over by the Chairman. [* * * * * * *]"` with footnote `"Omitted by Act No. XI of
2026, ss. 6, 7 and 8."`, while substituted s. 5(5) enacts the absent-Chairman rule.) -/
def edfPresidingMemberEligible (isPrivateMember : Bool) : Bool := isPrivateMember

/-- Section 5(4): when the Federal Government appoints `addPrivate` additional private
members and `addPublic` additional public members, the Board remains lawful iff a strict
majority of total members is from the private sector. -/
def edfPrivateMajorityHolds (addPrivate addPublic : Nat) : Bool :=
  hasStrictMajority (edfBasePrivateMembers + addPrivate)
    (edfBaseTotalMembers + addPrivate + addPublic)

/-- **EDF Board composition (`10` private + `6` public = `16`), BPS-21 floor, private
presiding rule, and exact private-majority invariant (`addPublic < 4 + addPrivate`).** -/
theorem edfBoard_composition_and_majority (addPriv addPub : Nat) :
    edfBasePrivateMembers = 10 ∧
    edfBasePublicMembers = 6 ∧
    edfBaseTotalMembers = 16 ∧
    edfPrivateMajorityHolds 0 0 = true ∧
    edfPrivateMajorityHolds 0 3 = true ∧
    edfPrivateMajorityHolds 0 4 = false ∧
    edfSecretaryRepQualified false 20 = false ∧
    edfSecretaryRepQualified false 21 = true ∧
    edfClauseCNomineesValid 1 true = true ∧
    edfClauseCNomineesValid 0 true = false ∧
    edfPresidingMemberEligible false = false ∧
    edfPresidingMemberEligible true = true ∧
    edfPrivateMajorityHolds addPriv addPub = decide (addPub < 4 + addPriv) := by
  refine ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    rfl, rfl, ?_⟩
  dsimp only [edfPrivateMajorityHolds, hasStrictMajority, edfBasePrivateMembers,
    edfBasePublicMembers, edfBaseTotalMembers]
  have hpos : 0 < 16 + addPriv + addPub := by
    have h1 : 1 ≤ 16 := by decide +kernel
    exact Nat.le_trans h1 (Nat.le_trans (z_le_add_right 16 addPriv) (z_le_add_right (16 + addPriv) addPub))
  rw [decide_eq_true hpos]
  show decide (16 + addPriv + addPub < 2 * (10 + addPriv)) = decide (addPub < 4 + addPriv)
  have hrew : 2 * (10 + addPriv) = (4 + addPriv) + (16 + addPriv) := by
    rw [Nat.mul_add, Nat.two_mul addPriv]
    have h20 : 2 * 10 = 4 + 16 := by decide +kernel
    rw [h20, Nat.add_assoc 4 16 (addPriv + addPriv)]
    rw [← Nat.add_assoc 16 addPriv addPriv]
    rw [Nat.add_comm (16 + addPriv) addPriv]
    rw [← Nat.add_assoc 4 addPriv (16 + addPriv)]
  rw [hrew, Nat.add_comm (16 + addPriv) addPub]
  by_cases h : addPub < 4 + addPriv
  · rw [decide_eq_true (Nat.add_lt_add_right h (16 + addPriv)), decide_eq_true h]
  · have hneg : ¬ (addPub + (16 + addPriv) < (4 + addPriv) + (16 + addPriv)) :=
      fun hlt => h (z_lt_of_add_lt_add_right hlt)
    rw [decide_eq_false hneg, decide_eq_false h]

def edfMeetingsText : StatutoryText :=
  { act := "Export Development Fund Act, 1999 (VI of 1999, as amended by Act XI of 2026)"
    citation := "s. 8(2)-(6)"
    pdfFile := edfPdf
    pdfPage := 7
    verbatim := "(2) Four members of the Board shall constitute quorum for a meeting of the Board. (3) The date, time and place of the meeting shall be notified not less than a week in advance and in case of emergent nature meeting, the meeting may be held on short notice. (4) At least two meetings of the Board shall be held every year commencing on the 1st day of July and terminating on the 30th day of June. (5) All disputed questions at any meeting of the Board shall be decided by a majority of the members present at the meeting and the Chairman shall have a casting vote. (6) Any business, which may be necessary for the Board to transact urgently, may be carried out by circulation among all its members and any proposal so circulated and approved by the majority of the members shall require the approval of the Chairman." }

/-- Section 8(2): quorum is 4 Board members (`4 ≤ present`). -/
def edfQuorumMet (presentMembers : Nat) : Bool := decide (4 ≤ presentMembers)

/-- Section 8(3): meeting notice requires at least 7 days (`a week`) UNLESS it is an
emergent-nature meeting (short notice permitted, chronologically `noticeDay ≤ meetingDay`). -/
def edfMeetingNoticeValid (emergent : Bool) (noticeDay meetingDay : Nat) : Bool :=
  if emergent then decide (noticeDay ≤ meetingDay) else atLeastAfter noticeDay meetingDay 7

/-- Section 8(4): at least 2 meetings per financial year (1 July – 30 June). -/
def edfAnnualMeetingsCompliant (meetingsInFY : Nat) : Bool := decide (2 ≤ meetingsInFY)

/-- Section 8(5): all disputed questions at a Board meeting are decided by a **majority of
the members present** at the meeting (NOT merely a majority of votes cast), with the
Chairman's casting vote on equality of deliberative votes (`votesFor = votesAgainst`)
carrying the resolution iff `votesFor + 1` achieves a strict majority of `membersPresent`.
Deliberative votes satisfy `votesFor + votesAgainst ≤ membersPresent` (abstentions remain
part of `membersPresent` and therefore count against reaching `membersPresent < 2 * votesFor`). -/
def edfMeetingResolutionPasses (membersPresent votesFor votesAgainst : Nat)
    (chairCastingFor : Bool) : Bool :=
  decide (votesFor + votesAgainst ≤ membersPresent) &&
    (hasStrictMajority votesFor membersPresent ||
      (decide (votesFor = votesAgainst) && chairCastingFor &&
        hasStrictMajority (votesFor + 1) membersPresent))

/-- Section 8(6): urgent business by circulation passes iff circulated to ALL members,
approved by a strict majority of ALL Board members, AND approved by the Chairman. -/
def edfCirculationPasses (circulatedToAll : Bool) (approvingMembers totalMembers : Nat)
    (chairApproved : Bool) : Bool :=
  circulatedToAll && hasStrictMajority approvingMembers totalMembers && chairApproved

/-- **EDF meeting quorum (`4`), 7-day notice (emergent carve-out), ≥ 2 meetings/FY,
majority-of-members-present voting (with abstention effect and casting vote), and
dual-approval circulation rule.** -/
theorem edfMeetings_rules (d : Nat) :
    edfQuorumMet 3 = false ∧
    edfQuorumMet 4 = true ∧
    4 ≤ edfBaseTotalMembers ∧
    edfMeetingNoticeValid false d (d + 6) = false ∧
    edfMeetingNoticeValid false d (d + 7) = true ∧
    edfMeetingNoticeValid true d (d + 1) = true ∧
    edfAnnualMeetingsCompliant 1 = false ∧
    edfAnnualMeetingsCompliant 2 = true ∧
    edfMeetingResolutionPasses 10 6 4 false = true ∧
    edfMeetingResolutionPasses 10 4 3 false = false ∧
    edfMeetingResolutionPasses 10 4 3 true = false ∧
    edfMeetingResolutionPasses 10 5 5 true = true ∧
    edfMeetingResolutionPasses 10 5 5 false = false ∧
    edfMeetingResolutionPasses 10 4 4 true = false ∧
    edfMeetingResolutionPasses 9 4 4 true = true ∧
    edfMeetingResolutionPasses 0 0 0 true = false ∧
    edfCirculationPasses true 9 16 true = true ∧
    edfCirculationPasses true 8 16 true = false ∧
    edfCirculationPasses true 9 16 false = false ∧
    edfCirculationPasses false 16 16 true = false := by
  have hmin7 := atLeastAfter_boundary d 7 (by decide +kernel)
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, hmin7.2, hmin7.1,
    decide_eq_true (Nat.le_succ d), by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

def edfAnnualReportAndResidualText : StatutoryText :=
  { act := "Export Development Fund Act, 1999 (VI of 1999)"
    citation := "ss. 20(1)-(2), 21(1)"
    pdfFile := edfPdf
    pdfPage := 8
    verbatim := "20. Submission of annual reports.-(1) As soon as possible, an annual report on the conduct of its affairs shall be submitted by the Board to the Federal Government after the end of the every financial year but before the last day of December next following during the year. (2) A copy of the report referred to in sub-section (1) together with a copy of the audit report referred to in section 18 shall be placed by the Federal Government before the National Assembly. | 21. Officers and servants, etc to be public servants.-(1) The Chairman, members, officers and servants of the Board and Committee shall, when acting or purporting to act, in pursuance of any of the provisions of this Act, be deemed to be public servants within the meaning of section 21 of the Pakistan Penal Code (Act XLV of 1860)." }

/-- Section 20(1): annual report must be submitted strictly AFTER the end of the financial
year (`30 June` of `fyEndYear`) and strictly BEFORE the last day of December (`31 December`
of `fyEndYear`), so `1 July` through `30 December` inclusive. (Note that s. 21(1) refers
to `"the Board and Committee"`, while in the official PDF ss. 9–12 are each printed as
`"[* * * * * * *]"` with footnote `"Omitted by Act No. XI of 2026, ss. 6, 7 and 8."` and
s. 7(f) empowers the Board to `"appoint committees"`.) -/
def edfAnnualReportTimely (fyEndYear : Nat) (submitDate : Date) : Bool :=
  Date.strictlyBefore ⟨fyEndYear, 6, 30⟩ submitDate &&
    Date.strictlyBefore submitDate ⟨fyEndYear, 12, 31⟩

/-- **Annual report window (`1 July` to `30 December` inclusive; `30 June` and `31 December`
both excluded by strict wording `"after the end ... but before the last day of December"`).** -/
theorem edfAnnualReport_window :
    edfAnnualReportTimely 2025 ⟨2025, 6, 30⟩ = false ∧
    edfAnnualReportTimely 2025 ⟨2025, 7, 1⟩ = true ∧
    edfAnnualReportTimely 2025 ⟨2025, 12, 30⟩ = true ∧
    edfAnnualReportTimely 2025 ⟨2025, 12, 31⟩ = false := by
  decide +kernel

/-! ## 12. Pakistan Fish Inspection and Quality Control Act, 1997 (Act No. XXXV of 1997) -/

def fishRegistrationAndGlitchText : StatutoryText :=
  { act := "Pakistan Fish Inspection and Quality Control Act, 1997 (XXXV of 1997)"
    citation := "ss. 3(1)-(2), 4(1)-(2)"
    pdfFile := fishPdf
    pdfPage := 3
    verbatim := "3. Registration of fish processing plants, etc.-(1) No fish processing plant shall process fish andfish products unless it is registered with the registration authority. (2) The registration authority may, on receipt of an application from a fish processing plant, on payment of such fees and conditions as may be prescribed, issue a certificate of registration. 4. Registration of fish exporters.-(1) No person shall export fish or fishery products unless he isregistered with the registration authority. (2) The registration authority may, on receipt of an application from a fish processing plant, on payment of such fees and conditions as may be prescribed, issue a certificate of registration." }

def fishCommitteeArrestAndDiseaseText : StatutoryText :=
  { act := "Pakistan Fish Inspection and Quality Control Act, 1997 (XXXV of 1997)"
    citation := "ss. 5(1), 6(2), 8"
    pdfFile := fishPdf
    pdfPage := 4
    verbatim := "5. Constitution and functions of Inspection Committee.-(1) The Federal Government shall constitute an Inspection Committee consisting of one representative each of the Export Promotion Bureau, the Marine Fisheries Department and a broad based trade association of fish processing plants. | (2) A Fishery Officer may, without any order from a Magistrate and without a warrant, arrest any person operating a fish processing plant without a valid registration granted under section 3. | 8. Handling of fish and fishery products.-No Person who is suffering from leprosy, tuberculoses,polio or such other contagious diseases as" }

/-- Section 5(1): Inspection Committee comprises exactly 3 members (1 Export Promotion
Bureau + 1 Marine Fisheries Department + 1 broad-based trade association of fish
processing plants). -/
def fishInspectionCommitteeSize : Nat := 1 + 1 + 1

/-- Section 6(2): a Fishery Officer's warrantless arrest power applies specifically to
operating a fish processing plant without a valid s. 3 registration. -/
def fishWarrantlessArrestAuthorized (operatingProcessingPlant hasValidSec3Registration : Bool) :
    Bool :=
  operatingProcessingPlant && (!hasValidSec3Registration)

/-- Section 8: any person suffering from leprosy, tuberculosis, polio, or another
Gazette-notified contagious disease is barred from handling/processing fish or working in
a fish processing/packing plant. -/
def fishHandlerEligible (hasLeprosy hasTuberculosis hasPolio hasNotifiedContagiousDisease : Bool) :
    Bool :=
  (!hasLeprosy) && (!hasTuberculosis) && (!hasPolio) && (!hasNotifiedContagiousDisease)

/-- **Drafting anomaly in s. 4(2):** under `"4. Registration of fish exporters"`, s. 4(2)
verbatim copies s. 3(2) (`"on receipt of an application from a fish processing plant"`)
instead of `"from a fish exporter"`. -/
def fishSec4_2NamedApplicant : String := "fish processing plant"
def fishSec4_1RegulatedSubject : String := "fish exporter"

/-- **3-member Inspection Committee, warrantless arrest gate, disease bar, and s. 4(2)
copy-paste anomaly.** -/
theorem fishGovernance_gates_and_anomaly :
    fishInspectionCommitteeSize = 3 ∧
    fishWarrantlessArrestAuthorized true false = true ∧
    fishWarrantlessArrestAuthorized true true = false ∧
    fishWarrantlessArrestAuthorized false false = false ∧
    fishHandlerEligible false false false false = true ∧
    fishHandlerEligible true false false false = false ∧
    fishHandlerEligible false true false false = false ∧
    fishHandlerEligible false false true false = false ∧
    fishHandlerEligible false false false true = false ∧
    fishSec4_2NamedApplicant ≠ fishSec4_1RegulatedSubject := by
  decide +kernel

def fishPenaltiesAndCognizanceText : StatutoryText :=
  { act := "Pakistan Fish Inspection and Quality Control Act, 1997 (XXXV of 1997)"
    citation := "ss. 11, 12(1)-(3), (5)"
    pdfFile := fishPdf
    pdfPage := 5
    verbatim := "11.Cognizance of offence.-No Court shall take Cognizance of any offence under this Act, exceptupon a complaint in writing made by an Officer authorized by the Federal Government in this behalf. 12.Penalties.-(1) Whoever contravenes, or attempts to contravene, any provision of this Act or the rules shall, without prejudice to any other penalty to which he may be liable, be punished- (i) on a first conviction with fine which may extend to fifty thousand rupees; (ii) on a second conviction to a fine which may extend to one hundred thousand rupees; (iii) on a third conviction to a fine which may extend to two hundred thousand rupees; and (iv) for any subsequent conviction with imprisonment for a term which may extend to one year or with fine which may extend to three hundred thousand rupees. (2) No Court inferior to that of a Magistrate of the first class shall try an offence punishable underthis Act and notwithstanding anything contained in the Code of Criminal Procedure, 1898 (Act V of 1898), it shall be lawful for the Magistrate trying an offence under this Act to pass any sentence authorized by this Act. (3) Any export of fish or fishery products which is not accompanied by a valid certificate of quality and origin, shall be detained, confiscated or disposed of by the Marine Fisheries Department, in such manner as may be prescribed. | (5) Whoever attempts to contravene, or abets the contravention of, any provision of this Act or the rules shall be deemed to have contravene the provisions of this Act or the rules." }

/-- Section 12(1) 4-tier escalating conviction ladder (for `convictionNumber ≥ 1`; returns
`none` for `0` convictions):
* 1st conviction: fine ≤ Rs. 50,000 (`fineOnly`).
* 2nd conviction: fine ≤ Rs. 100,000 (`fineOnly`).
* 3rd conviction: fine ≤ Rs. 200,000 (`fineOnly`).
* 4th or subsequent conviction: imprisonment ≤ 12 months **OR** fine ≤ Rs. 300,000
  (`eitherOnly` — s. 12(1)(iv) literally omits `"or with both"`!). -/
def fishPenaltyBand (convictionNumber : Nat) : Option SentenceBand :=
  match convictionNumber with
  | 0 => none
  | 1 =>
      some { minTermMonths := 0, maxTermMonths := 0, minFineRs := 0, maxFineRs := some 50000,
             reqKind := .eitherDescription, mode := .fineOnly }
  | 2 =>
      some { minTermMonths := 0, maxTermMonths := 0, minFineRs := 0, maxFineRs := some 100000,
             reqKind := .eitherDescription, mode := .fineOnly }
  | 3 =>
      some { minTermMonths := 0, maxTermMonths := 0, minFineRs := 0, maxFineRs := some 200000,
             reqKind := .eitherDescription, mode := .fineOnly }
  | _ =>
      some { minTermMonths := 0, maxTermMonths := 12, minFineRs := 0, maxFineRs := some 300000,
             reqKind := .eitherDescription, mode := .eitherOnly }

def fishSentenceLegal (convictionNumber termMonths : Nat) (kind : ImprisonmentKind)
    (fineRs : Nat) : Bool :=
  match fishPenaltyBand convictionNumber with
  | none   => false
  | some b => sentenceWithinBand b termMonths kind fineRs

/-- Section 11: cognizance requires written complaint by a Federal-Government-authorized
officer. Section 12(3): export without valid certificate of quality and origin is subject
to detention/confiscation/disposal. -/
def fishCognizancePermitted (writtenComplaintByAuthorizedOfficer : Bool) : Bool :=
  writtenComplaintByAuthorizedOfficer

def fishExportCleared (hasValidQualityAndOriginCert : Bool) : Bool :=
  hasValidQualityAndOriginCert

/-- **Four-tier escalating fine ladder, zero-conviction guard, no imprisonment on
convictions 1–3, and exclusive "imprisonment OR fine (not both)" on 4th+ conviction.** -/
theorem fishPenalties_ladder :
    fishPenaltyBand 0 = none ∧
    fishSentenceLegal 1 0 .simple 50000 = true ∧
    fishSentenceLegal 1 0 .simple 50001 = false ∧
    fishSentenceLegal 1 1 .simple 0 = false ∧
    fishSentenceLegal 2 0 .simple 100000 = true ∧
    fishSentenceLegal 2 0 .simple 100001 = false ∧
    fishSentenceLegal 3 0 .simple 200000 = true ∧
    fishSentenceLegal 3 1 .simple 0 = false ∧
    fishSentenceLegal 4 12 .rigorous 0 = true ∧
    fishSentenceLegal 4 0 .simple 300000 = true ∧
    fishSentenceLegal 4 12 .simple 300000 = false ∧
    fishSentenceLegal 4 13 .simple 0 = false ∧
    fishCognizancePermitted false = false ∧
    fishExportCleared false = false := by
  decide +kernel

def fishRevisionClockText : StatutoryText :=
  { act := "Pakistan Fish Inspection and Quality Control Act, 1997 (XXXV of 1997)"
    citation := "s. 15(1)-(2)"
    pdfFile := fishPdf
    pdfPage := 6
    verbatim := "15.Revision.-(1) Any person aggrieved by an order passed by the Inspection Committee may apply for revision to the Federal Government within thirty days from the date of issue of such order and the decision of the Federal Government thereon shall be final. (2) The Federal Government may, on receipt of an application under sub-section (1) above, stay the operation of the order of the Committee till the disposal of the application." }

/-- Section 15(1): 30-day revision clock from date of issue of an Inspection Committee
order to the Federal Government (decision final; note no statutory day-count is fixed in
the Act for first-tier appeals under s. 5(2)(b), left to s. 18(2)(e) rules). -/
def fishRevisionTimely (orderIssueDay revisionDay : Nat) : Bool :=
  withinWindow orderIssueDay revisionDay 30

/-- **30-day Federal Government revision clock.** -/
theorem fishRevision_clock (d : Nat) :
    fishRevisionTimely d (d + 30) = true ∧
    fishRevisionTimely d (d + 31) = false ∧
    (∀ a, a < d → fishRevisionTimely d a = false) := by
  have h30 := withinWindow_boundary d 30
  exact ⟨h30.1, h30.2, fun a ha => withinWindow_before_trigger ha⟩

/-! ## 13. National Fund for Cultural Heritage Act, 1994 (Act No. VIII of 1994, amended 2002) -/

def nfchFundAndBoardPage3Text : StatutoryText :=
  { act := "National Fund for Cultural Heritage Act, 1994 (VIII of 1994, as amended by Ord. LXXXVII of 2002)"
    citation := "ss. 5(2), 6(1)(a)-(f)"
    pdfFile := nfchPdf
    pdfPage := 3
    verbatim := "(2) The amount credited to the Fund shall not lapse at the end of a financial year and shall be available for utilization at any time. 6. Board of Governors.- (1) The management, overall control and supervision of the affairs of the Fund shall vest in a Board of Governors consisting of the following members, namely:- (a) Federal Minister-in-charge of, Ministry of Minorities, Culture, Sports, Tourism and Youth Affairs………… Patron/Chairman. (b) Secretary, Ministry of Minorities, Culture, Sports, Tourism and Youth Affairs………………………….. Member/Treasurer. (c) Joint Secretary (Culture), Ministry of Minorities, Culture, Sports, Tourism and Youth Affairs………………….. Member/Secretary. (d) Finance Advisor (Culture), Ministry of Finance…….. Member. (e) Director General, Federal Department of Archaeology and Museums………………………………………………… Member. (f) Ten eminent professionals in the field of Archaeology and National Heritage from private sector nominated by the Federal Government…………………………………………. Members." }

def nfchTermVacancyAndTaxPage4Text : StatutoryText :=
  { act := "National Fund for Cultural Heritage Act, 1994 (VIII of 1994)"
    citation := "ss. 6(2)-(3), 7"
    pdfFile := nfchPdf
    pdfPage := 4
    verbatim := "(2) The Members of the Board, other than ex-officio members, shall hold office for a term of three years or for such period as may be determined by the Federal Government and shall be eligible for re-appointment. (3) No act or proceedings of the Board shall be invalid merely on the ground of the existence of a vacancy in, or a defect in the constitution of, the Board. | 7. Exemption from tax. Notwithstanding anything contained in the Income Tax Ordinance, 1979 (XXXI of 1979), all contributions and donations to the Fund shall be exempt from levy of tax." }

/-- Section 6(1) (as substituted by Ord. LXXXVII of 2002, s. 2): 5 ex-officio official
members (Minister, Secretary, Joint Secretary Culture, Finance Advisor Culture, DG
Archaeology & Museums) + 10 nominated private-sector professionals = 15 members.
(No numeric quorum is enacted in the Act; procedure is left to s. 9 rules.) -/
def nfchExOfficioMembers : Nat := 5
def nfchPrivateMembers : Nat := 10
def nfchTotalBoardMembers : Nat := nfchExOfficioMembers + nfchPrivateMembers

/-- Section 6(2): default term of non-ex-officio members is 3 years, unless the Federal
Government determines another period (`federalOverrideYears`); eligible for re-appointment. -/
def nfchNonExOfficioTermYears (federalOverrideYears : Option Nat) : Nat :=
  match federalOverrideYears with
  | none   => 3
  | some y => y

def nfchReappointmentEligible : Bool := true
def nfchVacancyInvalidatesProceedings : Bool := false
def nfchFundLapsesAtYearEnd : Bool := false

/-- Section 7: all contributions and donations **to the Fund** are exempt from levy of tax
notwithstanding the Income Tax Ordinance, 1979 (`taxablePortion = 0`).
**Scope note (Fund vs. donor):** s. 7 exempts contributions and donations *to the Fund*
(the donated receipts / Fund-level levy) from tax; whether a donor separately receives a
deduction or tax credit against the donor's own taxable income — and the post-2001
interaction with the Income Tax Ordinance, 2001 (which replaced the 1979 Ordinance) — is
governed by the applicable income-tax statute rather than enacted in s. 7 itself. -/
def nfchTaxableDonationAmount (_donationRs : Nat) : Nat := 0

/-- **NFCH Board composition (`15` members, exact `2/3` private share), 3-year default term,
vacancy-savings, non-lapsability, and 100% donation tax exemption.** -/
theorem nfch_governance_and_tax (d : Nat) :
    nfchTotalBoardMembers = 15 ∧
    nfchPrivateMembers * 3 = 2 * nfchTotalBoardMembers ∧
    hasStrictMajority nfchPrivateMembers nfchTotalBoardMembers = true ∧
    nfchNonExOfficioTermYears none = 3 ∧
    nfchNonExOfficioTermYears (some 5) = 5 ∧
    nfchReappointmentEligible = true ∧
    nfchVacancyInvalidatesProceedings = false ∧
    nfchFundLapsesAtYearEnd = false ∧
    nfchTaxableDonationAmount d = 0 := by
  exact ⟨rfl, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 14. National Archives Act, 1993 (Act No. VI of 1993, amended by Act XXIX of 2026) -/

def archBoardAndTransferPage4Text : StatutoryText :=
  { act := "National Archives Act, 1993 (VI of 1993, as amended by Act XXIX of 2026)"
    citation := "ss. 4(1), 5"
    pdfFile := archPdf
    pdfPage := 4
    verbatim := "4. Advisory Board.- (1) there shall be established an Advisory Board consisting of a Chairman, the Director General and not more than fifteen other members, of whom two shall be members of Parliament, as may be appointed by the Prime Minister. | 5. Transfer of public records to National Archives.-Any non-current public records which are more than five years old including records of defunct agencies, shall be transferred to the National Archives for management and preservation:" }

def archProvisosDestructionAccessPenaltyPage5Text : StatutoryText :=
  { act := "National Archives Act, 1993 (VI of 1993, as amended by Act XXIX of 2026)"
    citation := "ss. 5 proviso, 6, 7(1)-(2), 8(1)-(2), 9"
    pdfFile := archPdf
    pdfPage := 5
    verbatim := "Provided that the Secretary of the Administrative Division in consultation with the Director General may withhold the transfer of any such records to the National Archives for such period or periods as may be prescribed. 6. Public records to be surrendered on demand.-Any person in possession of public records, whether such possession is authorised or unauthorised, shall on the demand of the Director General in writing deposit them with the National Archives: Provided that any public records exempted under section 5 from being transferred to the National Archives shall not be required to be so deposited: Provided further that nothing contained in this section shall be deemed to apply to any public records which may be legally in the possession of any person otherwise than in his capacity of an officer or employee of a public office. 7. Public records not to be destroyed or disposed of without the authority of the Director General.- (1) No person or officer shall, without the consent of the Director General, destroy or otherwise dispose of, or authorise the destruction or disposal of, any public records which are in his possession or under his control. (2) The Director General may, with the approval of a Committee consisting of the Director General, one departmental representative and two academicians nominated by the Secretary of the Administrative Division authorise the destruction of any specified classes of public records. 8. Access to public records.- (1) Public records referred to in sub-clause (i) of clause (e) of section 2 shall be made available to the public for the purposes of reference or research after twenty years of their creation: Provided that public records having a bearing on national security, including the records of the intelligence agencies, shall be made available within twenty years of their creation unless on a reference from the Secretary of the Administrative Division a Committee headed by Cabinet Secretary and including such members as may be appointed by the Minister-in-charge may decide to exempt any record on grounds of national security from the provisions of this sub-section. (2) Access to other public records specified in sub-clause (ii) of clause (e) of section 2 shall be allowed in accordance with the conditions and deposit of fee prescribed in rules made under this Act. 9. Penalty.-Whoever contravenes the provisions of section 6 or section 7 shall be punishable with imprisonment for a term which may extend to three months, or with fine, or with both." }

def archCognizancePage6Text : StatutoryText :=
  { act := "National Archives Act, 1993 (VI of 1993, as amended by Act XXIX of 2026)"
    citation := "s. 10"
    pdfFile := archPdf
    pdfPage := 6
    verbatim := "10. Jurisdiction to try offences.-No court shall take cognizance of an offence punishable under this Act except on a complaint in writing made by an officer authorised in this behalf by the Secretary of the Administrative Division." }

/-- Section 4(1): Advisory Board = Chairman (1) + Director General (1) + `otherMembers`
appointed by the Prime Minister, where `"not more than fifteen other members, of whom two
shall be members of Parliament"` fixes `mpMembers = 2` and `otherMembers ≤ 15` (hence
`2 ≤ otherMembers ≤ 15` and `4 ≤ total ≤ 17`). -/
def archAdvisoryBoardTotal (otherMembers : Nat) : Nat := 1 + 1 + otherMembers

def archAdvisoryBoardValid (otherMembers mpMembers : Nat) : Bool :=
  decide (mpMembers = 2) && decide (mpMembers ≤ otherMembers) && decide (otherMembers ≤ 15)

/-- Section 7(2): Destruction Approval Committee = Director General (1) + 1 departmental
representative + 2 academicians nominated by Secretary of Administrative Division = 4. -/
def archDestructionCommitteeSize : Nat := 1 + 1 + 2

/-- **Advisory Board bounds (`4` to `17` members with mandatory `2` MPs) and 4-member
Destruction Committee.** -/
theorem archGovernance_bounds (other mp : Nat) (h : archAdvisoryBoardValid other mp = true) :
    4 ≤ archAdvisoryBoardTotal other ∧
    archAdvisoryBoardTotal other ≤ 17 ∧
    archDestructionCommitteeSize = 4 := by
  have h12 : (decide (mp = 2) && decide (mp ≤ other)) = true := z_and_left h
  have hmp : mp = 2 := of_decide_eq_true (z_and_left h12)
  have hlo : 2 ≤ other := hmp ▸ of_decide_eq_true (z_and_right h12)
  have hhi : other ≤ 15 := of_decide_eq_true (z_and_right h)
  exact ⟨Nat.add_le_add_left hlo 2, Nat.add_le_add_left hhi 2, rfl⟩

/-- Section 5 & proviso: non-current public records (including records of defunct agencies)
**more than 5 years old** (`5 < ageYears` at whole-year granularity, where the smallest
passing whole-year value is `6`; on exact anniversary counting, a record aged e.g. 5 years
and 1 day also satisfies `"more than five years old"`) must be transferred to National
Archives UNLESS withheld by the Secretary of the Administrative Division in consultation
with the DG. -/
def archTransferRequired (isNonCurrent : Bool) (ageYears : Nat)
    (withheldBySecretaryWithDG : Bool) : Bool :=
  isNonCurrent && decide (5 < ageYears) && (!withheldBySecretaryWithDG)

/-- Section 6 & both provisos: written DG demand compels deposit UNLESS (a) exempted under
s. 5, OR (b) legally held by the person otherwise than in his capacity as an officer or
employee of a public office. -/
def archSurrenderRequired (dgWrittenDemand exemptedUnderSec5
    legallyHeldOutsidePublicOfficeCapacity : Bool) : Bool :=
  dgWrittenDemand && (!exemptedUnderSec5) && (!legallyHeldOutsidePublicOfficeCapacity)

/-- Section 7(1)–(2): destruction/disposal of public records is lawful ONLY with DG
consent; for authorizing destruction of specified classes of public records, the DG also
needs approval of the 4-member Destruction Committee. -/
def archClassDestructionAuthorized (dgConsents committeeApproves : Bool) : Bool :=
  dgConsents && committeeApproves

/-- **Strict `> 5`-year transfer threshold, s. 6 dual provisos, and s. 7 destruction gate.** -/
theorem archTransfer_and_surrender :
    archTransferRequired true 5 false = false ∧
    archTransferRequired true 6 false = true ∧
    archTransferRequired true 10 true = false ∧
    archTransferRequired false 10 false = false ∧
    archSurrenderRequired true false false = true ∧
    archSurrenderRequired true true false = false ∧
    archSurrenderRequired true false true = false ∧
    archClassDestructionAuthorized true true = true ∧
    archClassDestructionAuthorized true false = false := by
  decide +kernel

/-- Section 8(1) main clause & literal enacted proviso for official public records under
s. 2(e)(i), modelling **guaranteed statutory public availability** at whole-year granularity
(`ageYears : Nat`):
* Ordinary (non-national-security) s. 2(e)(i) records: `"shall be made available ... after
  twenty years of their creation"` (`20 < ageYears` at whole-year granularity, so the
  smallest passing whole-year value is `21`; on exact anniversary counting, any date
  strictly after the 20th anniversary, e.g., 20 years and 1 day, also satisfies `"after
  twenty years"`).
* National-security / intelligence-agency records under the **literal enacted proviso**:
  the official PDF (even after Act XXIX of 2026) literally states that they `"shall be made
  available **within twenty years** of their creation unless ... a Committee headed by
  Cabinet Secretary ... may decide to exempt any record on grounds of national security"`.
  Read as a statutory **deadline** (must be made available no later than year 20, and remain
  available thereafter — NOT an expiry window cutting off access at age 21+), an unexempted
  national-security record is not yet mandatorily due before year 20 (e.g., `false` at age
  10), becomes **guaranteed accessible by year 20** (`20 ≤ ageYears`, so both age 20 and
  every age `21+` return `true`), and is blocked whenever exempted by the Cabinet
  Secretary's Committee (`false`). Notice the evident legislative drafting slip (omitting
  `"not"` before `"be made available"`): the literal proviso sets an earlier availability
  deadline (`≤ 20`, guaranteed from `20 ≤ ageYears`) for unexempted national-security
  records than the main clause's `"after twenty years"` (`20 < ageYears`) rule for ordinary
  records. -/
def archPublicAccessLiteralSec8_1 (isNationalSecurityRecord : Bool) (ageYears : Nat)
    (exemptedByCabinetSecCommittee : Bool) : Bool :=
  if isNationalSecurityRecord then
    (!exemptedByCabinetSecCommittee) && decide (20 ≤ ageYears)
  else
    decide (20 < ageYears)

/-- **Literal statutory deadline inversion in National Archives Act s. 8(1) proviso:**
* At age 10, neither an ordinary record nor an unexempted national-security record is yet
  mandatorily due (`false` — `"within twenty years"` is a deadline by year 20, not an
  obligation to release at year 10).
* At age 20, an ordinary record is NOT yet guaranteed accessible under `"after twenty
  years"` (`false`), whereas an unexempted national-security record IS guaranteed
  accessible by the literal `"within twenty years"` deadline (`true`).
* At age 21 and for every `age ≥ 20`, an unexempted national-security record REMAINS
  accessible (`true` — the deadline does not expire access at age 21+!), while ordinary
  records become accessible at age 21 (`true`) and Committee exemption blocks a
  national-security record (`false`). -/
theorem archSec8_literal_proviso_inversion (age : Nat) :
    archPublicAccessLiteralSec8_1 false 10 false = false ∧
    archPublicAccessLiteralSec8_1 false 20 false = false ∧
    archPublicAccessLiteralSec8_1 false 21 false = true ∧
    archPublicAccessLiteralSec8_1 true 10 false = false ∧
    archPublicAccessLiteralSec8_1 true 20 false = true ∧
    archPublicAccessLiteralSec8_1 true 21 false = true ∧
    archPublicAccessLiteralSec8_1 true 20 true = false ∧
    archPublicAccessLiteralSec8_1 true 21 true = false ∧
    (20 ≤ age → archPublicAccessLiteralSec8_1 true age false = true) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun h => by dsimp only [archPublicAccessLiteralSec8_1]; exact decide_eq_true h⟩

/-- Sections of the National Archives Act, 1993 checked for s. 9 criminal liability. -/
inductive ArchDutySection where
  | sec5Transfer
  | sec6Surrender
  | sec7Destruction
  | sec8Access
  deriving DecidableEq, Repr

/-- Section 9 imposes criminal penalties specifically for contraventions of s. 6 or s. 7. -/
def archSectionPenalizedUnderSec9 : ArchDutySection → Bool
  | .sec6Surrender   => true
  | .sec7Destruction => true
  | _                => false

/-- Section 9 penalty band (applies to contraventions of s. 6 or s. 7): imprisonment up to
3 months, OR fine (no express rupee ceiling — PPC s. 63 non-excessiveness governs via
General Clauses Act s. 25), OR both. -/
def archPenaltyBand : SentenceBand :=
  { minTermMonths := 0, maxTermMonths := 3, minFineRs := 0, maxFineRs := none,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- Section 10: court cognizance requires a written complaint by an officer authorized by
the Secretary of the Administrative Division. -/
def archCognizancePermitted (writtenComplaintByAuthorizedOfficer : Bool) : Bool :=
  writtenComplaintByAuthorizedOfficer

/-- **Section 9 scope (ss. 6–7 only), 3-month / unexpressed-ceiling penalty band, and s. 10
cognizance gate.** -/
theorem archPenalty_and_cognizance :
    archSectionPenalizedUnderSec9 .sec5Transfer = false ∧
    archSectionPenalizedUnderSec9 .sec6Surrender = true ∧
    archSectionPenalizedUnderSec9 .sec7Destruction = true ∧
    archSectionPenalizedUnderSec9 .sec8Access = false ∧
    sentenceWithinBand archPenaltyBand 3 .rigorous 0 = true ∧
    sentenceWithinBand archPenaltyBand 4 .simple 0 = false ∧
    sentenceWithinBand archPenaltyBand 0 .simple 50000 = true ∧
    sentenceWithinBand archPenaltyBand 3 .simple 50000 = true ∧
    archCognizancePermitted false = false ∧
    archCognizancePermitted true = true := by
  decide +kernel

end Statutes.ModernActs1992To2004
