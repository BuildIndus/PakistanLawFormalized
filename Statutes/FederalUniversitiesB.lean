import Statutes.Source

/-! # Federal University, Institute & Academy Charter Governance Registry (Part B)

Polymorphic, zero-axiom formalization of statutory chief-executive tenure rules and
governing-body procedures across **20** federal university, degree-awarding institute,
research institute, and academy charters of Pakistan (1962–2025, including 2026 statutory
amendments), each verified directly against its official primary-source PDF in `src-data/pdfs/`:

1. **COMSATS Institute of Information Technology Ordinance, 2000** (Ord. No. XXXVIII of 2000 —
   repealed by the COMSATS University Islamabad Act, 2018 s. 42(1); successor Act not in Part B)
2. **Degree Awarding Status to Dawood College of Engineering and Technology, Karachi Act, 2010**
   (Act No. XXIII of 2010)
3. **Federal Judicial Academy Act, 1997** (Act No. XXVIII of 1997)
4. **Federal Universities Ordinance, 2002** (Ord. No. CXX of 2002)
5. **Health Services Academy (Restructuring) Act, 2018** (Act No. XXIV of 2018)
6. **Health Services Academy Ordinance, 2002** (Ord. No. LXII of 2002 — repealed by #5)
7. **International Institute of Science, Arts and Technology Act, 2022** (Act No. XIV of 2022)
8. **Iqbal Academy Ordinance, 1962** (Ord. No. XXVI of 1962, amended through Act No. XXXIX of 2026)
9. **Islamabad University of Health Sciences and Emerging Technologies, Islamabad Act, 2024**
   (Act No. I of 2024)
10. **Kalam Bibi International Women Institute Bannu Act, 2023** (Act No. [unnumbered] of 2023)
11. **King Hamad University of Nursing and Associated Medical Sciences Act, 2025**
    (Act No. XXXIX of 2025)
12. **Military College of Engineering, Risalpur (Degree) Ordinance, 1962** (Ord. No. XVII of 1962)
13. **My University Islamabad Act, 2013** (Act No. VII of 2013)
14. **National College of Arts Institute Act, 2021** (Act No. XXVII of 2021)
15. **National College of Arts Ordinance, 1985** (Ord. No. XXVIII of 1985 — repealed by #14)
16. **National Defence University Act, 2011** (Act No. XIII of 2011)
17. **National Excellence Institute Act, 2025** (Act No. VII of 2025)
18. **National Institute of Cardiovascular Diseases (Administration) Ordinance, 1979**
    (Ord. No. I of 1979)
19. **National Institute of Electronics Ordinance, 1979** (Ord. No. III of 1979)
20. **National Institute of Folk and Traditional Heritage (Lok Virsa) Ordinance, 2002**
    (Ord. No. LIV of 2002, amended through Act No. L of 2026)

## Key primary-source statutory findings & drafting anomalies verified in the PDFs
* **Zero statutory VC age limits:** Not a single one of these 20 charters fixes an explicit
  statutory upper age limit on its Vice-Chancellor / Rector / Principal / President / Director /
  Director-General / Executive Director / Commandant (`all_vc_age_limits_none`). (General employee
  retirement at 60 in HSA 2018 s. 33(2) and contract re-employment above 60 in NDU 2011 s. 33(4)
  govern general staff, not chief-executive tenure.)
* **Chief-executive tenure shift (5 years → 4 years):** Every pre-2022 HEC-model charter in this
  batch (`fedUni2002`, `dawood2010`, `ndu2011`, `myUni2013`, `hsa2018`, `nca2021`) prescribes a
  **5-year** renewable tenure (for `ndu2011` an upper bound: `"five years or less"`), whereas
  every post-2021 charter (`iisat2022`, `kalamBibi2023`, `iuhset2024`, `nei2025`,
  `kingHamad2025`) fixes a **4-year** tenure. Only **two** charters (`iuhset2024` s. 14(4) and
  `kalamBibi2023` s. 13(4)) cap direct renewal at 2 terms (8 years maximum continuous service
  without fresh competition).
* **Ceiling vs fixed chief-executive tenures (`vcTermIsCeiling`):** `vcTermYears` records a
  *fixed* term except in **three** charters where the statute states only a maximum, flagged
  `vcTermIsCeiling := true`: NDU 2011 s. 11(2) (`"five years or less"`), NIE 1979 s. 6(4)
  (`"not exceeding three years"`), and NCA 1985 s. 9(2) (`"not exceeding four years"`). For these,
  `vcTermYears` is the statutory maximum of a single term, not its guaranteed length.
* **Fractional quorums without a rounding clause read as ceilings:** Lok Virsa 2002 s. 8(3)
  (Board `"one-third of the total members"`, Executive Committee `"one-half of the total
  members"`) and My University 2013 s. 23(7)(f) (BASR `"one half of total number of members"`)
  omit `"a fraction being counted as one"`. A quorum of `num/den` of the members plainly requires
  *at least* that fraction to be present, so these are modelled with `roundUp := true` too (e.g.
  `3` of `10` is strictly less than one-third, so a 10-member Lok Virsa Board needs `4`).
* **Three repealed Ordinances in Part B:**
  1. `comsats2000` — repealed by the COMSATS University Islamabad Act, 2018 s. 42(1) (the
     successor Act is not itself in Part B).
  2. `hsa2002` → `hsa2018` (s. 41(1) repeals the 2002 Ordinance; s. 41(1) misprints it as
     `"LXI of 2002"`, while ss. 2(ii) and 3(1) correctly print `"LXII of 2002"`).
  3. `nca1985` → `nca2021` (s. 40(1) repeals the 1985 Ordinance; chief executive upgraded from
     a Principal holding office for a term `"not exceeding four years"` to a 5-year
     Vice-Chancellor, non-ex-officio member terms raised from 2 to 3 years, and
     Syndicate/Academic Council quorums lowered from 1/2 to 1/3).
* **Apex-only casting votes:** Across all 58 formalized governing bodies in all 20 charters, a
  statutory casting vote (`hasCastingVote = true`) appears **exclusively** on the apex governing
  body (Senate or Board of Governors) — never on a Syndicate, Executive Committee, Academic
  Council, Selection Board, or Finance & Planning Committee (`casting_vote_only_on_apex_body`).
* **Statutory meeting notice periods:** Only **3** charters fix an explicit notice period in days:
  COMSATS 2000 s. 15(3) (`7` clear days for special Board meetings) and the twin 1979 Ordinances
  NICVD 1979 s. 11(1) & NIE 1979 s. 8(1) (`8` days for Governing Body meetings).
* **Notable drafting & printing anomalies preserved verbatim in the official PDFs:**
  - *Health Services Academy Ordinance, 2002* s. 9(2): fixed quorum of `"six members, a fraction
    being counted as one"` (trailing fraction clause attached to a whole number).
  - *King Hamad University Act, 2025* Sch. para 7(1)(b) & 7(3): FPSC nominee rank printed as
    `"BPS-26"` (Pakistan's BPS scale caps at 22) and Selection Board quorum printed as `"sixty"`
    for a 6–7 member board (omitted from the numeric body list below and documented verbatim).
  - *IUHSET Act, 2024* s. 25(3) proviso: drops `"no"` so it reads `"members, may serve on the BoG
    for more than two consecutive terms"`; s. 27(1)(l) & (o) list `"the Controller of Examinations"`
    twice.
  - *Kalam Bibi Act, 2023*: Gazette Act number left blank (`ACT No. OF 2023`), and body section
    numbers are shifted by +1 relative to the Table of Contents from body s. 7 onwards (body
    s. 6 on the principal seat at Bannu has no TOC entry).
  - *Dawood College Act, 2010* ss. 12(5)(e) & 17(1)(a): copy-paste remnants referring to `"this
    Ordinance"` from the Federal Universities Ordinance, 2002 blueprint.
  - *My University Act, 2013* s. 19(3) & s. 13(6): s. 19(3) provides that `"the Chairman of the
    Board will be permanent member of the Board with veto powers"` (the sentence follows a
    reference to the Board of trustees, so which Board's Chairman is meant is ambiguous; the veto
    lies outside the majority/casting-vote model), and Vice-Chancellor removal requires only
    `"simple majority"` instead of the standard 3/4 or 2/3 supermajority.
  - *MCE Risalpur (Degree) Ordinance, 1962*: compact 13-section degree charter conferring B.C.E.
    degree power (even retroactively) under the Army Engineer-in-Chief as Controlling Authority,
    with Commandant-chaired Academic Board procedures wholly delegated to rules/regulations.

Every charter entry sits immediately beneath verbatim `StatutoryText` blocks anchored to exact
PDF pages. Every public theorem is kernel-checked with **zero axioms**. -/

namespace Statutes.FederalUniversitiesB

/-! ## Part 1 — Polymorphic Governance Data Model & Computable Functions -/

/-- Statutory quorum rule for a university, institute, or academy governing body.
* `.fixedCount n` — fixed minimum headcount `n`.
* `.fraction num den roundUp` — `num / den` of total membership; `roundUp = true` is ceiling
  division: at least `num / den` of the members must be present. It models both an explicit
  `"a fraction being counted as one"` clause and a plain `"num/den of the members"` quorum without
  that clause (Lok Virsa 2002 s. 8(3), My University 2013 s. 23(7)(f)), since a floor headcount
  would fall below the stated fraction. `roundUp = false` (floor division) is kept for comparison
  only; no body in this registry uses it.
* `.strictMajority` — strictly more than half (`total / 2 + 1`).
* `.delegated` — quorum omitted in the statute and delegated to rules/regulations/statutes. -/
inductive UniQuorum where
  | fixedCount (n : Nat)
  | fraction (num den : Nat) (roundUp : Bool)
  | strictMajority
  | delegated

/-- Statutory governance parameters for a single governing body of a chartered institution. -/
structure UniBodyGov where
  bodyName           : String
  quorum             : UniQuorum
  minMeetingsPerYear : Option Nat
  noticeDays         : Option Nat
  memberTermYears    : Option Nat
  hasCastingVote     : Bool

/-- Statutory chief-executive and governing-body charter record. -/
structure UniversityCharter where
  shortName       : String
  act             : String
  vcOrRectorTitle : String
  vcTermYears     : Option Nat
  /-- `true` when `vcTermYears` is a statutory *maximum* for a single term (`"not exceeding"` /
  `"or less"`) rather than a fixed term length. -/
  vcTermIsCeiling : Bool := false
  vcMaxTerms      : Option Nat
  vcAgeLimit      : Option Nat
  governingBodies : List UniBodyGov

/-- Exact computable minimum quorum headcount for a body of size `total`.
For `.fraction num den true` this is `⌈total * num / den⌉` (the smallest headcount that is at
least the stated fraction); for `.fraction num den false` it is the floor `⌊total * num / den⌋`.
Returns `none` when quorum is `.delegated` or has a degenerate denominator `den = 0`. -/
def minQuorum (q : UniQuorum) (total : Nat) : Option Nat :=
  match q with
  | .fixedCount n => some n
  | .fraction num den roundUp =>
    if den = 0 then none
    else if roundUp then some ((total * num + den - 1) / den)
    else some ((total * num) / den)
  | .strictMajority => some (total / 2 + 1)
  | .delegated => none

/-- Maximum continuous chief-executive service years under direct renewal when both statutory
tenure (`vcTermYears`) and a statutory cap on renewals (`vcMaxTerms`) are explicitly prescribed;
`none` otherwise. This counts only renewals: for Kalam Bibi 2023 s. 13(4) the incumbent may still
compete afresh for the post after the cap is reached. -/
def vcMaxServiceYears (u : UniversityCharter) : Option Nat :=
  match u.vcTermYears, u.vcMaxTerms with
  | some yrs, some terms => some (yrs * terms)
  | _, _ => none

/-- Well-formedness / positivity predicate for a statutory `UniQuorum` specification:
fixed counts are positive (`0 < n`), and fractions are valid positive proper-or-unit fractions
(`0 < num ∧ num ≤ den`, which entails `0 < den`). -/
def quorumPositive : UniQuorum → Prop
  | .fixedCount n => 0 < n
  | .fraction num den _ => 0 < num ∧ num ≤ den
  | .strictMajority => True
  | .delegated => True

/-- Positivity predicate for a charter's statutory chief-executive tenure parameters. -/
def charterVcTermPositive (u : UniversityCharter) : Prop :=
  (∀ yrs, u.vcTermYears = some yrs → 0 < yrs) ∧
  (∀ cap, u.vcMaxTerms = some cap → 0 < cap) ∧
  (∀ tot, vcMaxServiceYears u = some tot → 0 < tot)

/-- Apex (first-listed) governing body of a charter, if any. -/
def apexBody (u : UniversityCharter) : Option UniBodyGov :=
  u.governingBodies.head?

/-! ## Part 2 — Constructive Zero-Axiom Arithmetic & Polymorphic Quorum Theorems -/

private theorem z_mul_le_mul_left (a : Nat) {b c : Nat} (h : b ≤ c) : a * b ≤ a * c := by
  induction a with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact Nat.le_refl 0
  | succ a ih =>
    rw [Statutes.z_add_mul, Statutes.z_add_mul, Nat.one_mul, Nat.one_mul]
    exact Nat.add_le_add ih h

private theorem z_sub_add_one {n : Nat} (h : 0 < n) : n - 1 + 1 = n :=
  Statutes.z_sub_add_cancel h

private theorem z_add_sub_assoc (a : Nat) {b c : Nat} (h : c ≤ b) :
    a + b - c = a + (b - c) := by
  have h1 : a + (b - c) + c = a + b := by
    rw [Nat.add_assoc, Statutes.z_sub_add_cancel h]
  have h2 : a + b - c + c = a + b :=
    Statutes.z_sub_add_cancel (Nat.le_trans h (Nat.le_add_left b a))
  have h3 : c + (a + b - c) = c + (a + (b - c)) := by
    rw [Nat.add_comm c (a + b - c), Nat.add_comm c (a + (b - c)), h1, h2]
  exact Statutes.z_add_left_cancel h3

private theorem z_div_of_lt {r k : Nat} (hr : r < k) : r / k = 0 := by
  change r.div k = 0
  rw [Nat.div.eq_def r k]
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  rw [dif_pos hk]
  change (if h : k ≤ r then Nat.div.go k hk r (r - k) _ + 1 else 0) = 0
  have hnot : ¬ k ≤ r := fun hle => Nat.lt_irrefl r (Nat.lt_of_lt_of_le hr hle)
  rw [dif_neg hnot]

private theorem z_div_go_congr (k : Nat) (hk : 0 < k) :
    ∀ f1 f2 x1 x2 (hx1 : x1 < f1) (hx2 : x2 < f2), x1 = x2 →
      Nat.div.go k hk f1 x1 hx1 = Nat.div.go k hk f2 x2 hx2 := by
  intro f1
  induction f1 with
  | zero => intro f2 x1 x2 hx1; exact absurd hx1 (Nat.not_lt_zero x1)
  | succ f1 ih =>
    intro f2 x1 x2 hx1 hx2 hxeq
    cases hxeq
    cases f2 with
    | zero => exact absurd hx2 (Nat.not_lt_zero x1)
    | succ f2 =>
      change (if h : k ≤ x1 then Nat.div.go k hk f1 (x1 - k) _ + 1 else 0) =
             (if h : k ≤ x1 then Nat.div.go k hk f2 (x1 - k) _ + 1 else 0)
      by_cases hkx : k ≤ x1
      · rw [dif_pos hkx, dif_pos hkx]
        exact congrArg (· + 1) (ih f2 (x1 - k) (x1 - k) _ _ rfl)
      · rw [dif_neg hkx, dif_neg hkx]

private theorem z_add_div_right (a : Nat) {k : Nat} (hk : 0 < k) :
    (a + k) / k = a / k + 1 := by
  change (a + k).div k = a.div k + 1
  rw [Nat.div.eq_def (a + k) k, dif_pos hk]
  change (if h : k ≤ a + k then Nat.div.go k hk (a + k) (a + k - k) _ + 1 else 0) = a.div k + 1
  have hle : k ≤ a + k := Nat.le_add_left k a
  rw [dif_pos hle]
  have hsub : a + k - k = a := by
    rw [z_add_sub_assoc a (Nat.le_refl k), Nat.sub_self, Nat.add_zero]
  have hstep : Nat.div.go k hk (a + k) (a + k - k) (by
      rw [hsub]; exact Nat.lt_add_of_pos_right hk) = a.div k := by
    rw [Nat.div.eq_def a k, dif_pos hk]
    exact z_div_go_congr k hk (a + k) (a + 1) (a + k - k) a _ (Nat.lt_succ_self a) hsub
  exact congrArg (· + 1) hstep

private theorem z_mul_add_div_eq (a k r : Nat) (hr : r < k) : (a * k + r) / k = a := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  induction a with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    exact z_div_of_lt hr
  | succ a ih =>
    have hrew : (a + 1) * k + r = (a * k + r) + k := by
      rw [Statutes.z_add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm k r, ← Nat.add_assoc]
    rw [hrew, z_add_div_right (a * k + r) hk, ih]

private theorem z_mul_div_cancel (a k : Nat) (hk : 0 < k) : (a * k) / k = a := by
  have h := z_mul_add_div_eq a k 0 hk
  rw [Nat.add_zero] at h
  exact h

private theorem z_div_pos_of_le {a k : Nat} (hk : 0 < k) (hle : k ≤ a) : 0 < a / k := by
  have h1 : k / k ≤ a / k := Statutes.z_div_le_div_right k hle
  have h2 : k / k = 1 := by
    have h := z_mul_div_cancel 1 k hk
    rw [Nat.one_mul] at h
    exact h
  rw [h2] at h1
  exact h1

private theorem z_mul_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact absurd ha (Nat.lt_irrefl 0)
  | succ a =>
    rw [Statutes.z_add_mul, Nat.one_mul]
    exact Nat.lt_of_lt_of_le hb (Nat.le_add_left b (a * b))

private theorem z_not_eq_zero_of_pos {n : Nat} (h : 0 < n) : ¬ n = 0 := by
  intro heq
  rw [heq] at h
  exact Nat.lt_irrefl 0 h

private theorem z_div_two_lt_self {n : Nat} (h : 0 < n) : n / 2 < n := by
  cases n with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ n =>
    cases n with
    | zero => decide +kernel
    | succ n =>
      have hsub : (n + 2) / 2 = n / 2 + 1 := z_add_div_right n (by decide +kernel)
      have hle : n / 2 ≤ n := by
        have h1 : n ≤ n * 2 := by
          rw [Nat.mul_succ, Nat.mul_one]
          exact Nat.le_add_right n n
        have h2 := Statutes.z_div_le_div_right 2 h1
        rw [z_mul_div_cancel n 2 (by decide +kernel)] at h2
        exact h2
      rw [hsub]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hle 1) (Nat.lt_succ_self (n + 1))

private theorem z_lt_div_two_add_one (n : Nat) : n / 2 < n / 2 + 1 :=
  Nat.lt_succ_self (n / 2)

/-- For `.fixedCount n`, `minQuorum` always returns `some n` regardless of body size. -/
theorem minQuorum_fixedCount (n total : Nat) :
    minQuorum (.fixedCount n) total = some n := rfl

/-- For `.delegated`, `minQuorum` always returns `none`. -/
theorem minQuorum_delegated (total : Nat) :
    minQuorum .delegated total = none := rfl

/-- A fractional quorum with denominator `0` is undefined (`none`). -/
theorem minQuorum_fraction_zero_den (num total : Nat) (roundUp : Bool) :
    minQuorum (.fraction num 0 roundUp) total = none := rfl

/-- **Universal upper bound for valid fractional quorums:**
For EVERY valid statutory fraction (`0 < den`, `num ≤ den`), EVERY rounding mode (`roundUp : Bool`),
and EVERY body size `total : Nat`, `minQuorum (.fraction num den roundUp) total` returns a
well-defined headcount `m` that never exceeds `total`. -/
theorem quorum_le_total_for_valid_fractions
    (num den total : Nat) (roundUp : Bool)
    (hden : 0 < den) (hle : num ≤ den) :
    ∃ m, minQuorum (.fraction num den roundUp) total = some m ∧ m ≤ total := by
  dsimp only [minQuorum]
  rw [if_neg (z_not_eq_zero_of_pos hden)]
  cases roundUp with
  | false =>
    rw [if_neg (by decide +kernel)]
    refine ⟨(total * num) / den, rfl, ?_⟩
    have hmul : total * num ≤ total * den := z_mul_le_mul_left total hle
    have hdiv := Statutes.z_div_le_div_right den hmul
    rw [z_mul_div_cancel total den hden] at hdiv
    exact hdiv
  | true =>
    rw [if_pos rfl]
    refine ⟨(total * num + den - 1) / den, rfl, ?_⟩
    have hrew1 : total * num + den - 1 = total * num + (den - 1) :=
      z_add_sub_assoc (total * num) hden
    have hmul : total * num ≤ total * den := z_mul_le_mul_left total hle
    have hadd : total * num + (den - 1) ≤ total * den + (den - 1) :=
      Nat.add_le_add_right hmul (den - 1)
    have hdiv := Statutes.z_div_le_div_right den hadd
    have hlt : den - 1 < den := by
      have h1 : den - 1 + 1 = den := z_sub_add_one hden
      rw [← h1]
      exact Nat.lt_succ_self (den - 1)
    rw [z_mul_add_div_eq total den (den - 1) hlt] at hdiv
    rw [hrew1]
    exact hdiv

/-- **Positivity of rounded-up fractional quorums:**
Whenever a statute specifies a positive fraction with `"a fraction being counted as one"`
(`roundUp = true`) for a non-empty body (`0 < total`), the computed quorum is strictly positive. -/
theorem quorum_pos_for_roundUp_fraction
    (num den total : Nat) (hnum : 0 < num) (hden : 0 < den) (htot : 0 < total) :
    ∃ m, minQuorum (.fraction num den true) total = some m ∧ 0 < m := by
  dsimp only [minQuorum]
  rw [if_neg (z_not_eq_zero_of_pos hden), if_pos rfl]
  refine ⟨(total * num + den - 1) / den, rfl, ?_⟩
  have hprod : 1 ≤ total * num := z_mul_pos htot hnum
  have hle : den ≤ total * num + den - 1 := by
    rw [z_add_sub_assoc (total * num) hden]
    have h1 : 1 + (den - 1) ≤ total * num + (den - 1) := Nat.add_le_add_right hprod (den - 1)
    rw [Nat.add_comm 1 (den - 1), z_sub_add_one hden] at h1
    exact h1
  exact z_div_pos_of_le hden hle

/-- **Ceiling dominates floor:** for every `num, den, total` with `0 < den`, rounding a fractional
quorum up (`"a fraction being counted as one"`) is always at least as large as floor division. -/
theorem minQuorum_roundUp_ge_floor (num den total : Nat) (hden : 0 < den) :
    (total * num) / den ≤ (total * num + den - 1) / den := by
  rw [z_add_sub_assoc (total * num) hden]
  exact Statutes.z_div_le_div_right den (Nat.le_add_right (total * num) (den - 1))

/-- **Strict-majority quorum bounds:** for any non-empty body (`0 < total`), `.strictMajority`
is strictly greater than `total / 2` and never exceeds `total`. -/
theorem minQuorum_strictMajority_bounds (total : Nat) (htot : 0 < total) :
    ∃ m, minQuorum .strictMajority total = some m ∧ total / 2 < m ∧ m ≤ total :=
  ⟨total / 2 + 1, rfl, z_lt_div_two_add_one total, z_div_two_lt_self htot⟩

/-- **Monotonicity of `minQuorum` in body size across ALL `UniQuorum` constructors:**
enlarging a governing body never decreases its minimum quorum headcount. -/
theorem minQuorum_monotone (q : UniQuorum) {total₁ total₂ m₁ m₂ : Nat}
    (hle : total₁ ≤ total₂)
    (h1 : minQuorum q total₁ = some m₁)
    (h2 : minQuorum q total₂ = some m₂) :
    m₁ ≤ m₂ := by
  cases q with
  | fixedCount n =>
    dsimp only [minQuorum] at h1 h2
    have hm1 : n = m₁ := Option.some.inj h1
    have hm2 : n = m₂ := Option.some.inj h2
    rw [← hm1, ← hm2]
    exact Nat.le_refl n
  | delegated =>
    dsimp only [minQuorum] at h1
    cases h1
  | strictMajority =>
    dsimp only [minQuorum] at h1 h2
    have hm1 : total₁ / 2 + 1 = m₁ := Option.some.inj h1
    have hm2 : total₂ / 2 + 1 = m₂ := Option.some.inj h2
    rw [← hm1, ← hm2]
    exact Nat.add_le_add_right (Statutes.z_div_le_div_right 2 hle) 1
  | fraction num den roundUp =>
    dsimp only [minQuorum] at h1 h2
    by_cases hzero : den = 0
    · rw [if_pos hzero] at h1
      cases h1
    · rw [if_neg hzero] at h1 h2
      have hmul : total₁ * num ≤ total₂ * num := by
        rw [Nat.mul_comm total₁ num, Nat.mul_comm total₂ num]
        exact z_mul_le_mul_left num hle
      cases roundUp with
      | false =>
        rw [if_neg (by decide +kernel)] at h1 h2
        have hm1 : (total₁ * num) / den = m₁ := Option.some.inj h1
        have hm2 : (total₂ * num) / den = m₂ := Option.some.inj h2
        rw [← hm1, ← hm2]
        exact Statutes.z_div_le_div_right den hmul
      | true =>
        rw [if_pos rfl] at h1 h2
        have hm1 : (total₁ * num + den - 1) / den = m₁ := Option.some.inj h1
        have hm2 : (total₂ * num + den - 1) / den = m₂ := Option.some.inj h2
        rw [← hm1, ← hm2]
        have hstep : total₁ * num + den - 1 ≤ total₂ * num + den - 1 :=
          Nat.sub_le_sub_right (Nat.add_le_add_right hmul den) 1
        exact Statutes.z_div_le_div_right den hstep

/-- Whenever a charter fixes both a positive VC tenure and a positive max-term cap,
`vcMaxServiceYears` yields their exact positive product. -/
theorem vcMaxServiceYears_pos (u : UniversityCharter) {yrs terms : Nat}
    (hy : u.vcTermYears = some yrs) (ht : u.vcMaxTerms = some terms)
    (hypos : 0 < yrs) (htpos : 0 < terms) :
    vcMaxServiceYears u = some (yrs * terms) ∧ 0 < yrs * terms := by
  dsimp only [vcMaxServiceYears]
  rw [hy, ht]
  exact ⟨rfl, z_mul_pos hypos htpos⟩

/-- Whenever a charter places no statutory cap on VC renewals (`vcMaxTerms = none`),
`vcMaxServiceYears` is `none`. -/
theorem vcMaxServiceYears_none_of_uncapped (u : UniversityCharter)
    (h : u.vcMaxTerms = none) : vcMaxServiceYears u = none := by
  dsimp only [vcMaxServiceYears]
  rw [h]
  cases u.vcTermYears <;> rfl

/-! ## Part 3 — The 20 Primary-Source Federal Charter Entries (Part B) -/

private def comsats2000Pdf : String :=
  "pdfs/administrator8d7192377f97c927f63fc68a280f2e87-1052b690c095.pdf"
private def comsats2018Pdf : String :=
  "pdfs/administratorae6b8c3e354c954c321cb9a4a1204e0e-4737ba03edd2.pdf"
private def dawood2010Pdf : String :=
  "pdfs/administratorf852381a494dd06c0c1d95254b1043f1-12de1dac258b.pdf"
private def fja1997Pdf : String :=
  "pdfs/administratorad6a5bfe0c907e3919b547ec6ea8658c-504627b59a73.pdf"
private def fedUni2002Pdf : String :=
  "pdfs/administrator9871983b93dcf524811b528fee8a4d96-f4c8ca2d90d0.pdf"
private def hsa2018Pdf : String :=
  "pdfs/administratord6729bd49b8903946529ffe2da00bcc7-568fdf04631d.pdf"
private def hsa2002Pdf : String :=
  "pdfs/administrator9660a0cbc92616c2f72be17e31b62d33-86c783931326.pdf"
private def iisat2022Pdf : String :=
  "pdfs/administratorf143a841241d8b298845952225da5d02-55ac266e3a56.pdf"
private def iqbal1962Pdf : String :=
  "pdfs/administrator7672c6973dcec2d75c974c66ffd74e90-d1c0637c6b32.pdf"
private def iuhset2024Pdf : String :=
  "pdfs/administratorb2c63502be6ec17958d17fa9b2a8e13f-f8aad6f8882b.pdf"
private def kalamBibi2023Pdf : String :=
  "pdfs/administrator66aa0b48464dce4549a6b07f3bde45e5-01bdcc94d437.pdf"
private def kingHamad2025Pdf : String :=
  "pdfs/administratordbf16f6350135871b855466423bfe0a0-cb2fc05078c0.pdf"
private def mce1962Pdf : String :=
  "pdfs/administrator26dfa37379a318e57bfc8c46e3f5a00b-3de7020b7295.pdf"
private def myUni2013Pdf : String :=
  "pdfs/administrator7e6c41131f4f419dcac8f009173e180a-7815f3089991.pdf"
private def nca2021Pdf : String :=
  "pdfs/administratore692e1079850b75c5cb3279f7e9dfaff-2dce55ea0673.pdf"
private def nca1985Pdf : String :=
  "pdfs/administrator73253a0ac882a843e2ee9a1262c193b4-9e14b605e869.pdf"
private def ndu2011Pdf : String :=
  "pdfs/administratorcd63136655c12c0b23f4dd0d048a23db-fa6883563c8b.pdf"
private def nei2025Pdf : String :=
  "pdfs/administrator03da18f8b7238d20bba2af3ba1235ca5-79b1825d855e.pdf"
private def nicvd1979Pdf : String :=
  "pdfs/administratorb93e618520500701f18b8d6bfac22794-23a98ca679c4.pdf"
private def nie1979Pdf : String :=
  "pdfs/administratorc4e702ce4c8e77fee0203f809e3833c9-162e5c9d8c49.pdf"
private def lokVirsa2002Pdf : String :=
  "pdfs/administrator73309d40944aa5eb678b0c30947bbb1b-6b501d4e4b41.pdf"

/-! ### 1. COMSATS Institute of Information Technology Ordinance, 2000 -/

def comsats2000RectorText : StatutoryText :=
  { act := "COMSATS Institute of Information Technology Ordinance, 2000"
    citation := "Section 12(1)"
    pdfFile := comsats2000Pdf
    pdfPage := 7
    verbatim := "The Board may appoint the Rector on such terms and conditions, as it may determine." }

def comsats2000BoardTermText : StatutoryText :=
  { act := "COMSATS Institute of Information Technology Ordinance, 2000"
    citation := "Section 13(2)"
    pdfFile := comsats2000Pdf
    pdfPage := 8
    verbatim := "A nominated member of the Board shall hold office for a term of three years and shall be eligible for renomination on the expiry of his term." }

def comsats2000AcademicText : StatutoryText :=
  { act := "COMSATS Institute of Information Technology Ordinance, 2000"
    citation := "Section 17(2), (4)"
    pdfFile := comsats2000Pdf
    pdfPage := 10
    verbatim := "A nominated member of the Academic Council shall hold office for a term of three years and shall be eligible for renomination. | The quorum for a meeting of the Academic Council shall be one half of the total number of its members, a fraction being counted as one." }

def comsats2000SelectionText : StatutoryText :=
  { act := "COMSATS Institute of Information Technology Ordinance, 2000"
    citation := "Schedule (First Statutes), para 8(2)–(3)"
    pdfFile := comsats2000Pdf
    pdfPage := 17
    verbatim := "shall hold office for three years. | The quorum for a meeting of the Selection Board shall be five members." }

def comsats2000FinanceText : StatutoryText :=
  { act := "COMSATS Institute of Information Technology Ordinance, 2000"
    citation := "Schedule (First Statutes), para 9(2)"
    pdfFile := comsats2000Pdf
    pdfPage := 18
    verbatim := "The quorum for a meeting of the Finance and Planning Committee shall be four members." }

def comsats2000Text : StatutoryText :=
  { act := "COMSATS Institute of Information Technology Ordinance, 2000"
    citation := "Section 15(1), (3)–(5)"
    pdfFile := comsats2000Pdf
    pdfPage := 9
    verbatim := "The Board shall meet at least twice in a year on such dates as may be fixed by the Rector. | Not less than seven clear days notice of a special meeting shall be given to the members of the Board | The quorum for a meeting of the Board shall be one half of its members, a fraction being counted as one. | the Chairman of the Board shall have a casting vote." }

def comsats2018RepealText : StatutoryText :=
  { act := "COMSATS University Islamabad Act, 2018"
    citation := "Section 42(1)"
    pdfFile := comsats2018Pdf
    pdfPage := 30
    verbatim := "The COMSATS Institute of Information Technology Ordinance, 2000(XXX VIII of 2000), shall stand repealed." }

/-- **#1 COMSATS Institute of Information Technology Ordinance, 2000 (Ord. No. XXXVIII of 2000).**
**Repealed** by the COMSATS University Islamabad Act, 2018 s. 42(1) (`comsats2018RepealText`);
retained here as a historical charter (the 2018 successor Act is not part of this registry).
Rector appointed on Board-determined terms (s. 12(1)). Board of Governors meets ≥ 2/year,
1/2 (rounded up) quorum, 3-year nominated member terms, and Chair casting vote (ss. 13, 15).
`noticeDays := some 7` records s. 15(3), which requires `"Not less than seven clear days"`
notice of a *special* Board meeting only; no notice period is fixed for ordinary meetings. Schedule First Statutes also specify Board of Faculty, Board
of Studies, and BASR (1/2 rounded up, 3-year terms), plus Affiliation and Discipline Committees
(quorum 3, 2-year terms). -/
def comsats2000 : UniversityCharter :=
  { shortName := "COMSATS (2000)"
    act := "COMSATS Institute of Information Technology Ordinance, 2000 (Ord. No. XXXVIII of 2000)"
    vcOrRectorTitle := "Rector"
    vcTermYears := none
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 2
          noticeDays := some 7
          memberTermYears := some 3
          hasCastingVote := true }
      , { bodyName := "Academic Council"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Selection Board"
          quorum := .fixedCount 5
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Finance and Planning Committee"
          quorum := .fixedCount 4
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := none
          hasCastingVote := false } ] }

/-! ### 2. Degree Awarding Status to Dawood College of Engineering and Technology, Karachi Act, 2010 -/

def dawood2010PrincipalText : StatutoryText :=
  { act := "Degree Awarding Status to Dawood College of Engineering and Technology, Karachi Act, 2010"
    citation := "Section 13(4)"
    pdfFile := dawood2010Pdf
    pdfPage := 12
    verbatim := "The Principal shall be appointed for a renewable tenure of five years on terms and conditions prescribed by statute." }

def dawood2010SyndicateText : StatutoryText :=
  { act := "Degree Awarding Status to Dawood College of Engineering and Technology, Karachi Act, 2010"
    citation := "Section 20(2)–(4)"
    pdfFile := dawood2010Pdf
    pdfPage := 18
    verbatim := "Members of the Syndicate, other then ex-officio members, shall hold office for a period of three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def dawood2010AcademicText : StatutoryText :=
  { act := "Degree Awarding Status to Dawood College of Engineering and Technology, Karachi Act, 2010"
    citation := "Section 22(3)–(5)"
    pdfFile := dawood2010Pdf
    pdfPage := 20
    verbatim := "Members of Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meeting of the Academic Council shall be one-half of the total number of members, a fraction being counted as one." }

def dawood2010Text : StatutoryText :=
  { act := "Degree Awarding Status to Dawood College of Engineering and Technology, Karachi Act, 2010"
    citation := "Section 18(4)–(5), (9)–(10)"
    pdfFile := dawood2010Pdf
    pdfPage := 16
    verbatim := "Members of the Senate, other than ex-officio members, shall hold office for a period of three years. | The Senate shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be two-third of its membership, a fraction being counted as one." }

/-- **#2 Degree Awarding Status to Dawood College of Engineering and Technology, Karachi Act, 2010
(Act No. XXIII of 2010).** Full HEC-model degree charter headed by a Principal (renewable 5-year
tenure, s. 13(4); transitory first Principal 3 years under s. 41(2)). Drafting note: ss. 12(5)(e)
and 17(1)(a) retain copy-paste references to `"this Ordinance"` from the 2002 Federal Universities
Ordinance blueprint. -/
def dawood2010 : UniversityCharter :=
  { shortName := "Dawood College (2010)"
    act := "Degree Awarding Status to Dawood College of Engineering and Technology, Karachi Act, 2010 (Act No. XXIII of 2010)"
    vcOrRectorTitle := "Principal"
    vcTermYears := some 5
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Senate"
          quorum := .fraction 2 3 true
          minMeetingsPerYear := some 2
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := true }
      , { bodyName := "Syndicate"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Academic Council"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false } ] }

/-! ### 3. Federal Judicial Academy Act, 1997 -/

def fja1997DgText : StatutoryText :=
  { act := "Federal Judicial Academy Act, 1997"
    citation := "Section 10(1)"
    pdfFile := fja1997Pdf
    pdfPage := 5
    verbatim := "The Director-General shall be appointed by the Chairman on such terms and conditions as may be approved by the Board." }

def fja1997Text : StatutoryText :=
  { act := "Federal Judicial Academy Act, 1997"
    citation := "Section 9(2), (4)"
    pdfFile := fja1997Pdf
    pdfPage := 4
    verbatim := "the intervening period between two meetings of the Board shall not exceed six months. | The Quorum for the meetings of the Board shall be four members." }

/-- **#3 Federal Judicial Academy Act, 1997 (Act No. XXVIII of 1997, amended by Act IV of 2016).**
The governing body is `"The Board"` (s. 5; defined in s. 2(b) as the Board of Governors of the
Academy), chaired by the Chief Justice of Pakistan; all 10 Board members are ex-officio (s. 5(1),
including Chief Justice of Islamabad High Court inserted in 2016). Section 9(2) caps the gap
between two meetings at six months; `minMeetingsPerYear := some 2` records only the annual floor
this implies, and the 6-month interval cap is the stronger rule. Fixed quorum is 4 members
(s. 9(4)). -/
def fja1997 : UniversityCharter :=
  { shortName := "FJA (1997)"
    act := "Federal Judicial Academy Act, 1997 (Act No. XXVIII of 1997)"
    vcOrRectorTitle := "Director-General"
    vcTermYears := none
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board"
          quorum := .fixedCount 4
          minMeetingsPerYear := some 2
          noticeDays := none
          memberTermYears := none
          hasCastingVote := false } ] }

/-! ### 4. Federal Universities Ordinance, 2002 -/

def fedUni2002VcText : StatutoryText :=
  { act := "Federal Universities Ordinance, 2002"
    citation := "Section 11(4)"
    pdfFile := fedUni2002Pdf
    pdfPage := 10
    verbatim := "The Vice-Chancellor shall be appointed for a. renewable tenure of five years on terms and Conditions prescribed by Statute." }

def fedUni2002SenateTermText : StatutoryText :=
  { act := "Federal Universities Ordinance, 2002"
    citation := "Section 16(4)"
    pdfFile := fedUni2002Pdf
    pdfPage := 14
    verbatim := "Members of the Senate, other than ex officio members, shall hold office for three years." }

def fedUni2002SyndicateText : StatutoryText :=
  { act := "Federal Universities Ordinance, 2002"
    citation := "Section 19(2), (4)–(5)"
    pdfFile := fedUni2002Pdf
    pdfPage := 17
    verbatim := "Members of the Syndicate, other than ex officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def fedUni2002AcademicTermText : StatutoryText :=
  { act := "Federal Universities Ordinance, 2002"
    citation := "Section 21(3)–(4)"
    pdfFile := fedUni2002Pdf
    pdfPage := 19
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter." }

def fedUni2002AcademicQuorumText : StatutoryText :=
  { act := "Federal Universities Ordinance, 2002"
    citation := "Section 21(5)"
    pdfFile := fedUni2002Pdf
    pdfPage := 20
    verbatim := "The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def fedUni2002Text : StatutoryText :=
  { act := "Federal Universities Ordinance, 2002"
    citation := "Section 16(5), (9)–(10)"
    pdfFile := fedUni2002Pdf
    pdfPage := 15
    verbatim := "The Senate shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be two thirds of its membership, a fraction being counted as one." }

/-- **#4 Federal Universities Ordinance, 2002 (Ord. No. CXX of 2002).**
Model federal university framework charter (Schedule lists 7 existing federal universities for
Gazette notification; transitory first VC for a newly established university serves 3 years under
s. 41(4)). Establishes the canonical 3-tier HEC governance template: Senate (2/3 rounded up,
2/yr, casting vote), Syndicate (1/2 rounded up, 4/yr), Academic Council (1/2 rounded up, 4/yr). -/
def fedUni2002 : UniversityCharter :=
  { shortName := "Federal Universities (2002)"
    act := "Federal Universities Ordinance, 2002 (Ord. No. CXX of 2002)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Senate"
          quorum := .fraction 2 3 true
          minMeetingsPerYear := some 2
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := true }
      , { bodyName := "Syndicate"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Academic Council"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false } ] }

/-! ### 5. Health Services Academy (Restructuring) Act, 2018 -/

def hsa2018VcText : StatutoryText :=
  { act := "Health Services Academy (Restructuring) Act, 2018"
    citation := "Section 12(4)"
    pdfFile := hsa2018Pdf
    pdfPage := 14
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of five years on such terms and conditions as may be prescribed by statutes." }

def hsa2018SyndicateText : StatutoryText :=
  { act := "Health Services Academy (Restructuring) Act, 2018"
    citation := "Section 21(2), (4)–(5)"
    pdfFile := hsa2018Pdf
    pdfPage := 20
    verbatim := "Members of the Syndicate, other than ex officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of a year." }

def hsa2018AcademicText : StatutoryText :=
  { act := "Health Services Academy (Restructuring) Act, 2018"
    citation := "Section 23(4)–(6)"
    pdfFile := hsa2018Pdf
    pdfPage := 23
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def hsa2018RepealText : StatutoryText :=
  { act := "Health Services Academy (Restructuring) Act, 2018"
    citation := "Section 41(1)"
    pdfFile := hsa2018Pdf
    pdfPage := 29
    verbatim := "The Health Services Academy Ordinance, 2002 (LXI of 2002), hereinafter called as the repealed Ordinance, is hereby repealed." }

def hsa2018Text : StatutoryText :=
  { act := "Health Services Academy (Restructuring) Act, 2018"
    citation := "Section 18(4)–(5), (9)–(10)"
    pdfFile := hsa2018Pdf
    pdfPage := 18
    verbatim := "Members of the Senate, other than ex officio members, shall hold office for three year. | The Senate shall meet at least twice in a calendar year. | In the event of members being evenly divided on any natter, the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be two-thirds of its membership, a fraction being counted as one." }

/-- **#5 Health Services Academy (Restructuring) Act, 2018 (Act No. XXIV of 2018).**
Reconstitutes HSA as a degree-awarding institute and repeals the 2002 Ordinance under s. 41(1).
Printing typo: s. 41(1) cites the repealed Ordinance as `"LXI of 2002"`, whereas ss. 2(ii) and
3(1) correctly print `"LXII of 2002"`. The Vice-Chancellor is the
chief executive officer (s. 11(2), renewable 5-year tenure under s. 12(4); transitory first VC 3
years under s. 42(2)); a subordinate Rector also exists under s. 13. General employee retirement at
age 60 (s. 33(2)) does not cap VC appointment age. -/
def hsa2018 : UniversityCharter :=
  { shortName := "HSA (2018)"
    act := "Health Services Academy (Restructuring) Act, 2018 (Act No. XXIV of 2018)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Senate"
          quorum := .fraction 2 3 true
          minMeetingsPerYear := some 2
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := true }
      , { bodyName := "Syndicate"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Academic Council"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false } ] }

/-! ### 6. Health Services Academy Ordinance, 2002 (repealed by #5) -/

def hsa2002TermText : StatutoryText :=
  { act := "Health Services Academy Ordinance, 2002"
    citation := "Section 7(1)"
    pdfFile := hsa2002Pdf
    pdfPage := 6
    verbatim := "The term of members, other than ex officio members, shall be three years." }

def hsa2002ExecDirText : StatutoryText :=
  { act := "Health Services Academy Ordinance, 2002"
    citation := "Section 14(1)"
    pdfFile := hsa2002Pdf
    pdfPage := 10
    verbatim := "The Executive Director shall be the chief-executive officer of the Academy and shall be appointed by the Federal Government on such terms and conditions as it may determine." }

def hsa2002Text : StatutoryText :=
  { act := "Health Services Academy Ordinance, 2002"
    citation := "Sections 9(1)–(3), 10, 11(1)"
    pdfFile := hsa2002Pdf
    pdfPage := 8
    verbatim := "The Board shall meet at least twice a year | The quorum for the meeting of the Board shall not be less than six members, a fraction being counted as one. | the Chairman of the board shall have, and exercise, a casting vote. | The Academy shall have Academic Advisory Council | shall vest in the Executive Committee" }

/-- **#6 Health Services Academy Ordinance, 2002 (Ord. No. LXII of 2002 — repealed by Act XXIV of
2018).** Historical pre-restructuring charter retained for direct structural comparison with
`hsa2018`. Drafting quirk: s. 9(2) fixes Board quorum at `"not be less than six members"` yet
retains the boilerplate phrase `"a fraction being counted as one"`. Quorums for the Academic
Advisory Council (s. 10) and Executive Committee (s. 11) are omitted/delegated. -/
def hsa2002 : UniversityCharter :=
  { shortName := "HSA (2002)"
    act := "Health Services Academy Ordinance, 2002 (Ord. No. LXII of 2002)"
    vcOrRectorTitle := "Executive Director"
    vcTermYears := none
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors"
          quorum := .fixedCount 6
          minMeetingsPerYear := some 2
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := true }
      , { bodyName := "Academic Advisory Council"
          quorum := .delegated
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := none
          hasCastingVote := false }
      , { bodyName := "Executive Committee"
          quorum := .delegated
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := none
          hasCastingVote := false } ] }

/-! ### 7. International Institute of Science, Arts and Technology Act, 2022 -/

def iisat2022VcText : StatutoryText :=
  { act := "International Institute of Science, Arts and Technology Act, 2022"
    citation := "Section 13(4)"
    pdfFile := iisat2022Pdf
    pdfPage := 12
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of four years on terms and conditions prescribed by Statutes." }

def iisat2022BogTermText : StatutoryText :=
  { act := "International Institute of Science, Arts and Technology Act, 2022"
    citation := "Section 21(4)"
    pdfFile := iisat2022Pdf
    pdfPage := 19
    verbatim := "Members of the Board of Governors, other than ex-officio members, shall hold office for three years." }

def iisat2022SyndicateText : StatutoryText :=
  { act := "International Institute of Science, Arts and Technology Act, 2022"
    citation := "Section 24(2), (4)–(5)"
    pdfFile := iisat2022Pdf
    pdfPage := 22
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def iisat2022AcademicText : StatutoryText :=
  { act := "International Institute of Science, Arts and Technology Act, 2022"
    citation := "Section 26(3)–(5)"
    pdfFile := iisat2022Pdf
    pdfPage := 24
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def iisat2022Text : StatutoryText :=
  { act := "International Institute of Science, Arts and Technology Act, 2022"
    citation := "Section 21(5), (9)–(10)"
    pdfFile := iisat2022Pdf
    pdfPage := 20
    verbatim := "The Board of Governors shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board of Governors shall be two thirds of its membership, a fraction being counted as one." }

/-- **#7 International Institute of Science, Arts and Technology Act, 2022 (Act No. XIV of 2022).**
Private-sector federal institute sponsored by Techdamics (Pvt.) Ltd. Follows the full 3-tier HEC
quorum and meeting structure, with a 4-year renewable Vice-Chancellor tenure (s. 13(4)). -/
def iisat2022 : UniversityCharter :=
  { shortName := "IISAT (2022)"
    act := "International Institute of Science, Arts and Technology Act, 2022 (Act No. XIV of 2022)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors"
          quorum := .fraction 2 3 true
          minMeetingsPerYear := some 2
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := true }
      , { bodyName := "Syndicate"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Academic Council"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false } ] }

/-! ### 8. Iqbal Academy Ordinance, 1962 -/

def iqbal1962Text : StatutoryText :=
  { act := "Iqbal Academy Ordinance, 1962"
    citation := "Sections 17(3), 19(1), 20(1)"
    pdfFile := iqbal1962Pdf
    pdfPage := 7
    verbatim := "Members other than ex-officio Members of the Governing Body shall hold office for a period of three years. | There shall be an Executive Committee for managing the day to day affairs of the Academy. | The Director shall be appointed by the Governing Body for such period and on such terms and conditions of service as may be prescribed." }

/-- **#8 Iqbal Academy Ordinance, 1962 (Ord. No. XXVI of 1962, amended through Act No. XXXIX of
2026).** Statutory national academy (affiliated to the Institute of Islamic Research under s. 6).
Director's tenure and both bodies' quorums and meeting schedules are delegated to rules (ss. 18(3),
19(4), 20(1)); non-ex-officio Governing Body members hold 3-year terms (s. 17(3)). -/
def iqbal1962 : UniversityCharter :=
  { shortName := "Iqbal Academy (1962)"
    act := "Iqbal Academy Ordinance, 1962 (Ord. No. XXVI of 1962)"
    vcOrRectorTitle := "Director"
    vcTermYears := none
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Governing Body"
          quorum := .delegated
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Executive Committee"
          quorum := .delegated
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := none
          hasCastingVote := false } ] }

/-! ### 9. Islamabad University of Health Sciences and Emerging Technologies, Islamabad Act, 2024 -/

def iuhset2024VcText : StatutoryText :=
  { act := "Islamabad University of Health Sciences and Emerging Technologies, Islamabad Act, 2024"
    citation := "Section 14(1), (4)"
    pdfFile := iuhset2024Pdf
    pdfPage := 12
    verbatim := "The Vice-Chancellor shall be appointed by the Chancellor on the basis of recommendations made by the Board of Governors initially for a period of four years. | The tenure of Vice-Chancellor shall be renewed for another term of four years by the Chancellor on receipt of a resolution of the Board of Governors." }

def iuhset2024BogTermText : StatutoryText :=
  { act := "Islamabad University of Health Sciences and Emerging Technologies, Islamabad Act, 2024"
    citation := "Section 25(3)"
    pdfFile := iuhset2024Pdf
    pdfPage := 20
    verbatim := "The Members of the Board, other than ex-officio members shall hold office for three years from the date of appointment:" }

def iuhset2024AcademicText : StatutoryText :=
  { act := "Islamabad University of Health Sciences and Emerging Technologies, Islamabad Act, 2024"
    citation := "Section 27(2)–(4)"
    pdfFile := iuhset2024Pdf
    pdfPage := 24
    verbatim := "The Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def iuhset2024SelectionText : StatutoryText :=
  { act := "Islamabad University of Health Sciences and Emerging Technologies, Islamabad Act, 2024"
    citation := "Schedule (First Statutes), para 7(2)–(3)"
    pdfFile := iuhset2024Pdf
    pdfPage := 35
    verbatim := "The members of the Selection Board shall hold office for three years. | The quorum for meeting of the Selection Board shall be four members." }

def iuhset2024FinanceText : StatutoryText :=
  { act := "Islamabad University of Health Sciences and Emerging Technologies, Islamabad Act, 2024"
    citation := "Schedule (First Statutes), para 8(2)"
    pdfFile := iuhset2024Pdf
    pdfPage := 36
    verbatim := "The quorum for a meeting of the finance and planning committee shall be four members." }

def iuhset2024Text : StatutoryText :=
  { act := "Islamabad University of Health Sciences and Emerging Technologies, Islamabad Act, 2024"
    citation := "Section 25(4), (8), (10)"
    pdfFile := iuhset2024Pdf
    pdfPage := 21
    verbatim := "The BoG shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the BoG shall be two thirds of its membership, a fraction being counted as one." }

/-- **#9 Islamabad University of Health Sciences and Emerging Technologies, Islamabad Act, 2024
(Act No. I of 2024).** Two-tier main charter (Board of Governors + Academic Council; no Syndicate)
plus enacted Schedule First Statutes (Selection Board & Finance and Planning Committee both fixed
at quorum 4; Board of Faculty, Board of Studies, and BASR at 1/2 rounded up with 3-year terms;
Discipline Committee fixed at quorum 4 with 2-year terms). One of only two charters in this batch
that caps VC renewals: initial 4 years + renewal `"for another term of four years"` (2 terms = 8
years max, s. 14(1), (4)). Drafting anomalies: s. 25(3) proviso drops `"no"` before `"may serve"`,
and s. 27(1)(l) & (o) list `"the Controller of Examinations"` twice. -/
def iuhset2024 : UniversityCharter :=
  { shortName := "IUHSET (2024)"
    act := "Islamabad University of Health Sciences and Emerging Technologies, Islamabad Act, 2024 (Act No. I of 2024)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4
    vcMaxTerms := some 2
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors"
          quorum := .fraction 2 3 true
          minMeetingsPerYear := some 2
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := true }
      , { bodyName := "Academic Council"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Selection Board"
          quorum := .fixedCount 4
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Finance and Planning Committee"
          quorum := .fixedCount 4
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := none
          hasCastingVote := false } ] }

/-! ### 10. Kalam Bibi International Women Institute Bannu Act, 2023 -/

def kalamBibi2023VcText : StatutoryText :=
  { act := "Kalam Bibi International Women Institute Bannu Act, 2023"
    citation := "Section 13(4)"
    pdfFile := kalamBibi2023Pdf
    pdfPage := 12
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of four years on the terms and conditions prescribed by the Statute. The tenure of an incumbent Vice-Chancellor of the Institute shall be renewed once by the Chancellor on receipt of a resolution of the Senate in support of such renewal:" }

def kalamBibi2023SyndicateTermText : StatutoryText :=
  { act := "Kalam Bibi International Women Institute Bannu Act, 2023"
    citation := "Section 24(3)"
    pdfFile := kalamBibi2023Pdf
    pdfPage := 22
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for three years." }

def kalamBibi2023SyndicateQuorumText : StatutoryText :=
  { act := "Kalam Bibi International Women Institute Bannu Act, 2023"
    citation := "Section 24(5)–(6)"
    pdfFile := kalamBibi2023Pdf
    pdfPage := 23
    verbatim := "The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def kalamBibi2023AcademicText : StatutoryText :=
  { act := "Kalam Bibi International Women Institute Bannu Act, 2023"
    citation := "Section 26(3)–(5)"
    pdfFile := kalamBibi2023Pdf
    pdfPage := 25
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter of the year. | The quorum for meeting of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def kalamBibi2023Text : StatutoryText :=
  { act := "Kalam Bibi International Women Institute Bannu Act, 2023"
    citation := "Section 21(4)–(5), (8)–(9)"
    pdfFile := kalamBibi2023Pdf
    pdfPage := 20
    verbatim := "Members of the Senate, other than ex-officio members, shall hold office for three years. | The Senate shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be two-third of its membership, a fraction being counted as one." }

/-- **#10 Kalam Bibi International Women Institute Bannu Act, 2023 (Act No. [unnumbered] of
2023).** Full 3-tier HEC-model charter capping direct VC renewal at `"renewed once"` (2 terms ×
4 years = 8 years by renewal, s. 13(4)). The second proviso to s. 13(4) is a transitional rule:
the `"present incumbent Vice-Chancellor"` gets no extension of tenure but, subject to eligibility,
may again compete for the post; it is not a general rule about re-competing after two terms.
Printing anomalies: Gazette Act number is left blank (`ACT No. OF 2023`), and body section
numbering is offset by +1 relative to the Table of Contents from body s. 7 onwards (body s. 6 on
the principal seat at Bannu has no TOC entry). -/
def kalamBibi2023 : UniversityCharter :=
  { shortName := "Kalam Bibi (2023)"
    act := "Kalam Bibi International Women Institute Bannu Act, 2023 (Act No. [unnumbered] of 2023)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4
    vcMaxTerms := some 2
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Senate"
          quorum := .fraction 2 3 true
          minMeetingsPerYear := some 2
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := true }
      , { bodyName := "Syndicate"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Academic Council"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false } ] }

/-! ### 11. King Hamad University of Nursing and Associated Medical Sciences Act, 2025 -/

def kingHamad2025VcText : StatutoryText :=
  { act := "King Hamad University of Nursing and Associated Medical Sciences Act, 2025"
    citation := "Section 14(4)"
    pdfFile := kingHamad2025Pdf
    pdfPage := 15
    verbatim := "The Vice Chancellor shall be appointed for a renewable tenure of four years on the terms and conditions prescribed by the Statute." }

def kingHamad2025SenateMeetingsText : StatutoryText :=
  { act := "King Hamad University of Nursing and Associated Medical Sciences Act, 2025"
    citation := "Section 19(5)–(6), (10)"
    pdfFile := kingHamad2025Pdf
    pdfPage := 19
    verbatim := "Members of the Senate, other than ex-officio members, shall hold office for three years. | The Senate shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter, the person presiding over the meeting shall have a casting vote." }

def kingHamad2025SyndicateText : StatutoryText :=
  { act := "King Hamad University of Nursing and Associated Medical Sciences Act, 2025"
    citation := "Section 21(2), (4), (7)"
    pdfFile := kingHamad2025Pdf
    pdfPage := 22
    verbatim := "Members of the Syndicate, other than ex officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def kingHamad2025AcademicText : StatutoryText :=
  { act := "King Hamad University of Nursing and Associated Medical Sciences Act, 2025"
    citation := "Section 23(3), (5)–(6)"
    pdfFile := kingHamad2025Pdf
    pdfPage := 24
    verbatim := "Members of the Academic Council, other than ex-officio members, shall hold office for three years. | The Academic Council shall meet at least once in each quarter of the year. | The quorum for meetings of the Academic Council shall be one half of the total number of members, a fraction being counted as one." }

def kingHamad2025FinanceText : StatutoryText :=
  { act := "King Hamad University of Nursing and Associated Medical Sciences Act, 2025"
    citation := "Schedule (First Statutes), para 9(2)–(3)"
    pdfFile := kingHamad2025Pdf
    pdfPage := 42
    verbatim := "The term of office of the members other than the ex-officio members shall be three years. | The quorum for a meeting of the Finance end Planning Committee shall be five." }

def kingHamad2025Text : StatutoryText :=
  { act := "King Hamad University of Nursing and Associated Medical Sciences Act, 2025"
    citation := "Section 19(11)"
    pdfFile := kingHamad2025Pdf
    pdfPage := 20
    verbatim := "The quorum for a meeting of the Senate shall, be two-thirds of its total membership, a fraction being counted as one." }

/-- **#11 King Hamad University of Nursing and Associated Medical Sciences Act, 2025 (Act No. XXXIX
of 2025).** Full 3-tier HEC-model university (including a Bahrain Embassy nominee on the Senate,
s. 19(1)(j)) with a 4-year renewable VC tenure (s. 14(4); first VC up to 4 years under s. 54(1))
and enacted Schedule First Statutes. Primary-source drafting anomaly: Schedule para 7(1)(b) prints
the FPSC nominee rank as `"BPS-26"` (Pakistan BPS caps at 22) and para 7(3) prints the Selection
Board quorum as `"sixty"` for a 6–7 member board (clearly garbled from `"six"` or `"sixty percent"`;
hence Selection Board is omitted from the numeric list below rather than encoding `fixedCount 60`).
Schedule also defines Affiliation & Discipline Committees (quorum 4, 3-year/2-year terms) and
Boards of Faculty/Studies/BASR (1/2 rounded up, 3-year terms). -/
def kingHamad2025 : UniversityCharter :=
  { shortName := "King Hamad (2025)"
    act := "King Hamad University of Nursing and Associated Medical Sciences Act, 2025 (Act No. XXXIX of 2025)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Senate"
          quorum := .fraction 2 3 true
          minMeetingsPerYear := some 2
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := true }
      , { bodyName := "Syndicate"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Academic Council"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Finance and Planning Committee"
          quorum := .fixedCount 5
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false } ] }

/-! ### 12. Military College of Engineering, Risalpur (Degree) Ordinance, 1962 -/

def mce1962Text : StatutoryText :=
  { act := "Military College of Engineering, Risalpur (Degree) Ordinance, 1962"
    citation := "Sections 5(1), 6"
    pdfFile := mce1962Pdf
    pdfPage := 3
    verbatim := "There shall be a Commandant of the College who shall be appointed by the Controlling Authority on such terms and conditions as it may determine. | There shall be an Academic Board consisting of__ (a) the Commandant who shall be the Chairman of the Academic Board;" }

/-- **#12 Military College of Engineering, Risalpur (Degree) Ordinance, 1962 (Ord. No. XVII of
1962).** Compact 13-section degree-awarding charter empowering conferment of the Bachelor of Civil
Engineering degree (even retroactively, s. 3(2)(b)) under the Engineer-in-Chief of the Pakistan
Army as Controlling Authority (s. 4(1)). Creates no Senate or Board of Governors: only a
Commandant on Controlling-Authority terms (s. 5) and an Academic Board (s. 6) whose quorum,
meetings, and procedures are wholly delegated to Federal Government rules / Controlling Authority
regulations (ss. 8–9). -/
def mce1962 : UniversityCharter :=
  { shortName := "MCE Risalpur (1962)"
    act := "Military College of Engineering, Risalpur (Degree) Ordinance, 1962 (Ord. No. XVII of 1962)"
    vcOrRectorTitle := "Commandant"
    vcTermYears := none
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Academic Board"
          quorum := .delegated
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := none
          hasCastingVote := false } ] }

/-! ### 13. My University Islamabad Act, 2013 -/

def myUni2013VcText : StatutoryText :=
  { act := "My University Islamabad Act, 2013"
    citation := "Section 13(5)"
    pdfFile := myUni2013Pdf
    pdfPage := 12
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of five years on terms and conditions prescribed by statutes." }

def myUni2013VetoText : StatutoryText :=
  { act := "My University Islamabad Act, 2013"
    citation := "Section 19(3)"
    pdfFile := myUni2013Pdf
    pdfPage := 16
    verbatim := "All appointments to the Board shall be made by the Chancellor in consultation of the Board of trustees and the Chairman of the Board will be permanent member of the Board with veto powers." }

def myUni2013BogTermText : StatutoryText :=
  { act := "My University Islamabad Act, 2013"
    citation := "Section 19(4)"
    pdfFile := myUni2013Pdf
    pdfPage := 16
    verbatim := "Members of the Board, other than ex-officio members, shall hold office for three years." }

def myUni2013ExecText : StatutoryText :=
  { act := "My University Islamabad Act, 2013"
    citation := "Section 21(2), (4)–(5)"
    pdfFile := myUni2013Pdf
    pdfPage := 19
    verbatim := "Members of the Executive Committee, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Executive Committee shall be one-half of the total number of members, a fraction being counted as one. | The Executive Committee shall meet at least once in each quarter of the year." }

def myUni2013AcademicText : StatutoryText :=
  { act := "My University Islamabad Act, 2013"
    citation := "Section 23(1)"
    pdfFile := myUni2013Pdf
    pdfPage := 20
    verbatim := "The Academic Council of the University shall be the academic body of the University and shall by statues have the powers to lay down proper standards of" }

def myUni2013BasrText : StatutoryText :=
  { act := "My University Islamabad Act, 2013"
    citation := "Section 23(7)(f)"
    pdfFile := myUni2013Pdf
    pdfPage := 22
    verbatim := "term of the members of Board of advance studies shall be other than the exofficio member shall be three years and the quorum will be one half of total number of members." }

def myUni2013FinanceText : StatutoryText :=
  { act := "My University Islamabad Act, 2013"
    citation := "Section 30(1)"
    pdfFile := myUni2013Pdf
    pdfPage := 24
    verbatim := "The quorum of the meeting shall be five and the term of nominated members will be three years." }

def myUni2013Text : StatutoryText :=
  { act := "My University Islamabad Act, 2013"
    citation := "Section 19(5), (9)–(10)"
    pdfFile := myUni2013Pdf
    pdfPage := 17
    verbatim := "The Board shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter, the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board shall be two thirds of its membership, a fraction being counted as one." }

/-- **#13 My University Islamabad Act, 2013 (Act No. VII of 2013).**
Private trust-sponsored university with distinctive governance departures. Section 19(3) provides
that `"the Chairman of the Board will be permanent member of the Board with veto powers"`
(`myUni2013VetoText`); since the sentence follows a reference to the Board of trustees, the text
does not make clear which Board's Chairman is meant. This veto lies outside the simple-majority /
casting-vote model of `UniBodyGov` and is not encoded. VC removal requires only `"simple
majority"` (s. 13(6)), Academic Council composition/quorum is omitted from s. 23 (delegated to
Statutes; no Schedule is printed in the PDF), and Finance and Planning Committee is fixed directly
in s. 30(1) (quorum 5, 3-year nominated terms). The BASR quorum `"one half of total number of
members"` (s. 23(7)(f)) omits `"a fraction being counted as one"`, but a quorum of one half still
requires at least half the members, so it is modelled as a ceiling (`roundUp := true`). -/
def myUni2013 : UniversityCharter :=
  { shortName := "My University (2013)"
    act := "My University Islamabad Act, 2013 (Act No. VII of 2013)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors"
          quorum := .fraction 2 3 true
          minMeetingsPerYear := some 2
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := true }
      , { bodyName := "Executive Committee"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Academic Council"
          quorum := .delegated
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := none
          hasCastingVote := false }
      , { bodyName := "Board of Advanced Studies and Research"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Finance and Planning Committee"
          quorum := .fixedCount 5
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false } ] }

/-! ### 14. National College of Arts Institute Act, 2021 -/

def nca2021VcText : StatutoryText :=
  { act := "National College of Arts Institute Act, 2021"
    citation := "Section 11(4)"
    pdfFile := nca2021Pdf
    pdfPage := 11
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of five years on terms and conditions prescribed by Statute." }

def nca2021SyndicateTermText : StatutoryText :=
  { act := "National College of Arts Institute Act, 2021"
    citation := "Section 19(4)"
    pdfFile := nca2021Pdf
    pdfPage := 16
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for three" }

def nca2021SyndicateQuorumText : StatutoryText :=
  { act := "National College of Arts Institute Act, 2021"
    citation := "Section 19(6)–(7)"
    pdfFile := nca2021Pdf
    pdfPage := 17
    verbatim := "The quorum for a meeting of the Syndicate shall be one-third of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def nca2021AcademicText : StatutoryText :=
  { act := "National College of Arts Institute Act, 2021"
    citation := "Section 21(3)–(5)"
    pdfFile := nca2021Pdf
    pdfPage := 19
    verbatim := "members, shall hold office for three years. | The Academic Council shall meet at least once in each quarter ofthe year. | The quorum for meeting of the Academic Council shall be one third of the total number of members, a fraction being counted as one." }

def nca2021RepealText : StatutoryText :=
  { act := "National College of Arts Institute Act, 2021"
    citation := "Section 40(1)"
    pdfFile := nca2021Pdf
    pdfPage := 24
    verbatim := "On the commencement of this Act, the National College of Arts Ordinance, 1985 (XXVIII of 1985), shall stand repealed." }

def nca2021Text : StatutoryText :=
  { act := "National College of Arts Institute Act, 2021"
    citation := "Section 16(5)–(6), (8)–(9)"
    pdfFile := nca2021Pdf
    pdfPage := 14
    verbatim := "Members of the Board of Governors, other than ex-officio members, shall hold office for three years: | The Board of Governors shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Board of Governors shall be onehalf of its membership, a fraction being counted as one" }

/-- **#14 National College of Arts Institute Act, 2021 (Act No. XXVII of 2021).**
Reconstitutes NCA Lahore and repeals the 1985 Ordinance (s. 40(1)). Displays a uniquely lowered
three-tier quorum profile (`1/2`, `1/3`, `1/3` — all rounded up) compared to the standard HEC
(`2/3`, `1/2`, `1/2`) model. Incumbent Principal became first VC for a full 5-year term (s. 39(2)). -/
def nca2021 : UniversityCharter :=
  { shortName := "NCA (2021)"
    act := "National College of Arts Institute Act, 2021 (Act No. XXVII of 2021)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 5
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 2
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := true }
      , { bodyName := "Syndicate"
          quorum := .fraction 1 3 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Academic Council"
          quorum := .fraction 1 3 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false } ] }

/-! ### 15. National College of Arts Ordinance, 1985 (repealed by #14) -/

def nca1985PrincipalText : StatutoryText :=
  { act := "National College of Arts Ordinance, 1985"
    citation := "Section 9(2)"
    pdfFile := nca1985Pdf
    pdfPage := 4
    verbatim := "The Principal shall hold office during the pleasure of the Controlling Authority for a term not exceeding four years, and shall be eligible for re-appointment." }

def nca1985ExecText : StatutoryText :=
  { act := "National College of Arts Ordinance, 1985"
    citation := "Schedule (First Regulations), para 1(3)–(4)"
    pdfFile := nca1985Pdf
    pdfPage := 10
    verbatim := "Members other than ex-officio members shall hold office for two years. | The quorum for a meeting of the Committee shall be one-half of the total number of members, a fraction being counted as one." }

def nca1985AcademicText : StatutoryText :=
  { act := "National College of Arts Ordinance, 1985"
    citation := "Schedule (First Regulations), para 3(2)–(3)"
    pdfFile := nca1985Pdf
    pdfPage := 11
    verbatim := "Members other than ex-officio members shall hold office for two years. | The quorum for meeting of the Committee shall be one half of the total number of members, a fraction being counted as one." }

def nca1985FinanceText : StatutoryText :=
  { act := "National College of Arts Ordinance, 1985"
    citation := "Schedule (First Regulations), para 5(2)–(3)"
    pdfFile := nca1985Pdf
    pdfPage := 12
    verbatim := "The Members, other than ex-officio members, shall hold office for two years. | The quorum for a meeting of the Finance and Planning Committee shall be four." }

def nca1985SelectionText : StatutoryText :=
  { act := "National College of Arts Ordinance, 1985"
    citation := "Schedule (First Regulations), para 7(3)–(4)"
    pdfFile := nca1985Pdf
    pdfPage := 13
    verbatim := "The members nominated under clause (iii) shall hold office for two years. | The quorum for a meeting of the Selection Committee shall be four." }

def nca1985Text : StatutoryText :=
  { act := "National College of Arts Ordinance, 1985"
    citation := "Section 10(2)–(3)"
    pdfFile := nca1985Pdf
    pdfPage := 6
    verbatim := "Members other than ex-officio member shall hold office for two years. | The quorum for a meeting of the Board shall be one half of the total number of members, a fraction being counted as one." }

/-- **#15 National College of Arts Ordinance, 1985 (Ord. No. XXVIII of 1985 — repealed by Act XXVII
of 2021).** Historical degree-awarding charter retained for comparison with `nca2021`. Uniquely in
this 20-charter batch, EVERY non-ex-officio governing body member serves a **2-year** term (s. 10(2)
and Schedule First Regulations paras 1, 3, 5, 7), and no statutory meeting-frequency floor or
casting vote is specified. Note s. 11(4) (p. 7) redundantly repeats `"not be less than half of its
members"` for Board quorum. The Principal holds office `"for a term not exceeding four years"`
(s. 9(2)), so `vcTermYears := some 4` is a ceiling (`vcTermIsCeiling := true`). -/
def nca1985 : UniversityCharter :=
  { shortName := "NCA (1985)"
    act := "National College of Arts Ordinance, 1985 (Ord. No. XXVIII of 1985)"
    vcOrRectorTitle := "Principal"
    vcTermYears := some 4
    vcTermIsCeiling := true
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := some 2
          hasCastingVote := false }
      , { bodyName := "Executive Committee"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := some 2
          hasCastingVote := false }
      , { bodyName := "Academic Committee"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := some 2
          hasCastingVote := false }
      , { bodyName := "Finance and Planning Committee"
          quorum := .fixedCount 4
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := some 2
          hasCastingVote := false }
      , { bodyName := "Selection Committee"
          quorum := .fixedCount 4
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := some 2
          hasCastingVote := false } ] }

/-! ### 16. National Defence University Act, 2011 -/

def ndu2011PresidentText : StatutoryText :=
  { act := "National Defence University Act, 2011"
    citation := "Section 11(2)"
    pdfFile := ndu2011Pdf
    pdfPage := 12
    verbatim := "The President shall be appointed for a renewable tenure of five years or less on terms and conditions prescribed by the Statutes." }

def ndu2011SenateTermText : StatutoryText :=
  { act := "National Defence University Act, 2011"
    citation := "Section 16(4)"
    pdfFile := ndu2011Pdf
    pdfPage := 15
    verbatim := "Members of the Senate, other than ex-officio members, shall hold office for three years." }

def ndu2011SyndicateText : StatutoryText :=
  { act := "National Defence University Act, 2011"
    citation := "Section 19(2), (4)–(5)"
    pdfFile := ndu2011Pdf
    pdfPage := 18
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of a year." }

def ndu2011AcademicText : StatutoryText :=
  { act := "National Defence University Act, 2011"
    citation := "Section 21(5)–(7)"
    pdfFile := ndu2011Pdf
    pdfPage := 20
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one-half of the total number of members, a fraction being counted as one." }

def ndu2011Text : StatutoryText :=
  { act := "National Defence University Act, 2011"
    citation := "Section 16(5), (9)–(10)"
    pdfFile := ndu2011Pdf
    pdfPage := 16
    verbatim := "The Senate shall meet at least twice in a calendar year. | In the event of the members being evenly divided on any matter the person presiding over the meeting shall have a casting vote. | The quorum for a meeting of the Senate shall be two-thirds of its membership, a fraction being counted as one." }

/-- **#16 National Defence University Act, 2011 (Act No. XIII of 2011).**
Chief executive is the President — a senior Pakistan Army officer recommended by the Chief of the
Army Staff for a renewable tenure of `"five years or less"` (ss. 10–11), so `vcTermYears := some
5` is a ceiling (`vcTermIsCeiling := true`). Follows the full 3-tier
HEC governance template (`Senate`, `Syndicate`, `Academic Council`). Section 33(4) permits contract
re-employment of persons above age 60 without capping the President's age. -/
def ndu2011 : UniversityCharter :=
  { shortName := "NDU (2011)"
    act := "National Defence University Act, 2011 (Act No. XIII of 2011)"
    vcOrRectorTitle := "President"
    vcTermYears := some 5
    vcTermIsCeiling := true
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Senate"
          quorum := .fraction 2 3 true
          minMeetingsPerYear := some 2
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := true }
      , { bodyName := "Syndicate"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Academic Council"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false } ] }

/-! ### 17. National Excellence Institute Act, 2025 -/

def nei2025VcText : StatutoryText :=
  { act := "National Excellence Institute Act, 2025"
    citation := "Section 13(2)"
    pdfFile := nei2025Pdf
    pdfPage := 12
    verbatim := "The Vice-Chancellor shall be appointed for a renewable tenure of four years on terms and conditions prescribed by Statutes." }

def nei2025BogTermText : StatutoryText :=
  { act := "National Excellence Institute Act, 2025"
    citation := "Section 18(4), (7)"
    pdfFile := nei2025Pdf
    pdfPage := 15
    verbatim := "Members of the Board, other than ex-officio members, shall hold office for a term of three years and shall be eligible for reappointment on the expiry of their term of office. | The Board of Governors shall meet at least twice in a calendar year." }

def nei2025SyndicateText : StatutoryText :=
  { act := "National Excellence Institute Act, 2025"
    citation := "Section 21(2), (4)–(5)"
    pdfFile := nei2025Pdf
    pdfPage := 18
    verbatim := "Members of the Syndicate, other than ex-officio members, shall hold office for three years. | The quorum for a meeting of the Syndicate shall be one-half of the total number of members, a fraction being counted as one. | The Syndicate shall meet at least once in each quarter of the year." }

def nei2025AcademicText : StatutoryText :=
  { act := "National Excellence Institute Act, 2025"
    citation := "Section 23(3)–(5)"
    pdfFile := nei2025Pdf
    pdfPage := 20
    verbatim := "Members of the Academic Council shall hold office for three years. | The Academic Council shall meet at least once in each quarter. | The quorum for meetings of the Academic Council shall be one-half of the total number of members, a fraction being counted as one." }

def nei2025Text : StatutoryText :=
  { act := "National Excellence Institute Act, 2025"
    citation := "Section 18(11)–(12)"
    pdfFile := nei2025Pdf
    pdfPage := 16
    verbatim := "In the event of the members being evenly divided on any matter, the Chancellor shall have a casting vote. | The quorum for a meeting of the Board of Governors shall be one-half of its membership, a fraction being counted as one." }

/-- **#17 National Excellence Institute Act, 2025 (Act No. VII of 2025).**
Private-sector institute sponsored by CAM Foundation with a uniform **1/2 (rounded up)** quorum
across all three tiers (BoG, Syndicate, Academic Council), a 4-year renewable VC tenure (s. 13(2)),
and casting vote vested specifically in the Chancellor on the Board of Governors (s. 18(11)). -/
def nei2025 : UniversityCharter :=
  { shortName := "NEI (2025)"
    act := "National Excellence Institute Act, 2025 (Act No. VII of 2025)"
    vcOrRectorTitle := "Vice-Chancellor"
    vcTermYears := some 4
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 2
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := true }
      , { bodyName := "Syndicate"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Academic Council"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := some 4
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false } ] }

/-! ### 18. National Institute of Cardiovascular Diseases (Administration) Ordinance, 1979 -/

def nicvd1979MemberText : StatutoryText :=
  { act := "National Institute of Cardiovascular Diseases (Administration) Ordinance, 1979"
    citation := "Sections 9(1), 10(1)"
    pdfFile := nicvd1979Pdf
    pdfPage := 5
    verbatim := "Unless earlier removed by the Federal Government, the term of members, other than ex-officio members, shall be three years. | The Executive Director shall be the Secretary and Chief Executive Officer of the Institute" }

def nicvd1979Text : StatutoryText :=
  { act := "National Institute of Cardiovascular Diseases (Administration) Ordinance, 1979"
    citation := "Section 11(1)–(2)"
    pdfFile := nicvd1979Pdf
    pdfPage := 6
    verbatim := "not less than four meetings shall be held every year ; | not less than eight day’s notice shall be given to the members specifying the date, time and place of the meeting. | The Governing Body may regulate by regulations the procedure for its meetings." }

/-- **#18 National Institute of Cardiovascular Diseases (Administration) Ordinance, 1979 (Ord. No. I
of 1979).** Medical research and postgraduate training institute at Karachi headed by an Executive
Director appointed by the Federal Government (s. 7 item 4, s. 10). Governing Body holds ≥ 4
meetings/year on ≥ 8 days' notice (s. 11(1) proviso), with 3-year non-ex-officio member terms
(s. 9(1)), while quorum is delegated to regulations (s. 11(2)). -/
def nicvd1979 : UniversityCharter :=
  { shortName := "NICVD (1979)"
    act := "National Institute of Cardiovascular Diseases (Administration) Ordinance, 1979 (Ord. No. I of 1979)"
    vcOrRectorTitle := "Executive Director"
    vcTermYears := none
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Governing Body"
          quorum := .delegated
          minMeetingsPerYear := some 4
          noticeDays := some 8
          memberTermYears := some 3
          hasCastingVote := false } ] }

/-! ### 19. National Institute of Electronics Ordinance, 1979 -/

def nie1979DgText : StatutoryText :=
  { act := "National Institute of Electronics Ordinance, 1979"
    citation := "Section 6(1), (4)"
    pdfFile := nie1979Pdf
    pdfPage := 6
    verbatim := "The Director General shall be the chief executive of the Institute | The Director-General and a Director shall hold office for such period not exceeding three years as the Federal Government may determine at the time of his appointment and shall be eligible for re-appointment for such further period or periods, not exceeding three years at any one time, as the Federal Government may deem fit." }

def nie1979Text : StatutoryText :=
  { act := "National Institute of Electronics Ordinance, 1979"
    citation := "Sections 7(1), 8(1)–(2)"
    pdfFile := nie1979Pdf
    pdfPage := 7
    verbatim := "There shall be an Executive Committee of the Governing Body consisting of the Director-General and the Directors. | Provided that not less than four meetings shall be held every year and not less than eight days’ notice of a meeting shall be given to the members, specifying the date, time and place of the meeting. | To constitute a quorum at a meeting of the Governing Body, not less than five members, including the Director-General, shall be present." }

/-- **#19 National Institute of Electronics Ordinance, 1979 (Ord. No. III of 1979).**
Enacted 15 days after NICVD 1979 with identical 4-meetings/year and 8-days'-notice rules (s. 8(1)).
Governing Body quorum is `"not less than five members, including the Director-General"` (s. 8(2)):
`.fixedCount 5` records the headcount only; the further condition that the Director-General be
among those present is not encoded. Shortest statutory chief-executive tenure in this 20-charter
batch: a ceiling of `"such period not exceeding three years"`, renewable for periods `"not
exceeding three years at any one time"` (s. 6(4); `vcTermIsCeiling := true`). Executive Committee
(s. 7) procedures are delegated. -/
def nie1979 : UniversityCharter :=
  { shortName := "NIE (1979)"
    act := "National Institute of Electronics Ordinance, 1979 (Ord. No. III of 1979)"
    vcOrRectorTitle := "Director-General"
    vcTermYears := some 3
    vcTermIsCeiling := true
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Governing Body"
          quorum := .fixedCount 5
          minMeetingsPerYear := some 4
          noticeDays := some 8
          memberTermYears := none
          hasCastingVote := false }
      , { bodyName := "Executive Committee"
          quorum := .delegated
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := none
          hasCastingVote := false } ] }

/-! ### 20. National Institute of Folk and Traditional Heritage (Lok Virsa) Ordinance, 2002 -/

def lokVirsa2002TermText : StatutoryText :=
  { act := "National Institute of Folk and Traditional Heritage (Lok Virsa) Ordinance, 2002"
    citation := "Section 7(1)"
    pdfFile := lokVirsa2002Pdf
    pdfPage := 5
    verbatim := "the members of the Board, other than ex-officio members, shall hold office for a term of three years and shall be eligible for reappointment, but no person shall hold that office for more than two consecutive terms:" }

def lokVirsa2002Text : StatutoryText :=
  { act := "National Institute of Folk and Traditional Heritage (Lok Virsa) Ordinance, 2002"
    citation := "Sections 8(1), (3), 9, 10(1)"
    pdfFile := lokVirsa2002Pdf
    pdfPage := 6
    verbatim := "The meeting of the Board shall be held at least twice a year | Unless otherwise prescribed one-third of the total members in case of the Board and onehalf of the total members in case of the Executive Committee shall form a quorum | The Board shall be assisted by an Executive Committee, consisting of not less than three members | The Executive Director shall be the overall incharge of technical and administrative work of the Institute and shall be appointed by the Prime Minister on such terms and conditions as it may determine." }

/-- **#20 National Institute of Folk and Traditional Heritage (Lok Virsa) Ordinance, 2002 (Ord. No.
LIV of 2002, amended through Act No. L of 2026).**
Executive Director appointed on Prime-Minister-determined terms (s. 10(1), substituted by Act L of
2026). Section 8(3) sets the default quorums `"Unless otherwise prescribed"`, so regulations may
displace them. Both the Board of Governors (`"one-third of the total members"`) and Executive
Committee (`"one-half of the total members"`) quorums omit the standard `"a fraction being
counted as one"` proviso, but a quorum of one-third / one-half of the members still requires at
least that fraction to be present, so both are modelled as ceilings (`roundUp := true`): a
10-member Board needs `4`, since `3` is strictly less than one-third of `10`. -/
def lokVirsa2002 : UniversityCharter :=
  { shortName := "Lok Virsa (2002)"
    act := "National Institute of Folk and Traditional Heritage (Lok Virsa) Ordinance, 2002 (Ord. No. LIV of 2002)"
    vcOrRectorTitle := "Executive Director"
    vcTermYears := none
    vcMaxTerms := none
    vcAgeLimit := none
    governingBodies :=
      [ { bodyName := "Board of Governors"
          quorum := .fraction 1 3 true
          minMeetingsPerYear := some 2
          noticeDays := none
          memberTermYears := some 3
          hasCastingVote := false }
      , { bodyName := "Executive Committee"
          quorum := .fraction 1 2 true
          minMeetingsPerYear := none
          noticeDays := none
          memberTermYears := none
          hasCastingVote := false } ] }

/-- Complete 20-charter federal university, institute & academy governance registry (Part B). -/
def universitiesB : List UniversityCharter :=
  [ comsats2000
  , dawood2010
  , fja1997
  , fedUni2002
  , hsa2018
  , hsa2002
  , iisat2022
  , iqbal1962
  , iuhset2024
  , kalamBibi2023
  , kingHamad2025
  , mce1962
  , myUni2013
  , nca2021
  , nca1985
  , ndu2011
  , nei2025
  , nicvd1979
  , nie1979
  , lokVirsa2002 ]

/-! ## Part 4 — Universal Registry-Wide Zero-Axiom Theorems -/

private def checkAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: t => if p a then checkAll p t else false

private theorem forall_mem_of_checkAll {α : Type} (p : α → Bool) (P : α → Prop)
    (hsound : ∀ x, p x = true → P x) :
    ∀ (l : List α), checkAll p l = true → ∀ x, x ∈ l → P x
  | [], _, _, h => nomatch h
  | a :: t, hall, x, hx => by
    dsimp only [checkAll] at hall
    cases hpa : p a with
    | false =>
      rw [hpa, if_neg (by decide +kernel)] at hall
      cases hall
    | true =>
      rw [hpa, if_pos rfl] at hall
      cases hx with
      | head => exact hsound a hpa
      | tail _ hmem => exact forall_mem_of_checkAll p P hsound t hall x hmem

private def natGtZeroB (n : Nat) : Bool := 0 < n
private def natLeB (a b : Nat) : Bool := a ≤ b

private theorem pos_of_natGtZeroB {n : Nat} (h : natGtZeroB n = true) : 0 < n := by
  dsimp only [natGtZeroB] at h
  exact of_decide_eq_true h

private theorem le_of_natLeB {a b : Nat} (h : natLeB a b = true) : a ≤ b := by
  dsimp only [natLeB] at h
  exact of_decide_eq_true h

private theorem bool_and_elim {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem bool_or_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

private def quorumPositiveB : UniQuorum → Bool
  | .fixedCount n => natGtZeroB n
  | .fraction num den _ => natGtZeroB num && natLeB num den
  | .strictMajority => true
  | .delegated => true

private theorem quorumPositive_of_B (q : UniQuorum) (h : quorumPositiveB q = true) :
    quorumPositive q := by
  cases q with
  | fixedCount n => exact pos_of_natGtZeroB h
  | fraction num den roundUp =>
    dsimp only [quorumPositiveB] at h
    have ⟨h1, h2⟩ := bool_and_elim h
    exact ⟨pos_of_natGtZeroB h1, le_of_natLeB h2⟩
  | strictMajority => trivial
  | delegated => trivial

/-- **Registry size:** Part B contains exactly 20 federal university, institute & academy
charters. -/
theorem universitiesB_count : universitiesB.length = 20 := rfl

/-- **Total governing bodies formalized:** the 20 charters comprise exactly 58 distinct statutory
governing body records. -/
theorem universitiesB_total_bodies :
    (universitiesB.foldl (fun acc u => acc + u.governingBodies.length) 0) = 58 := rfl

/-- **Every charter establishes at least one statutory governing body.** -/
theorem all_charters_nonempty_bodies :
    ∀ u ∈ universitiesB, u.governingBodies ≠ [] :=
  forall_mem_of_checkAll
    (fun u => match u.governingBodies with | [] => false | _ :: _ => true)
    (fun u => u.governingBodies ≠ [])
    (fun u h hnil => by
      dsimp only at h
      rw [hnil] at h
      exact absurd h (by decide +kernel))
    universitiesB rfl

/-- **Universal quorum well-formedness:** across ALL 20 charters and ALL 58 governing bodies,
every fixed quorum count is strictly positive (`0 < n`) and every fractional quorum is a valid
positive fraction (`0 < num ∧ num ≤ den`, hence `0 < den`). -/
theorem all_body_quorums_positive :
    ∀ u ∈ universitiesB, ∀ b ∈ u.governingBodies, quorumPositive b.quorum :=
  forall_mem_of_checkAll
    (fun u => checkAll (fun b => quorumPositiveB b.quorum) u.governingBodies)
    (fun u => ∀ b ∈ u.governingBodies, quorumPositive b.quorum)
    (fun u hu =>
      forall_mem_of_checkAll
        (fun b => quorumPositiveB b.quorum)
        (fun b => quorumPositive b.quorum)
        (fun b hb => quorumPositive_of_B b.quorum hb)
        u.governingBodies hu)
    universitiesB rfl

/-- **Universal registry-wide quorum upper bound:** for EVERY fractional-quorum governing body
in `universitiesB` and EVERY total body membership size `total`, the computed quorum headcount
is defined and never exceeds `total`. -/
theorem all_registry_fraction_quorums_le_total :
    ∀ u ∈ universitiesB, ∀ b ∈ u.governingBodies,
      ∀ num den roundUp total,
        b.quorum = .fraction num den roundUp →
        ∃ m, minQuorum b.quorum total = some m ∧ m ≤ total := by
  intro u hu b hb num den roundUp total hq
  have hpos := all_body_quorums_positive u hu b hb
  rw [hq] at hpos
  have hden : 0 < den := Nat.lt_of_lt_of_le hpos.1 hpos.2
  rw [hq]
  exact quorum_le_total_for_valid_fractions num den total roundUp hden hpos.2

/-- **Universal chief-executive tenure positivity:** across ALL 20 charters, every prescribed
`vcTermYears`, `vcMaxTerms`, and `vcMaxServiceYears` is strictly positive. -/
theorem all_vc_terms_positive :
    ∀ u ∈ universitiesB, charterVcTermPositive u := by
  have hsound : ∀ u : UniversityCharter,
      ((match u.vcTermYears with | none => true | some y => natGtZeroB y) &&
       (match u.vcMaxTerms with | none => true | some c => natGtZeroB c)) = true →
      charterVcTermPositive u := by
    intro u h
    cases hy : u.vcTermYears with
    | none =>
      rw [hy] at h
      dsimp only at h
      cases hc : u.vcMaxTerms with
      | none =>
        refine ⟨?_, ?_, ?_⟩
        · intro _ heq; rw [hy] at heq; cases heq
        · intro _ heq; rw [hc] at heq; cases heq
        · intro tot htot; dsimp only [vcMaxServiceYears] at htot; rw [hy, hc] at htot; cases htot
      | some c =>
        rw [hc] at h
        dsimp only at h
        refine ⟨?_, ?_, ?_⟩
        · intro _ heq; rw [hy] at heq; cases heq
        · intro c' heq
          rw [hc] at heq
          have : c = c' := Option.some.inj heq
          rw [← this]
          exact pos_of_natGtZeroB h
        · intro tot htot; dsimp only [vcMaxServiceYears] at htot; rw [hy, hc] at htot; cases htot
    | some y =>
      rw [hy] at h
      dsimp only at h
      have ⟨h1, h2⟩ := bool_and_elim h
      have hypos : 0 < y := pos_of_natGtZeroB h1
      cases hc : u.vcMaxTerms with
      | none =>
        refine ⟨?_, ?_, ?_⟩
        · intro y' heq
          rw [hy] at heq
          have : y = y' := Option.some.inj heq
          rw [← this]
          exact hypos
        · intro _ heq; rw [hc] at heq; cases heq
        · intro tot htot; dsimp only [vcMaxServiceYears] at htot; rw [hy, hc] at htot; cases htot
      | some c =>
        rw [hc] at h2
        dsimp only at h2
        have hcpos : 0 < c := pos_of_natGtZeroB h2
        refine ⟨?_, ?_, ?_⟩
        · intro y' heq
          rw [hy] at heq
          have : y = y' := Option.some.inj heq
          rw [← this]
          exact hypos
        · intro c' heq
          rw [hc] at heq
          have : c = c' := Option.some.inj heq
          rw [← this]
          exact hcpos
        · intro tot htot
          dsimp only [vcMaxServiceYears] at htot
          rw [hy, hc] at htot
          have : y * c = tot := Option.some.inj htot
          rw [← this]
          exact z_mul_pos hypos hcpos
  exact forall_mem_of_checkAll _ charterVcTermPositive hsound universitiesB rfl

/-- **Universal VC tenure band:** whenever a charter in Part B prescribes a chief-executive tenure
(`vcTermYears = some yrs`), it lies within the 3-to-5-year band (`3 ≤ yrs ≤ 5`). This covers
both fixed terms and the three statutory ceilings (`vcTermIsCeiling = true`: NIE 1979 `≤ 3`,
NCA 1985 `≤ 4`, NDU 2011 `≤ 5`); for a ceiling the bound applies to the maximum single term, and
the actual appointment may be shorter. -/
theorem all_vc_terms_in_three_to_five_band :
    ∀ u ∈ universitiesB, ∀ yrs, u.vcTermYears = some yrs → 3 ≤ yrs ∧ yrs ≤ 5 :=
  forall_mem_of_checkAll
    (fun u => match u.vcTermYears with
      | none => true
      | some y => natLeB 3 y && natLeB y 5)
    (fun u => ∀ yrs, u.vcTermYears = some yrs → 3 ≤ yrs ∧ yrs ≤ 5)
    (fun u h yrs hy => by
      dsimp only at h
      rw [hy] at h
      dsimp only at h
      have ⟨h1, h2⟩ := bool_and_elim h
      exact ⟨le_of_natLeB h1, le_of_natLeB h2⟩)
    universitiesB rfl

/-- **Zero statutory VC age limits:** none of the 20 charters in Part B fixes a statutory upper
age limit on its chief executive. -/
theorem all_vc_age_limits_none :
    ∀ u ∈ universitiesB, u.vcAgeLimit = none :=
  forall_mem_of_checkAll
    (fun u => match u.vcAgeLimit with | none => true | some _ => false)
    (fun u => u.vcAgeLimit = none)
    (fun u h => by
      dsimp only at h
      cases ha : u.vcAgeLimit with
      | none => exact ha
      | some _ => rw [ha] at h; dsimp only at h; cases h)
    universitiesB rfl

/-- **Universal non-ex-officio member-term dichotomy:** every statutory member term across all 58
governing bodies in Part B is either **2 years** (NCA 1985) or **3 years** (all other charters
fixing member terms). -/
theorem all_body_member_terms_two_or_three :
    ∀ u ∈ universitiesB, ∀ b ∈ u.governingBodies, ∀ t,
      b.memberTermYears = some t → t = 2 ∨ t = 3 :=
  forall_mem_of_checkAll
    (fun u => checkAll
      (fun b => match b.memberTermYears with | none => true | some t => t.beq 2 || t.beq 3)
      u.governingBodies)
    (fun u => ∀ b ∈ u.governingBodies, ∀ t, b.memberTermYears = some t → t = 2 ∨ t = 3)
    (fun u hu =>
      forall_mem_of_checkAll
        (fun b => match b.memberTermYears with | none => true | some t => t.beq 2 || t.beq 3)
        (fun b => ∀ t, b.memberTermYears = some t → t = 2 ∨ t = 3)
        (fun b hb t ht => by
          dsimp only at hb
          rw [ht] at hb
          dsimp only at hb
          cases bool_or_elim hb with
          | inl h2 => exact Or.inl (Nat.eq_of_beq_eq_true h2)
          | inr h3 => exact Or.inr (Nat.eq_of_beq_eq_true h3))
        u.governingBodies hu)
    universitiesB rfl

/-- **Universal meeting-frequency dichotomy:** every statutory annual meeting floor across all 58
governing bodies in Part B is either **2/year** (semi-annual / max 6-month interval) or **4/year**
(quarterly). -/
theorem all_body_min_meetings_two_or_four :
    ∀ u ∈ universitiesB, ∀ b ∈ u.governingBodies, ∀ m,
      b.minMeetingsPerYear = some m → m = 2 ∨ m = 4 :=
  forall_mem_of_checkAll
    (fun u => checkAll
      (fun b => match b.minMeetingsPerYear with | none => true | some m => m.beq 2 || m.beq 4)
      u.governingBodies)
    (fun u => ∀ b ∈ u.governingBodies, ∀ m, b.minMeetingsPerYear = some m → m = 2 ∨ m = 4)
    (fun u hu =>
      forall_mem_of_checkAll
        (fun b => match b.minMeetingsPerYear with | none => true | some m => m.beq 2 || m.beq 4)
        (fun b => ∀ m, b.minMeetingsPerYear = some m → m = 2 ∨ m = 4)
        (fun b hb m hm => by
          dsimp only at hb
          rw [hm] at hb
          dsimp only at hb
          cases bool_or_elim hb with
          | inl h2 => exact Or.inl (Nat.eq_of_beq_eq_true h2)
          | inr h4 => exact Or.inr (Nat.eq_of_beq_eq_true h4))
        u.governingBodies hu)
    universitiesB rfl

/-- **Universal statutory notice-period rule:** every explicit statutory meeting notice period
in Part B is either **7 clear days** (COMSATS 2000 special Board meetings) or **8 days** (the
twin 1979 Ordinances NICVD & NIE). -/
theorem all_notice_days_seven_or_eight :
    ∀ u ∈ universitiesB, ∀ b ∈ u.governingBodies, ∀ d,
      b.noticeDays = some d → d = 7 ∨ d = 8 :=
  forall_mem_of_checkAll
    (fun u => checkAll
      (fun b => match b.noticeDays with | none => true | some d => d.beq 7 || d.beq 8)
      u.governingBodies)
    (fun u => ∀ b ∈ u.governingBodies, ∀ d, b.noticeDays = some d → d = 7 ∨ d = 8)
    (fun u hu =>
      forall_mem_of_checkAll
        (fun b => match b.noticeDays with | none => true | some d => d.beq 7 || d.beq 8)
        (fun b => ∀ d, b.noticeDays = some d → d = 7 ∨ d = 8)
        (fun b hb d hd => by
          dsimp only at hb
          rw [hd] at hb
          dsimp only at hb
          cases bool_or_elim hb with
          | inl h7 => exact Or.inl (Nat.eq_of_beq_eq_true h7)
          | inr h8 => exact Or.inr (Nat.eq_of_beq_eq_true h8))
        u.governingBodies hu)
    universitiesB rfl

/-- **Apex-exclusivity of statutory casting votes:** across ALL 20 charters and ALL 58 governing
bodies, **no** non-apex body (Syndicate, Executive Committee, Academic Council, Selection Board,
Finance & Planning Committee, BASR) ever carries a statutory casting vote — ONLY the apex body
(head of `governingBodies`, i.e., Senate or Board of Governors) ever has `hasCastingVote = true`. -/
theorem casting_vote_only_on_apex_body :
    ∀ u ∈ universitiesB, ∀ b ∈ u.governingBodies.tail, b.hasCastingVote = false :=
  forall_mem_of_checkAll
    (fun u => checkAll (fun b => !b.hasCastingVote) u.governingBodies.tail)
    (fun u => ∀ b ∈ u.governingBodies.tail, b.hasCastingVote = false)
    (fun u hu =>
      forall_mem_of_checkAll
        (fun b => !b.hasCastingVote)
        (fun b => b.hasCastingVote = false)
        (fun b hb => by
          dsimp only at hb
          cases hc : b.hasCastingVote with
          | false => exact hc
          | true => rw [hc] at hb; exact absurd hb (by decide +kernel))
        u.governingBodies.tail hu)
    universitiesB rfl

/-- **Exact registry classification census across the 20 charters:**
* `13` charters state a VC/chief-executive tenure in years (`1` at three, `6` at four, `6` at
  five) and `7` delegate/leave tenure discretionary. Of the `13`, `10` are fixed terms (`5`
  four-year, `5` five-year) and `3` are ceilings (`vcTermIsCeiling`: NIE 1979 `"not exceeding
  three years"`, NCA 1985 `"not exceeding four years"`, NDU 2011 `"five years or less"`).
* `2` charters cap VC renewals directly (`vcMaxTerms = some 2`, max service `8` years).
* `13` charters grant a statutory casting vote to the apex governing body.
* `3` charters prescribe an explicit meeting notice period in days.
* Apex quorum breakdown: `14` fractional (`9` two-thirds, `4` one-half, `1` one-third),
  `3` fixed-count (`4`, `5`, `6`), and `3` delegated. -/
theorem registry_census :
    (universitiesB.filter (fun u => u.vcTermYears.isSome)).length = 13 ∧
    (universitiesB.filter (fun u => u.vcTermYears.isNone)).length = 7 ∧
    (universitiesB.filter (fun u => u.vcTermYears == some 3)).length = 1 ∧
    (universitiesB.filter (fun u => u.vcTermYears == some 4)).length = 6 ∧
    (universitiesB.filter (fun u => u.vcTermYears == some 5)).length = 6 ∧
    (universitiesB.filter (fun u => u.vcTermIsCeiling)).length = 3 ∧
    (universitiesB.filter (fun u => u.vcTermYears.isSome && !u.vcTermIsCeiling)).length = 10 ∧
    (universitiesB.filter (fun u => (vcMaxServiceYears u).isSome)).length = 2 ∧
    (universitiesB.filter (fun u =>
      match apexBody u with | some b => b.hasCastingVote | none => false)).length = 13 ∧
    (universitiesB.filter (fun u =>
      match apexBody u with | some b => b.noticeDays.isSome | none => false)).length = 3 ∧
    (universitiesB.filter (fun u =>
      match apexBody u with
      | some b => match b.quorum with | .fraction _ _ _ => true | _ => false
      | none => false)).length = 14 ∧
    (universitiesB.filter (fun u =>
      match apexBody u with
      | some b => match b.quorum with | .fixedCount _ => true | _ => false
      | none => false)).length = 3 ∧
    (universitiesB.filter (fun u =>
      match apexBody u with
      | some b => match b.quorum with | .delegated => true | _ => false
      | none => false)).length = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Exactly three ceiling-type chief-executive tenures:** the charters whose tenure is stated
only as a maximum (`vcTermIsCeiling = true`) are precisely NCA 1985 s. 9(2) (`"not exceeding four
years"`), NDU 2011 s. 11(2) (`"five years or less"`), and NIE 1979 s. 6(4) (`"not exceeding three
years"`), in registry order. Every ceiling charter also states a tenure in years. -/
theorem vc_term_ceilings_exact :
    (universitiesB.filter (fun u => u.vcTermIsCeiling)).map (fun u => (u.shortName, u.vcTermYears)) =
      [("NCA (1985)", some 4), ("NDU (2011)", some 5), ("NIE (1979)", some 3)] := rfl

/-- **Every fractional quorum in Part B is a ceiling:** across all 20 charters and all 58
governing bodies, every `.fraction` quorum has `roundUp = true`. This holds both for the bodies
with an explicit `"a fraction being counted as one"` clause and for the three without one (Lok
Virsa 2002 Board and Executive Committee, s. 8(3); My University 2013 BASR, s. 23(7)(f)), since a
quorum of `num/den` of the members requires at least that fraction to be present. -/
theorem all_fraction_quorums_round_up :
    ∀ u ∈ universitiesB, ∀ b ∈ u.governingBodies, ∀ num den r,
      b.quorum = .fraction num den r → r = true :=
  forall_mem_of_checkAll
    (fun u => checkAll
      (fun b => match b.quorum with | .fraction _ _ r => r | _ => true)
      u.governingBodies)
    (fun u => ∀ b ∈ u.governingBodies, ∀ num den r, b.quorum = .fraction num den r → r = true)
    (fun u hu =>
      forall_mem_of_checkAll
        (fun b => match b.quorum with | .fraction _ _ r => r | _ => true)
        (fun b => ∀ num den r, b.quorum = .fraction num den r → r = true)
        (fun b hb num den r hq => by
          dsimp only at hb
          rw [hq] at hb
          exact hb)
        u.governingBodies hu)
    universitiesB rfl

/-! ## Part 5 — Comparative & Per-Charter Governance Theorems -/

/-- **HEC 3-tier blueprint isomorphism:** the 6 full 3-tier HEC-model charters (`fedUni2002`,
`dawood2010`, `hsa2018`, `iisat2022`, `kalamBibi2023`, `ndu2011`) share identical quorum,
meeting-frequency, member-term, and casting-vote rules across all three statutory tiers
(apex `2/3` rounded up, `2/yr`, casting vote; executive & academic `1/2` rounded up, `4/yr`,
no casting vote; all non-ex-officio terms `3` years), as do the first three tiers of
`kingHamad2025`. -/
theorem hec_three_tier_isomorphism :
    let sig (b : UniBodyGov) :=
      (b.quorum, b.minMeetingsPerYear, b.noticeDays, b.memberTermYears, b.hasCastingVote)
    let core := fedUni2002.governingBodies.map sig
    dawood2010.governingBodies.map sig = core ∧
    hsa2018.governingBodies.map sig = core ∧
    iisat2022.governingBodies.map sig = core ∧
    kalamBibi2023.governingBodies.map sig = core ∧
    ndu2011.governingBodies.map sig = core ∧
    (kingHamad2025.governingBodies.take 3).map sig = core :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Post-2021 chief-executive tenure shift (5 years → 4 years):**
All six pre-2022 HEC-derived charters in this batch prescribe a **5-year** chief-executive term,
whereas all five post-2021 charters (2022–2025) prescribe a **4-year** term. Five of the six
5-year terms are fixed; NDU 2011 s. 11(2) is a ceiling (`"five years or less"`,
`vcTermIsCeiling = true`). All five 4-year terms are fixed. -/
theorem vc_tenure_shift_five_to_four :
    fedUni2002.vcTermYears = some 5 ∧
    dawood2010.vcTermYears = some 5 ∧
    ndu2011.vcTermYears = some 5 ∧
    myUni2013.vcTermYears = some 5 ∧
    hsa2018.vcTermYears = some 5 ∧
    nca2021.vcTermYears = some 5 ∧
    iisat2022.vcTermYears = some 4 ∧
    kalamBibi2023.vcTermYears = some 4 ∧
    iuhset2024.vcTermYears = some 4 ∧
    nei2025.vcTermYears = some 4 ∧
    kingHamad2025.vcTermYears = some 4 ∧
    ndu2011.vcTermIsCeiling = true ∧
    fedUni2002.vcTermIsCeiling = false ∧
    dawood2010.vcTermIsCeiling = false ∧
    myUni2013.vcTermIsCeiling = false ∧
    hsa2018.vcTermIsCeiling = false ∧
    nca2021.vcTermIsCeiling = false ∧
    iisat2022.vcTermIsCeiling = false ∧
    kalamBibi2023.vcTermIsCeiling = false ∧
    iuhset2024.vcTermIsCeiling = false ∧
    nei2025.vcTermIsCeiling = false ∧
    kingHamad2025.vcTermIsCeiling = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Exact 8-year VC service caps:** `iuhset2024` (s. 14(1), (4)) and `kalamBibi2023` (s. 13(4))
are the only two charters in Part B with a finite `vcMaxServiceYears`, both yielding exactly
`8` years (`4 × 2`), while `fedUni2002`, `kingHamad2025`, `nei2025`, and `iisat2022` leave
renewals uncapped (`none`). -/
theorem vc_max_service_years_check :
    vcMaxServiceYears iuhset2024 = some 8 ∧
    vcMaxServiceYears kalamBibi2023 = some 8 ∧
    vcMaxServiceYears fedUni2002 = none ∧
    vcMaxServiceYears iisat2022 = none ∧
    vcMaxServiceYears nei2025 = none ∧
    vcMaxServiceYears kingHamad2025 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **HSA 2002 → 2018 statutory restructuring comparison:**
Replacing the repealed 2002 Ordinance with the 2018 Act converted the discretionary Executive
Director into a 5-year Vice-Chancellor, replaced a fixed 6-member Board quorum with a 2/3 Senate
quorum (raising required attendance on a 15-member body from 6 to 10), and replaced delegated
Executive/Academic procedures with statutory quarterly 1/2-quorum Syndicate and Academic Council
rules. -/
theorem hsa_restructuring_2002_to_2018 :
    hsa2002.vcOrRectorTitle = "Executive Director" ∧
    hsa2002.vcTermYears = none ∧
    hsa2018.vcOrRectorTitle = "Vice-Chancellor" ∧
    hsa2018.vcTermYears = some 5 ∧
    minQuorum (.fixedCount 6) 15 = some 6 ∧
    minQuorum (.fraction 2 3 true) 15 = some 10 ∧
    (6 < 10) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩

/-- **NCA 1985 → 2021 statutory reconstitution comparison:**
Replacing the repealed 1985 Ordinance with the 2021 Act upgraded the Principal (term `"not
exceeding four years"`, a ceiling) to a Vice-Chancellor with a fixed 5-year tenure, lengthened non-ex-officio member terms from 2 years to 3 years across all bodies,
retained the 1/2 Board of Governors quorum while adding a casting vote and semi-annual floor, and
*lowered* executive and academic body quorums from `1/2` to `1/3` (reducing required attendance on
a 12-member executive/academic body from 6 to 4). -/
theorem nca_reconstitution_1985_to_2021 :
    nca1985.vcOrRectorTitle = "Principal" ∧
    nca1985.vcTermYears = some 4 ∧
    nca2021.vcOrRectorTitle = "Vice-Chancellor" ∧
    nca2021.vcTermYears = some 5 ∧
    nca1985.vcTermIsCeiling = true ∧
    nca2021.vcTermIsCeiling = false ∧
    minQuorum (.fraction 1 2 true) 12 = some 6 ∧
    minQuorum (.fraction 1 3 true) 12 = some 4 ∧
    (4 < 6) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩

/-- **Twin 1979 Ordinances (`nicvd1979` & `nie1979`):**
Enacted 15 days apart in January 1979, both prescribe identical Governing Body schedules (`≥ 4`
meetings/year, `≥ 8` days' notice), while diverging on quorum (`delegated` vs fixed `5`) and
chief-executive tenure (`none` vs a ceiling of `"not exceeding three years"`, the shortest
statutory tenure in Part B; the Director-General's quorum presence requirement in s. 8(2) is
not encoded). -/
theorem ordinances_1979_parallel :
    (match apexBody nicvd1979 with
      | some b => b.minMeetingsPerYear = some 4 ∧ b.noticeDays = some 8 ∧ b.quorum = .delegated
      | none => False) ∧
    (match apexBody nie1979 with
      | some b => b.minMeetingsPerYear = some 4 ∧ b.noticeDays = some 8 ∧ b.quorum = .fixedCount 5
      | none => False) ∧
    nicvd1979.vcTermYears = none ∧
    nie1979.vcTermYears = some 3 ∧
    nie1979.vcTermIsCeiling = true :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- **Why fractional quorums without a rounding clause are ceilings (floor vs ceiling):**
Floor division undershoots the stated fraction: for a 10-member body, `⌊10/3⌋ = 3` but
`3 * 3 = 9 < 10`, so `3` members are strictly fewer than one-third; the ceiling `4` satisfies
`4 * 3 = 12 ≥ 10`. Likewise for one-half, `⌊3/2⌋ = 1` with `1 * 2 < 3` and `⌊9/2⌋ = 4` with
`4 * 2 < 9`, so `1` of `3` and `4` of `9` are strictly less than half. Lok Virsa 2002 s. 8(3)
(`"one-third of the total members"`) and My University 2013 s. 23(7)(f) (`"one half of total
number of members"`) omit `"a fraction being counted as one"`, but the plain `"at least num/den"`
reading gives the ceiling: a 10-member Lok Virsa Board needs `4` (NOT `3`), a 3-member Lok Virsa
Executive Committee (the s. 9 minimum) needs `2`, and a 9-member My University BASR needs `5`. -/
theorem rounding_proviso_concrete_difference :
    minQuorum (.fraction 1 3 false) 10 = some 3 ∧ 3 * 3 < 10 ∧
    minQuorum (.fraction 1 3 true) 10 = some 4 ∧ 10 ≤ 4 * 3 ∧
    minQuorum (.fraction 1 2 false) 3 = some 1 ∧ 1 * 2 < 3 ∧
    minQuorum (.fraction 1 2 false) 9 = some 4 ∧ 4 * 2 < 9 ∧
    (match apexBody lokVirsa2002 with
      | some b => b.quorum = .fraction 1 3 true ∧ minQuorum b.quorum 10 = some 4
      | none => False) ∧
    (match lokVirsa2002.governingBodies[1]? with
      | some b => b.quorum = .fraction 1 2 true ∧ minQuorum b.quorum 3 = some 2
      | none => False) ∧
    (match myUni2013.governingBodies[3]? with
      | some b => b.quorum = .fraction 1 2 true ∧ minQuorum b.quorum 9 = some 5
      | none => False) :=
  ⟨rfl, by decide +kernel, rfl, by decide +kernel, rfl, by decide +kernel, rfl, by decide +kernel,
   ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **Concrete representative quorum headcounts across Part B:**
* Maximum 21-member HEC Senate (`2/3` rounded up) requires `14` members (`16` members requires `11`).
* IISAT 2022 BoG at its 18-member s. 21(1) composition (`2/3` rounded up) requires `12`.
* NEI 2025 BoG: s. 18(1) lists 17 members plus an unspecified number of teachers, capped at 21 by
  s. 18(2); `1/2` rounded up requires `9` at 17 members and `11` at the 21-member cap.
* Illustrative 12-member benchmark (not a statutory size of either Board): `1/2` rounded up
  requires `6`, `2/3` rounded up requires `8`.
* 10-member FJA 1997 Board (`fixedCount 4`) requires `4` (40% of membership).
* 7-member Syndicate (`1/2` rounded up) requires `4` (identical to `.strictMajority` of 7).
* COMSATS 2000 Schedule Selection Board (`5`) strictly exceeds Finance & Planning Committee (`4`). -/
theorem concrete_quorum_headcounts :
    minQuorum (.fraction 2 3 true) 21 = some 14 ∧
    minQuorum (.fraction 2 3 true) 16 = some 11 ∧
    minQuorum (.fraction 2 3 true) 18 = some 12 ∧
    minQuorum (.fraction 1 2 true) 17 = some 9 ∧
    minQuorum (.fraction 1 2 true) 21 = some 11 ∧
    minQuorum (.fraction 1 2 true) 12 = some 6 ∧
    minQuorum (.fraction 2 3 true) 12 = some 8 ∧
    minQuorum (.fixedCount 4) 10 = some 4 ∧
    minQuorum (.fraction 1 2 true) 7 = minQuorum .strictMajority 7 ∧
    minQuorum (.fixedCount 5) 10 = some 5 ∧
    minQuorum (.fixedCount 4) 10 = some 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Compact and delegated charters (`mce1962`, `iqbal1962`, `fja1997`):**
Verifies exact chief-executive titles and delegated vs fixed-count governance structure across the
three non-university specialist/military/academy charters without fixed chief-executive tenures. -/
theorem specialist_academy_charters_check :
    mce1962.vcOrRectorTitle = "Commandant" ∧
    mce1962.vcTermYears = none ∧
    mce1962.governingBodies.length = 1 ∧
    (match apexBody mce1962 with | some b => b.quorum = .delegated | none => False) ∧
    iqbal1962.vcOrRectorTitle = "Director" ∧
    iqbal1962.vcTermYears = none ∧
    iqbal1962.governingBodies.length = 2 ∧
    fja1997.vcOrRectorTitle = "Director-General" ∧
    fja1997.vcTermYears = none ∧
    (match apexBody fja1997 with
      | some b => b.quorum = .fixedCount 4 ∧ b.minMeetingsPerYear = some 2
      | none => False) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩

end Statutes.FederalUniversitiesB
