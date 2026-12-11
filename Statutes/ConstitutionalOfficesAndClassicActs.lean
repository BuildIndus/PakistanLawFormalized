import Statutes.Source

/-! # Constitutional Offices, Classic Civil Associations, Personal Status, Welfare, Property & Essential Services Acts

Primary-source formalization of **14 federal and West Pakistan statutory PDFs** grouped into
12 statutory regimes covering constitutional-office salaries, allowances, privileges, and
pensions; NGO society registration and dissolution supermajorities; civil marriage ages and
notice clocks; naturalization residency and oath clocks; Official Trustees unclaimed-asset
transfers; animal-cruelty and cattle-trespass penalty ceilings; mineral labour-welfare excise
rates; urban immovable property tax assessments and clocks; soldiers' litigation protections;
and essential-services declaration ceilings and cognizance gates:

1. **President's Salary, Allowances and Privileges Act, 1975 (LVIII of 1975)** &
   **President's Pension Act, 1974 (IX of 1975)** — Rs. 846,550/month salary (Fourth Schedule,
   Act XXXVI of 2018) with symbolic Re. 1 guiding principle, Rs. 20,000 first-appointment
   equipment allowance, taking-up / laying-down travel (own and family travel by any mode;
   reimbursement limited to 3 servants and to 120 maunds of household effects not sent by
   aircraft; 6-month bar), Second Schedule (Rs. 6,550,000 across 6 sub-heads with
   discretionary/sumptuary reappropriation lock, the discretionary grant revolving under Note (i)
   and s. 9 officer payments standing outside the maxima) and Third Schedule (Rs. 2,050,000,
   noting the "column 5" drafting vestige), Rs. 1,000,000 air-accident death compensation,
   4-month leave ceiling & Rs. 57,000 leave allowance, Rs. 200,000 duty-free personal articles
   ceiling, and 85% tax-free life pension after not less than 2 years in office held after
   19 Dec 1971 (tested on calendar dates) plus former-President vs widow Schedule benefits (50%
   widow pension, Rs. 50,000 vs 25,000 rent, Rs. 20,000 vs 10,000 car allowance, Rs. 72,000 vs
   48,000 telephone ceiling, 2,000 kWh / 10 HM3 utilities, Rs. 100,000 non-double movement
   grant).
2. **Chairman and Speaker (Salaries, Allowances and Privileges) Act, 1975 (LXXXII of 1975)** &
   **Deputy Chairman and Deputy Speaker (Salaries, Allowances and Privileges) Act, 1975
   (LXXXIII of 1975)** — Rs. 40,000 vs Rs. 37,000 base statutory monthly salaries (subject to
   ss. 19A/19AA/19B revisions), retired civil-service pension abeyance, Rs. 5,000 equipment
   allowance with 10-year prior-office lookback bar, taking-up / laying-down travel
   (reimbursement limited to 2 servants and to 120 maunds not sent by aircraft; 6-month bar),
   Rs. 6,000 sumptuary allowance, 15-day post-tenure residence grace, Rs. 100,000 furnishing cap,
   Rs. 17,000 vs Rs. 15,500 hired-residence caps and Rs. 17,000 vs Rs. 7,000 own-house caps,
   Deputy's 50% utility excess contribution above Rs. 3,000/month, Rs. 400 (Rs. 25 saloon) daily
   allowance with the s. 10(2) fractions applied to both rates in exact paisas (same-day 0,
   arrival/departure 1/2, days 1–10 full, days 11–30 3/4, day 31+ 1/2), continuous-halt break
   (> 5 miles & ≥ 7 successive nights), road allowance proviso (s. 9(5)), Rs. 300,000
   air-accident death benefit, 3-month leave cap (Rs. 20,250 vs Rs. 18,000 leave salary), and
   Rs. 600,000 (default figure, subject to a Finance Committee decision) vs Rs. 400,000
   discretionary grant.
3. **Societies Registration Act, 1860 (XXI of 1860)** (as amended through Act XXXI of 2025) —
   ≥ 7 founders (s. 1), ≥ 3 governing-body certifiers (s. 2), ≤ Rs. 50 registration fee (s. 3),
   14-day annual managing-body list clock (s. 4), > 3 months arrear voting disqualification
   (s. 15), 3/5 supermajority across bye-laws (s. 9), two-meeting alteration/amalgamation with
   10-day prior report and an interval of one month (s. 12; literal reading, with the minimum
   reading given alongside), dissolution with provincial Government consent veto when any
   Government is interested (s. 13), non-profit surplus transfer with Joint-stock proviso
   (s. 14), pre-Act registration (s. 17), Re. 1 / 2 annas per 100 words inspection/copy fees
   (s. 19), and 6-month / 1-year Deeni Madaris registration clocks with multi-campus
   single-registration and DGRE recognition (s. 21).
4. **Special Marriage Act, 1872 (III of 1872)** — religion eligibility (s. 2), monogamy
   (s. 2(1)) with the ss. 15–16 consequences of marrying while married (deemed Penal Code offence,
   void marriage, Penal Code penalties for a later marriage), minimum ages 18 (man) and 14
   (woman) (s. 2(2)), father's or guardian's consent for every party below 21 (s. 2(3), which has
   no widow exception) kept separate from the declaration co-signature rule that alone excepts a
   widow (s. 11, Second Schedule), consanguinity common-ancestor proviso (s. 2 2nd Proviso), four
   14-day clocks (residence s. 4, notice wait s. 6, objection wait s. 7, suit-certificate lodging
   s. 9 with closed-court deferral), 3-month notice window (First Schedule), discretionary
   ≤ Rs. 1,000 unreasonable-objection fine (s. 10), and 3 witnesses (ss. 11–13).
5. **Naturalization Act, 1926 (VII of 1926)** (as amended by Act XVI of 2025) — 21-year age of
   majority overriding the Majority Act 1875 (s. 2(c)), exact residency rule (continuous 12
   months immediately preceding + ≥ 4 years in the preceding 7 years) with former-citizen woman
   proviso (s. 3(1)), 30-day oath of allegiance clock + sufficient-cause extension (s. 6),
   no-effect-before-oath gate & wife's 1-year declaration clock (extendable in special
   circumstances) with the alien wife's certificate of domicile and oath (s. 7(1)), mandatory
   revocation thresholds (sentence within 5 years of grant, tested on calendar dates, to ≥ 12
   months' imprisonment or ≥ Rs. 1,000 fine; ≥ 7 years foreign residence), mandatory inquiry
   notice partition (s. 8(4)), 1-month surrender / ≤ Rs. 1,000 fine absent proved reasonable
   cause (s. 8(6)), and 1-year child / 6-month wife declarations of alienage (s. 10(1)).
6. **Official Trustees Act, 1913 (II of 1913)** — High Court advocate / State-service
   qualification (s. 4(2)), sole-trustee exclusivity & prohibited insolvency/creditor/religious/
   business/deceased-estate trusts (s. 7(4)–(7)), written consent recital and execution gate
   (ss. 8–12), Government revenue liability exception (s. 15(1)), pre-1913 Act fee ceiling
   (s. 17(1) proviso), ≥ 1 annual audit floor (s. 19(1)), beneficiary inspection right (s. 22),
   12-year unclaimed accumulations transfer with pending-suit veto (s. 23), and post-transfer
   recovery by a claimant before the prescribed authority or, failing that, by petition to the
   High Court (s. 24).
7. **Prevention of Cruelty to Animals Act, 1890 (XI of 1890)** (as amended by Act XVI of 2018)
   — exact 2018 rupee floors & ceilings across cruelty (s. 3: Rs. 10k–100k or ≤ 1 mo first
   offence; Rs. 25k–200k or ≤ 3 mo or both if repeat within 3 years, tested on calendar dates),
   overloading (s. 3A: Rs. 10k–100k or ≤ 1 mo direct; Rs. 25k–200k fine-only owner/contractor),
   phooka/doom dev (s. 4: Rs. 50k–300k or ≤ 24 mo or both first; Rs. 50k–500k AND ≤ 24 mo
   repeat, mandatory forfeiture, ≤ 1/10 non-police/non-society informer reward, cognizable under
   s. 13), cruel killing (s. 5), goat skin (s. 5A), unfit labour (s. 6), animal fighting +
   no-injury exception (s. 6C), diseased animals owner vs in-charge (s. 7), rule breach
   (s. 15(3)), 2-month infirmary surplus claim (s. 6B(6)), religious-rites saving (s. 11), and
   3-month prosecution limitation (**s. 9**).
8. **Cattle-Trespass Act, 1871 (I of 1871)** — territorial scope (noting repeal in Punjab by
   Punjab Act XXXIV of 1975), 24-hour pound delivery (ss. 10–11), notified pound-fine scales
   (s. 12), owner's right to delivery on payment at any time before sale (s. 13), two-stage
   unclaimed-cattle notice & auction procedure in which each stage opens only after its seven
   days have run without a claim (auction no earlier than the 16th day after impounding, s. 14),
   3-month surplus deposit forfeiture (s. 17), 10-day illegal-seizure complaint clock (s. 20),
   ≤ Rs. 100 compensation ceiling + fines/expenses (s. 22), forcible rescue ≤ 6 mo / ≤ Rs. 500
   (s. 24), pig/notified-cattle trespass ≤ Rs. 10 / ≤ Rs. 50 (s. 26), pound-keeper default
   ≤ Rs. 50 (s. 27), and civil-suit compensation set-off (ss. 29–30).
9. **Excise Duty on Minerals (Labour Welfare) Act, 1967 (VIII of 1967)** — Rs. 1–5/ton excise
   duty band (s. 3(1), Ord. XXVIII of 1979) with Federal Govt exemption proviso and full
   61-entry Schedule (11 at Rs. 5/ton, 50 at Rs. 3/ton), dispensary grant-in-aid `min` cap with
   Rs. 80/month expenditure floor (s. 5(2)), ≥ 30-day housing eviction notice (s. 7(3)), 7-day
   rent-remission revocation (s. 7(4)), tripartite equal-representation Miners Welfare Board
   with ≥ 1 woman (s. 8(2)), and ≤ Rs. 200 statistical-rule penalty (s. 11(2)(xiii)).
10. **West Pakistan Urban Immovable Property Tax Act, 1958 (W.P. Act V of 1958)** — territorial
    extent to West Pakistan except Tribal Areas (s. 1(2)), 10% tax rate & 5% effective single
    owner-occupied rate (s. 3(2)), annual-value exemptions (≤ Rs. 216 general, ≤ Rs. 486
    first-class / ≤ Rs. 378 other single owner-occupied, both on the aggregate value under the
    clause (c) proviso; ≤ Rs. 1,000 widows & minor orphans, where aggregation is not expressed
    and is flagged as interpretive, s. 4), sequential annual-value deduction (≤ 20% furniture,
    then 10% of the *balance* for repairs, then land revenue, yielding 72% not 70% at max
    furniture allowance, s. 5), 5-year valuation list interval adjustable to [4, 8] years
    (s. 7(1)), 30-day draft objection extendable to a maximum of 60 days (s. 8(2)), ≥ 14-day
    amendment notice (s. 9), 30-day order appeal (s. 10(1)), 60-day list appeal (s. 10(1A)),
    1-year / suo motu revision (s. 10(2)), wilful-default penalty ≤ unpaid tax (s. 15), 30-day
    returns with the s. 19 discretionary extension (ss. 18–19), and discretionary ≤ Rs. 200
    rule-breach penalty (s. 23(3)).
11. **Soldiers (Litigation) Act, 1925 (IV of 1925)** — special/war/overseas service definitions
    (> 50 miles frontier distance from nearest railway, 6-month post-hostilities tail, POW
    deeming, s. 3), mandatory suspension/notice with pre-emption & formal-interest provisos
    (s. 6), mandatory postponement on a certificate of necessity (s. 7), continuation at once on
    a certificate that the soldier is not serving under special conditions or that postponement
    is not necessary, and otherwise after the 2-month (in-district) or 3-month (other) period
    for certifying has run out (s. 8), ≤ 2-month leave / ≤ 3-month sick-leave postponement
    (s. 9), 90-day set-aside application clock from decree or knowledge with Limitation Act s. 5
    overlay (s. 10(2)), and full exclusion of special-service and death-to-intimation periods
    from limitation with pre-emption proviso (s. 11).
12. **Pakistan Essential Services (Maintenance) Act, 1952 (LIII of 1952)** — Federal Govt &
    declared essential employments, 6-month declaration ceiling and ≤ 6-month extensions
    (s. 3(3)), physical-danger and contractual-notice non-excuse explanations (s. 5(1)),
    non-retroactivity floor for wage/service rules (s. 6(1A)), ≤ 1-year mandatory imprisonment
    + liable to fine (PPC s. 63 non-excessiveness, s. 7(1)), corporate-officer defences
    (s. 7(2)), written-complaint cognizance gate by Federally authorised Government servant
    (s. 7(3)), cognizability (s. 7(4)), and First-Class Magistrate exclusivity (s. 7(5)).

### Modelling notes
- **Zero-axiom kernel discipline:** Every hand-written public `theorem` is proved without
  `sorry`, `admit`, `axiom`, `native_decide`, `Classical.*`, `simp`, or `omega`.
- **Money:** rupee and paisa amounts (`1 Rs = 100 paisas`) are exact integers with no rounding.
- **Time granularity:** each rule is modelled at the granularity stated in its definition.
  - *Calendar dates* (`Date`, validated, compared by anniversary) are used for the three
    boundary-sensitive year tests: President's Pension Act s. 2 (two years held after
    19 December 1971), Naturalization Act s. 8(2)(b) (`"within five years of the date of the
    grant"`), and Prevention of Cruelty to Animals Act s. 3 (`"within three years of the previous
    offence"`).
  - *Day and hour counters* are used for clocks stated in days or hours.
  - *Whole-month and whole-year counters* (arguments named `...Month(s)` / `...Year(s)`) are used
    elsewhere. They are not calendar dates. A `"within N months"` window over such counters is
    exact only when elapsed time is counted in whole units with any part of a unit counting as a
    further unit (six months and a day is seven months); read as calendar-month ordinals it is
    an approximation that can be wrong by up to one unit at the boundary. `"Not less than N"`
    thresholds (for example twelve years under Official Trustees Act s. 23, seven years under
    Naturalization Act s. 8(2)(d)) take *completed* units and are exact; `"not exceeding N"`
    ceilings on a duration (for example leave of four or three months) are exact when the
    duration is rounded up to whole units.
  - *Prison terms* are recorded as whole months plus further days and compared with the
    statutory ceiling in months, so terms of days are representable.
- **Interpretive flags:** where the text admits more than one reading, the docstring of the
  definition says which reading is formalized and names the alternative (Societies Registration
  Act s. 12 interval; Special Marriage Act s. 2(3) and a widow under 21; Naturalization Act
  s. 7(1) oath of the wife; Urban Immovable Property Tax Act s. 4(g) aggregation and an
  over-long s. 8(2) extension; road allowance proviso to s. 9(5) of Acts LXXXII and LXXXIII).
- **Penal bands and discretionary powers:** `SentenceBand` / `lawfulSentence` describe the
  punishment a penal provision prescribes for an offence. Discretionary powers worded `"may"`
  (Special Marriage Act s. 10; Urban Immovable Property Tax Act ss. 15 and 23(3)) are separate
  predicates under which imposing nothing is lawful.
- **Unexpressed fine ceilings & Limitation overlays:** Where a statute prescribes liability to
  fine with no express rupee ceiling (e.g., Act LIII of 1952 s. 7(1)), `maxFineRs := none`
  records the statutory absence of an express cap while PPC s. 63 non-excessiveness applies via
  General Clauses Act s. 25. Court appeal/application clocks model the base statutory period;
  Limitation Act, 1908 overlays (such as s. 5 expressly applied by Act IV of 1925 s. 10(2)) are
  documented alongside each rule. -/

namespace Statutes.ConstitutionalOfficesAndClassicActs

private def presSalPdf : String :=
  "pdfs/administratore7155559002a87ff8a13fd82aceedf05-15d35188844e.pdf"

private def presPenPdf : String :=
  "pdfs/administrator27e8ffee09259f1aeb1927fcc66b301c-0e4343d5a57c.pdf"

private def csPdf : String :=
  "pdfs/administrator2791620454ad7883fe420386c1d9c7b0-6ffbabf51847.pdf"

private def dcsPdf : String :=
  "pdfs/administrator735683b116d6b9e10f00e34087a26e5b-ef7030aa202b.pdf"

private def socPdf : String :=
  "pdfs/administrator0dc721bb2bef23db45633e35e344ae27-29c44f2d6e12.pdf"

private def smPdf : String :=
  "pdfs/administratora0bf0b1883050a237d47158b9a5791a2-d7267a305b1d.pdf"

private def natPdf : String :=
  "pdfs/administrator82667a82a20c35d5ee1e97ad66e230f4-fe5f00397028.pdf"

private def otPdf : String :=
  "pdfs/administrator2572c4ac0ac32549a5562652ef9cf8a9-c7820b6f0439.pdf"

private def pcaPdf : String :=
  "pdfs/administrator91b2616719bcdac54c16264b44842a65-43567b04567b.pdf"

private def ctPdf : String :=
  "pdfs/administrator706a98a1deaabddd2a52d385536d0abd-dfcb56103a36.pdf"

private def minPdf : String :=
  "pdfs/administrator4a4771b4b9e362dc9dbe2f1e7c16554f-2e88ce1951c3.pdf"

private def uipPdf : String :=
  "pdfs/administrator8ac9b15fd6b16b1bf2c846e09109d325-69b73a6d125c.pdf"

private def slPdf : String :=
  "pdfs/administratorafb9b89337efce3e80e62931379c9939-84098b06ccd8.pdf"

private def pesPdf : String :=
  "pdfs/administrator747963b10be2426fcdfb6f7108d89bec-06e9a5240517.pdf"

/-! ## 0. Shared zero-axiom Boolean, arithmetic, clock, fraction, and sentence-band primitives

Modelling infrastructure only; every statutory rule below sits directly under its own verbatim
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

private theorem z_le_add_left (a b : Nat) : b ≤ a + b := by
  rw [Nat.add_comm]
  exact z_le_add_right b a

private theorem z_mul_le_mul_left (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact Nat.add_le_add ih h

private theorem z_mul_le_mul_right {a b : Nat} (h : a ≤ b) (k : Nat) : a * k ≤ b * k := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact z_mul_le_mul_left k h

private theorem z_add_sub_cancel (a b : Nat) : a + b - b = a := by
  induction b with
  | zero => rw [Nat.add_zero, Nat.sub_zero]
  | succ b ih =>
    rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub]
    exact ih

private theorem z_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a ih =>
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero a)
    | succ b =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem z_sub_le (a b : Nat) : a - b ≤ a := by
  induction b with
  | zero => rw [Nat.sub_zero]; exact Nat.le_refl a
  | succ b ih =>
    rw [Nat.sub_succ]
    exact Nat.le_trans (Nat.pred_le (a - b)) ih

/-- An action at `action` following a trigger at `trigger` is timely under an inclusive statutory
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

/-- **Outer bound:** a timely action never falls after `trigger + limit`. -/
theorem withinWindow_le {t a limit : Nat} (h : withinWindow t a limit = true) :
    a ≤ t + limit :=
  of_decide_eq_true (z_and_right h)

/-- **Longer clock dominates shorter clock.** -/
theorem withinWindow_longer {t a l₁ l₂ : Nat} (hl : l₁ ≤ l₂)
    (h : withinWindow t a l₁ = true) : withinWindow t a l₂ = true :=
  z_and_intro (z_and_left h)
    (decide_eq_true (Nat.le_trans (withinWindow_le h) (Nat.add_le_add_left hl t)))

/-- An action at `action` satisfies a minimum waiting/notice interval of `wait` units after
`trigger` iff `trigger + wait ≤ action`. -/
def afterElapsed (trigger action wait : Nat) : Bool :=
  decide (trigger + wait ≤ action)

/-- **Minimum wait boundary:** `trigger + wait` satisfies the wait; `trigger + wait - 1`
(when `wait > 0`) does not. -/
theorem afterElapsed_boundary (t wait : Nat) :
    afterElapsed t (t + wait) wait = true ∧
    (0 < wait → afterElapsed t (t + wait - 1) wait = false) := by
  refine ⟨decide_eq_true (Nat.le_refl (t + wait)), ?_⟩
  intro hw
  cases wait with
  | zero => exact absurd hw (Nat.lt_irrefl 0)
  | succ w =>
    show decide (t + (w + 1) ≤ t + (w + 1) - 1) = false
    rw [Nat.add_succ, Nat.succ_sub_one]
    exact decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (t + w)))

/-- **Three-fifths supermajority predicate with positive-denominator guard:**
`votes / total ≥ 3 / 5` (equivalently `total > 0 ∧ 5 * votes ≥ 3 * total`). -/
def meetsThreeFifths (votes total : Nat) : Bool :=
  decide (0 < total) && decide (3 * total ≤ 5 * votes)

/-- **Zero-denominator guard:** an empty electorate never satisfies a three-fifths vote. -/
theorem meetsThreeFifths_zero_total (votes : Nat) :
    meetsThreeFifths votes 0 = false := by
  show (decide (0 < 0) && decide (3 * 0 ≤ 5 * votes)) = false
  rfl

/-- **Three-fifths monotonicity in affirmative votes.** -/
theorem meetsThreeFifths_mono {v₁ v₂ total : Nat} (hle : v₁ ≤ v₂)
    (h : meetsThreeFifths v₁ total = true) : meetsThreeFifths v₂ total = true :=
  z_and_intro (z_and_left h)
    (decide_eq_true (Nat.le_trans (of_decide_eq_true (z_and_right h))
      (z_mul_le_mul_left 5 hle)))

/-- **Every unanimous non-empty vote satisfies three-fifths.** -/
theorem meetsThreeFifths_unanimous {total : Nat} (ht : 0 < total) :
    meetsThreeFifths total total = true :=
  z_and_intro (decide_eq_true ht)
    (decide_eq_true (z_mul_le_mul_right (by decide : 3 ≤ 5) total))

/-- A calendar date compared lexicographically (`year`, `month`, `day`). -/
structure Date where
  year  : Nat
  month : Nat
  day   : Nat
  deriving DecidableEq, Repr

/-- `a` falls strictly after `b` (`b < a`). -/
def Date.strictlyAfter (a b : Date) : Bool :=
  decide (b.year < a.year) ||
    (decide (b.year = a.year) &&
      (decide (b.month < a.month) || (decide (b.month = a.month) && decide (b.day < a.day))))

/-- `a` falls on or before `b` (`a ≤ b`). -/
def Date.onOrBefore (a b : Date) : Bool :=
  !Date.strictlyAfter a b

/-- Gregorian leap-year test. -/
def Date.isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && !(y % 100 == 0)) || y % 400 == 0

/-- Number of days in month `m` of Gregorian year `y`. -/
def Date.daysInMonth (y m : Nat) : Nat :=
  if m = 2 then (if Date.isLeapYear y then 29 else 28)
  else if m = 4 || m = 6 || m = 9 || m = 11 then 30
  else 31

/-- Whether `d` is a real Gregorian calendar date. -/
def Date.valid (d : Date) : Bool :=
  decide (1 ≤ d.month) && decide (d.month ≤ 12) && decide (1 ≤ d.day) &&
    decide (d.day ≤ Date.daysInMonth d.year d.month)

/-- The anniversary of `d` falling `n` years later (same month and day). The anniversary of
29 February in a non-leap year is kept as the non-calendar marker `⟨y, 2, 29⟩`; it is used only
as an upper bound in lexicographic comparisons, where it sits after 28 February and before
1 March. -/
def Date.addYears (d : Date) (n : Nat) : Date :=
  ⟨d.year + n, d.month, d.day⟩

/-- `d` falls within `n` years of `start`: both are real calendar dates and
`start ≤ d ≤ (n-th anniversary of start)`. The anniversary day itself is counted as within the
period (the day of the starting event being excluded in reckoning the period). -/
def Date.withinYearsOf (start d : Date) (n : Nat) : Bool :=
  start.valid && d.valid && Date.onOrBefore start d && Date.onOrBefore d (start.addYears n)

/-- **A non-calendar date never falls within an anniversary window.** -/
theorem date_withinYearsOf_requires_valid_date {start d : Date} (n : Nat)
    (h : d.valid = false) : Date.withinYearsOf start d n = false := by
  unfold Date.withinYearsOf
  rw [h, z_and_false_right]
  rfl

/-- **Anniversary-window boundaries on real calendar dates:** the anniversary day is the last
day within the period, the next day is outside it, a date before the starting date is outside
it, and a period starting on 29 February ends on 28 February of a non-leap anniversary year. -/
theorem date_withinYearsOf_boundaries :
    Date.withinYearsOf ⟨2020, 1, 15⟩ ⟨2025, 1, 15⟩ 5 = true ∧
    Date.withinYearsOf ⟨2020, 1, 15⟩ ⟨2025, 1, 16⟩ 5 = false ∧
    Date.withinYearsOf ⟨2020, 1, 15⟩ ⟨2020, 1, 14⟩ 5 = false ∧
    Date.withinYearsOf ⟨2020, 2, 29⟩ ⟨2023, 2, 28⟩ 3 = true ∧
    Date.withinYearsOf ⟨2020, 2, 29⟩ ⟨2023, 3, 1⟩ 3 = false ∧
    Date.valid ⟨2023, 2, 29⟩ = false ∧
    Date.valid ⟨2024, 2, 29⟩ = true ∧
    Date.valid ⟨1900, 2, 29⟩ = false ∧
    Date.valid ⟨2000, 2, 29⟩ = true ∧
    Date.valid ⟨2021, 4, 31⟩ = false ∧
    Date.valid ⟨2021, 13, 1⟩ = false ∧
    Date.valid ⟨2021, 6, 0⟩ = false := by
  decide +kernel

/-- Whether a statutory sentence band requires both imprisonment and fine, either or both,
either but NOT both (exclusive statutory wording without "or with both"), mandatory
imprisonment with optional fine ("and shall also be liable to a fine"), imprisonment only,
or fine only. -/
inductive SentenceMode where
  | both
  | eitherOrBoth
  | eitherNotBoth
  | imprisonmentMandatoryFineLiable
  | imprisonmentOnly
  | fineOnly
  deriving DecidableEq, Repr

/-- A statutory imprisonment/fine band for an offence (`"shall be punished with"` /
`"shall be punishable with"`). The term ceiling is in the statute's own unit of whole months
(`maxTermMonths = 0` where the statute provides no imprisonment); fines are in rupees. None of
the statutes formalized here prescribes a minimum term, so every positive term up to the
ceiling is within the band. `maxFineRs = none` records that the statute fixes no express rupee
ceiling (PPC s. 63 non-excessiveness still governs via General Clauses Act s. 25). -/
structure SentenceBand where
  maxTermMonths : Nat
  minFineRs     : Nat
  maxFineRs     : Option Nat
  mode          : SentenceMode
  deriving DecidableEq, Repr

/-- Whether any imprisonment is imposed. A term is recorded as `termMonths` whole months plus
`termDays` further days short of another month, so that sub-month terms such as 15 days
(`termMonths = 0`, `termDays = 15`) are representable. -/
def termImposed (termMonths termDays : Nat) : Bool :=
  decide (0 < termMonths) || decide (0 < termDays)

/-- A positive term of `termMonths` months and `termDays` days lies within the band iff it does
not exceed `maxTermMonths` months: either fewer whole months than the ceiling, or exactly the
ceiling with no further days. `termDays ≤ 30` is the normal-form guard for "days short of
another month". (Whether a term of 29 or 30 days exceeds one particular calendar month is not
adjudicated: the term is taken as recorded in the sentence.) -/
def termWithinBand (b : SentenceBand) (termMonths termDays : Nat) : Bool :=
  termImposed termMonths termDays && decide (termDays ≤ 30) &&
    (decide (termMonths < b.maxTermMonths) ||
      (decide (termMonths = b.maxTermMonths) && decide (termDays = 0)))

def fineWithinBand (b : SentenceBand) (fineRs : Nat) : Bool :=
  decide (0 < fineRs) && decide (b.minFineRs ≤ fineRs) &&
    (match b.maxFineRs with
     | some cap => decide (fineRs ≤ cap)
     | none     => true)

/-- Whether a punishment of `termMonths` months and `termDays` days' imprisonment together with
a fine of `fineRs` rupees (`0` meaning not imposed) is one that the penal band `b` authorises.

This models only the punishment a penal provision prescribes for an offence. It is not used for
discretionary non-penal powers worded `"may ... inflict"` / `"may impose"` (Special Marriage Act
s. 10; Urban Immovable Property Tax Act s. 23(3)), where imposing nothing is lawful, and it does
not model sentencing powers conferred by other laws. -/
def lawfulSentence (b : SentenceBand) (termMonths termDays fineRs : Nat) : Bool :=
  match b.mode with
  | .both =>
      termWithinBand b termMonths termDays && fineWithinBand b fineRs
  | .eitherOrBoth =>
      (termWithinBand b termMonths termDays || !termImposed termMonths termDays) &&
      (fineWithinBand b fineRs || fineRs == 0) &&
      (termImposed termMonths termDays || !(fineRs == 0))
  | .eitherNotBoth =>
      (termWithinBand b termMonths termDays && fineRs == 0) ||
      (!termImposed termMonths termDays && fineWithinBand b fineRs)
  | .imprisonmentMandatoryFineLiable =>
      termWithinBand b termMonths termDays && (fineRs == 0 || fineWithinBand b fineRs)
  | .imprisonmentOnly =>
      termWithinBand b termMonths termDays && fineRs == 0
  | .fineOnly =>
      !termImposed termMonths termDays && fineWithinBand b fineRs

/-- Imposing neither imprisonment nor fine is not a punishment within any penal band. (This is
a statement about the band's own alternatives only; it says nothing about discretionary
`"may ... inflict"` powers, which are modelled separately and permit a nil order.) -/
theorem lawfulSentence_zero_zero (b : SentenceBand) :
    lawfulSentence b 0 0 0 = false := by
  unfold lawfulSentence termWithinBand fineWithinBand termImposed
  cases b.mode <;> rfl

/-- Under a conjunctive (`both`) band, zero imprisonment or zero fine is always unlawful. -/
theorem lawfulSentence_both_requires_both (b : SentenceBand) (h : b.mode = .both)
    (termMonths termDays fineRs : Nat) :
    lawfulSentence b 0 0 fineRs = false ∧ lawfulSentence b termMonths termDays 0 = false := by
  refine ⟨?_, ?_⟩
  · unfold lawfulSentence; rw [h]; rfl
  · unfold lawfulSentence; rw [h]; unfold fineWithinBand; exact z_and_false_right _

/-- Under a `fineOnly` band, any imprisonment at all (even a term of days) is unlawful. -/
theorem lawfulSentence_fineOnly_forbids_term (b : SentenceBand) (h : b.mode = .fineOnly)
    {termMonths termDays : Nat} (ht : termImposed termMonths termDays = true) (fineRs : Nat) :
    lawfulSentence b termMonths termDays fineRs = false := by
  unfold lawfulSentence; rw [h]
  show (!termImposed termMonths termDays && fineWithinBand b fineRs) = false
  rw [ht]
  rfl

/-- Under an `eitherNotBoth` band, imposing both imprisonment (of any length) and a positive
fine is unlawful. -/
theorem lawfulSentence_eitherNotBoth_forbids_both (b : SentenceBand)
    (h : b.mode = .eitherNotBoth) {termMonths termDays fineRs : Nat}
    (ht : termImposed termMonths termDays = true) (hf : 0 < fineRs) :
    lawfulSentence b termMonths termDays fineRs = false := by
  unfold lawfulSentence; rw [h]
  cases fineRs with
  | zero => exact absurd hf (Nat.lt_irrefl 0)
  | succ _ =>
    show ((termWithinBand b termMonths termDays && false) ||
            (!termImposed termMonths termDays && fineWithinBand b _)) = false
    rw [z_and_false_right, ht]
    rfl

/-- **A term exceeding the band's month ceiling is never within the band,** whether the excess
is whole months or only days beyond the ceiling. -/
theorem termWithinBand_ceiling (b : SentenceBand) (termMonths termDays : Nat) :
    (b.maxTermMonths < termMonths → termWithinBand b termMonths termDays = false) ∧
    (0 < termDays → termWithinBand b b.maxTermMonths termDays = false) := by
  refine ⟨?_, ?_⟩
  · intro hgt
    unfold termWithinBand
    rw [decide_eq_false (Nat.lt_asymm hgt), decide_eq_false (Nat.ne_of_gt hgt)]
    exact z_and_false_right _
  · intro hd
    unfold termWithinBand
    rw [decide_eq_false (Nat.lt_irrefl b.maxTermMonths),
        decide_eq_false (Nat.ne_of_gt hd), z_and_false_right]
    exact z_and_false_right _

/-! ## 1. President's Salary, Allowances and Privileges Act, 1975 (LVIII of 1975) &
    President's Pension Act, 1974 (IX of 1975) -/

def presSalaryText : StatutoryText :=
  { act := "President's Salary, Allowances and Privileges Act, 1975 (LVIII of 1975)"
    citation := "s. 3(1)-(2) (as substituted by Act XXXVI of 2018)"
    pdfFile := presSalPdf
    pdfPage := 4
    verbatim := "The Government shall pay per month salary to the President as specified in the Fourth Schedule. | (2) The Government may, by notification in the official Gazette, amend the Fourth Schedule to increase the salary of the President keeping in view the guiding principle that the remuneration of the President shall be a symbolic one rupee higher than the salary of any holder of public office in relation to affairs of the Federation." }

def presFourthScheduleText : StatutoryText :=
  { act := "President's Salary, Allowances and Privileges Act, 1975 (LVIII of 1975)"
    citation := "Fourth Schedule (inserted by Act XXXVI of 2018, s. 3)"
    pdfFile := presSalPdf
    pdfPage := 9
    verbatim := "FOURTH SCHEDULE | See section 3 | Salary | Rs. 846,550/- (Rupees eight hundred forty six thousand five hundred and fifty only)'" }

/-- President's monthly salary under s. 3(1) read with the Fourth Schedule: Rs. 846,550. -/
def presMonthlySalaryRs : Nat := 846550

/-- Guiding minimum monthly salary under s. 3(2): one symbolic rupee above the highest
remuneration of any holder of public office in relation to affairs of the Federation. -/
def presSymbolicMinSalaryRs (maxOtherFederalOfficeSalaryRs : Nat) : Nat :=
  maxOtherFederalOfficeSalaryRs + 1

/-- **President's monthly salary & symbolic Re. 1 dominance:** the Fourth Schedule fixes
Rs. 846,550/month, and under s. 3(2) the guiding floor strictly exceeds every other federal
public-office salary by exactly one rupee. -/
theorem pres_salary_and_symbolic_rule (otherSalaryRs : Nat) :
    presMonthlySalaryRs = 846550 ∧
    otherSalaryRs < presSymbolicMinSalaryRs otherSalaryRs ∧
    presSymbolicMinSalaryRs otherSalaryRs - otherSalaryRs = 1 := by
  refine ⟨rfl, Nat.lt_succ_self otherSalaryRs, ?_⟩
  show otherSalaryRs + 1 - otherSalaryRs = 1
  rw [Nat.add_comm]
  exact z_add_sub_cancel 1 otherSalaryRs

def presEquipmentAndTravelText : StatutoryText :=
  { act := "President's Salary, Allowances and Privileges Act, 1975 (LVIII of 1975)"
    citation := "ss. 4 and 5(1)-(2)"
    pdfFile := presSalPdf
    pdfPage := 4
    verbatim := "4. Equipment allowance.- The President may, on his assumption of office as such, draw twenty thousand rupees as an allowance for equipping himself, once on first appointment only. | (a) the actual travelling expenses for himself and his family; | (b) the cost of transporting personal servants, not exceeding three, by the lowest class of accommodation; and | (c) the cost of transporting household effects, not exceeding one hundred and twenty maunds, by goods train, steamer or other craft, excluding aircraft, and his personal car, if any. | (2) No claim shall lie for any travel or transportation not performed within six months of the date of taking up or laying down office, as the case may be." }

/-- Equipment allowance under s. 4: Rs. 20,000, admissible once on first appointment only. -/
def presEquipmentAllowanceRs (firstAppointment : Bool) : Nat :=
  if firstAppointment then 20000 else 0

/-- A taking-up / laying-down claim under s. 5 of Act LVIII of 1975 (President) and of Acts
LXXXII and LXXXIII of 1975 (presiding officers), whose clauses (a)-(c) and sub-section (2) are in
the same terms apart from the servant ceiling. One record covers legs performed in the same
month; legs performed at different times are separate records. `eventMonth` and `performMonth`
are whole-month counters (see the granularity note in the module header), not calendar dates. -/
structure OfficeTravelClaim where
  ownTravelByAircraft    : Bool
  servantsTransported    : Nat
  householdEffectsMaunds : Nat
  effectsByAircraft      : Bool
  eventMonth             : Nat
  performMonth           : Nat
  deriving DecidableEq, Repr

/-- Sub-section (2): no claim lies for travel or transportation not performed within six months
of taking up or laying down office. -/
def OfficeTravelClaim.withinSixMonths (c : OfficeTravelClaim) : Bool :=
  withinWindow c.eventMonth c.performMonth 6

/-- Clause (a): `"the actual travelling expenses for himself and his family"`. The clause carries
no ceiling and no restriction on the mode of travel, so the office-holder's own and his family's
journey is claimable whether or not it is made by air; only the six-month bar applies. -/
def OfficeTravelClaim.ownTravelClaimable (c : OfficeTravelClaim) : Bool :=
  c.withinSixMonths

/-- Clause (b): number of personal servants whose transport (lowest class of accommodation) is
reimbursable. `"not exceeding three"` / `"not exceeding two"` limits the reimbursement: taking
more servants than `servantCap` leaves the claim good for `servantCap` of them. -/
def OfficeTravelClaim.servantsReimbursed (c : OfficeTravelClaim) (servantCap : Nat) : Nat :=
  if c.withinSixMonths then min c.servantsTransported servantCap else 0

/-- Clause (c): maunds of household effects whose transport is reimbursable. The cost covered is
carriage `"by goods train, steamer or other craft, excluding aircraft"` of effects `"not exceeding
one hundred and twenty maunds"`: effects sent by air are outside the clause, and effects beyond
120 maunds are simply not reimbursed. The aircraft exclusion sits in clause (c) alone and does
not touch the journeys covered by clauses (a) and (b). -/
def OfficeTravelClaim.effectsMaundsReimbursed (c : OfficeTravelClaim) : Nat :=
  if c.withinSixMonths && !c.effectsByAircraft then min c.householdEffectsMaunds 120 else 0

/-- Servant ceiling under s. 5(1)(b) of Act LVIII of 1975: three. -/
def presTravelServantCap : Nat := 3

/-- **Section 5 ceilings limit the reimbursement and never void the claim (all three Acts):**
whatever is transported, the reimbursable quantities never exceed the servant ceiling or 120
maunds. -/
theorem office_travel_reimbursement_caps (c : OfficeTravelClaim) (servantCap : Nat) :
    c.servantsReimbursed servantCap ≤ servantCap ∧ c.effectsMaundsReimbursed ≤ 120 := by
  refine ⟨?_, ?_⟩
  · unfold OfficeTravelClaim.servantsReimbursed
    by_cases h : c.withinSixMonths = true
    · rw [if_pos h]; exact z_min_le_right _ _
    · rw [if_neg h]; exact Nat.zero_le _
  · unfold OfficeTravelClaim.effectsMaundsReimbursed
    by_cases h : (c.withinSixMonths && !c.effectsByAircraft) = true
    · rw [if_pos h]; exact z_min_le_right _ _
    · rw [if_neg h]; exact Nat.zero_le _

/-- **Clause (a) is indifferent to whether the office-holder's own journey is by air.** -/
theorem office_own_travel_mode_irrelevant (c : OfficeTravelClaim) :
    ({ c with ownTravelByAircraft := true }).ownTravelClaimable =
      ({ c with ownTravelByAircraft := false }).ownTravelClaimable :=
  rfl

/-- **President's equipment allowance and taking-up / laying-down travel (ss. 4, 5):**
Rs. 20,000 is payable only on first appointment. Within six months, the President's own journey
is claimable even by air; four servants and 150 maunds are reimbursed as three servants and 120
maunds (the excess is unpaid, the claim is not lost); sending the household effects by air
forfeits the effects head only; and nothing is claimable for a leg performed in the seventh
month. -/
theorem pres_equipment_and_travel_bounds (t : Nat) :
    presEquipmentAllowanceRs true = 20000 ∧
    presEquipmentAllowanceRs false = 0 ∧
    (OfficeTravelClaim.mk true 4 150 false t (t + 6)).ownTravelClaimable = true ∧
    (OfficeTravelClaim.mk true 4 150 false t (t + 6)).servantsReimbursed presTravelServantCap = 3 ∧
    (OfficeTravelClaim.mk true 4 150 false t (t + 6)).effectsMaundsReimbursed = 120 ∧
    (OfficeTravelClaim.mk false 2 100 false t (t + 6)).servantsReimbursed presTravelServantCap = 2 ∧
    (OfficeTravelClaim.mk false 2 100 false t (t + 6)).effectsMaundsReimbursed = 100 ∧
    (OfficeTravelClaim.mk true 3 120 true t (t + 6)).ownTravelClaimable = true ∧
    (OfficeTravelClaim.mk true 3 120 true t (t + 6)).servantsReimbursed presTravelServantCap = 3 ∧
    (OfficeTravelClaim.mk true 3 120 true t (t + 6)).effectsMaundsReimbursed = 0 ∧
    (OfficeTravelClaim.mk false 3 120 false t (t + 7)).ownTravelClaimable = false ∧
    (OfficeTravelClaim.mk false 3 120 false t (t + 7)).servantsReimbursed presTravelServantCap = 0 ∧
    (OfficeTravelClaim.mk false 3 120 false t (t + 7)).effectsMaundsReimbursed = 0 := by
  have h6 : withinWindow t (t + 6) 6 = true := (withinWindow_boundary t 6).1
  have h7 : withinWindow t (t + 7) 6 = false := (withinWindow_boundary t 6).2
  refine ⟨rfl, rfl, h6, ?_, ?_, ?_, ?_, h6, ?_, ?_, h7, ?_, ?_⟩
  · show (if withinWindow t (t + 6) 6 = true then min 4 3 else 0) = 3
    rw [h6]; rfl
  · show (if (withinWindow t (t + 6) 6 && !false) = true then min 150 120 else 0) = 120
    rw [h6]; rfl
  · show (if withinWindow t (t + 6) 6 = true then min 2 3 else 0) = 2
    rw [h6]; rfl
  · show (if (withinWindow t (t + 6) 6 && !false) = true then min 100 120 else 0) = 100
    rw [h6]; rfl
  · show (if withinWindow t (t + 6) 6 = true then min 3 3 else 0) = 3
    rw [h6]; rfl
  · show (if (withinWindow t (t + 6) 6 && !true) = true then min 120 120 else 0) = 0
    rw [h6]; rfl
  · show (if withinWindow t (t + 7) 6 = true then min 3 3 else 0) = 0
    rw [h7]; rfl
  · show (if (withinWindow t (t + 7) 6 && !false) = true then min 120 120 else 0) = 0
    rw [h7]; rfl

def presSchedulesProvisoText : StatutoryText :=
  { act := "President's Salary, Allowances and Privileges Act, 1975 (LVIII of 1975)"
    citation := "s. 7(a)-(c)"
    pdfFile := presSalPdf
    pdfPage := 5
    verbatim := "Provided that the President may, without exceeding the maximum specified in column 7 of the aforesaid Schedule, reappropriate, whenever necessary, from any sub-head in that Schedule to any other sub-head therein, except to or from the sub-heads relating to discretionary grant and sumptuary allowance; | Provided that the President may, without exceeding the maximum specified in column 5 of the aforesaid Schedule, reappropriate, whenever necessary, from one sub-head in that Schedule to another sub-head therein; | (c) the actual charges for electricity and gas consumption." }

def presSecondThirdScheduleText : StatutoryText :=
  { act := "President's Salary, Allowances and Privileges Act, 1975 (LVIII of 1975)"
    citation := "Second Schedule and Third Schedule (as substituted by Finance Act, 1996)"
    pdfFile := presSalPdf
    pdfPage := 8
    verbatim := "SECOND SCHEDULE | Discretionary Grant | Sumptuary Allowances | Staff Including dispensary establishment | Contract Allowance including maintenance of gardens | State conveyance including motor cars and their replacement | Tour-expenses | Total | 1,000,000 600,000 2,250,000 1,500,000 600,000 600,000 6,550,000 | THIRD SCHEDULE | Improvement, repair and maintenance of residence including maintenance and replenishment of furniture | Rates, taxes and Water | Total | Rs. 1,750,000 | Rs. 300,000 | Rs. 2,050,000." }

def presSecondSchedNoteText : StatutoryText :=
  { act := "President's Salary, Allowances and Privileges Act, 1975 (LVIII of 1975)"
    citation := "Second Schedule, Note (i) (as substituted by Finance Act, 1996)"
    pdfFile := presSalPdf
    pdfPage := 8
    verbatim := "(i) The amount of discretionary grant shall be replenished on its utilisation as a revolving fund." }

def presDeferredPayText : StatutoryText :=
  { act := "President's Salary, Allowances and Privileges Act, 1975 (LVIII of 1975)"
    citation := "s. 9"
    pdfFile := presSalPdf
    pdfPage := 5
    verbatim := "Nothing in this Act shall apply to any payment on account of the deferred pay, leave salaries, allowances, cost of passage or increments due to any officer provision for whose pay is made in the Second Schedule, and the amount of such payment shall be in addition to the maximum amounts specified in that Schedule." }

/-- The six sub-heads of the Second Schedule to Act LVIII of 1975. -/
inductive PresSecondSchedHead where
  | discretionaryGrant
  | sumptuaryAllowance
  | staffAndDispensary
  | contractAllowance
  | stateConveyance
  | tourExpenses
  deriving DecidableEq, Repr

/-- Yearly maximum (Rs.) for each Second Schedule sub-head (Finance Act, 1996 figures). -/
def presSecondSchedCapRs : PresSecondSchedHead → Nat
  | .discretionaryGrant => 1000000
  | .sumptuaryAllowance => 600000
  | .staffAndDispensary => 2250000
  | .contractAllowance  => 1500000
  | .stateConveyance    => 600000
  | .tourExpenses       => 600000

/-- Column 7 total ceiling of the Second Schedule: Rs. 6,550,000 a year.

Two statutory qualifications sit outside this figure and are not part of the ceiling test:
- **Note (i)** to the Schedule: the discretionary grant `"shall be replenished on its utilisation
  as a revolving fund"`, so Rs. 1,000,000 is the level to which that sub-head is restored rather
  than a once-a-year spending limit; outlay from the grant can therefore exceed that figure
  over a year without breaching the Schedule;
- **s. 9**: payments of deferred pay, leave salaries, allowances, cost of passage or increments
  due to officers whose pay is provided for in the Schedule `"shall be in addition to the maximum
  amounts specified in that Schedule"` (`presSecondSchedCountableExpRs`).
Section 8 separately authorises such further amounts as are necessary for the President to
discharge the duties of his office conveniently and with dignity. -/
def presSecondSchedTotalRs : Nat := 6550000

/-- Expenditure that counts against the Second Schedule maxima: gross outlay on the scheduled
heads less the s. 9 officer payments, which are `"in addition to"` those maxima. -/
def presSecondSchedCountableExpRs (grossExpRs sec9OfficerPaymentsRs : Nat) : Nat :=
  grossExpRs - sec9OfficerPaymentsRs

/-- Whether a Second Schedule sub-head is locked against reappropriation under s. 7(a) proviso
(Discretionary Grant and Sumptuary Allowance cannot be source or target). -/
def presSecondSchedLocked : PresSecondSchedHead → Bool
  | .discretionaryGrant => true
  | .sumptuaryAllowance => true
  | _                   => false

/-- Lawfulness of a Second Schedule reappropriation from `src` to `dst` keeping total yearly
expenditure `totalExpRs` within column 7. `totalExpRs` is the expenditure countable against the
Schedule (exclusive of s. 9 officer payments; see `presSecondSchedCountableExpRs`). -/
def presSecondSchedReappropriationLawful (src dst : PresSecondSchedHead)
    (totalExpRs : Nat) : Bool :=
  !presSecondSchedLocked src && !presSecondSchedLocked dst &&
    decide (totalExpRs ≤ presSecondSchedTotalRs)

/-- Third Schedule yearly ceilings (Finance Act, 1996): Rs. 1,750,000 improvement/maintenance
and Rs. 300,000 rates/taxes/water = Rs. 2,050,000 total.
(Drafting anomaly in the primary PDF: s. 7(b) proviso still references `"column 5"` even
though the 1996-substituted Third Schedule has only 3 columns, with the total in column `(3)`.) -/
def presThirdSchedImprovementRs : Nat := 1750000
def presThirdSchedRatesRs       : Nat := 300000
def presThirdSchedTotalRs       : Nat := 2050000

/-- **Exact Schedule totals & reappropriation lock:** the six Second Schedule sub-heads sum to
exactly Rs. 6,550,000, the two Third Schedule sub-heads sum to exactly Rs. 2,050,000,
reappropriation to or from Discretionary Grant or Sumptuary Allowance is barred, and s. 9
officer payments are left out of the amount tested against column 7. -/
theorem pres_schedules_exact_totals_and_reappropriation :
    presSecondSchedCapRs .discretionaryGrant + presSecondSchedCapRs .sumptuaryAllowance +
      presSecondSchedCapRs .staffAndDispensary + presSecondSchedCapRs .contractAllowance +
      presSecondSchedCapRs .stateConveyance + presSecondSchedCapRs .tourExpenses =
      presSecondSchedTotalRs ∧
    presThirdSchedImprovementRs + presThirdSchedRatesRs = presThirdSchedTotalRs ∧
    presSecondSchedReappropriationLawful .contractAllowance .tourExpenses 6550000 = true ∧
    presSecondSchedReappropriationLawful .contractAllowance .tourExpenses 6550001 = false ∧
    presSecondSchedReappropriationLawful .discretionaryGrant .tourExpenses 6550000 = false ∧
    presSecondSchedReappropriationLawful .staffAndDispensary .sumptuaryAllowance 6550000 = false ∧
    presSecondSchedCountableExpRs 6650000 100000 = 6550000 ∧
    presSecondSchedReappropriationLawful .contractAllowance .tourExpenses
      (presSecondSchedCountableExpRs 6650000 100000) = true := by
  decide +kernel

def presAirAndLeaveText : StatutoryText :=
  { act := "President's Salary, Allowances and Privileges Act, 1975 (LVIII of 1975)"
    citation := "ss. 11(1) and 12(1)-(2)"
    pdfFile := presSalPdf
    pdfPage := 6
    verbatim := "the Government shall pay to the person or persons referred to in sub-section (2) a sum of one million rupees, in the case of death | for a period not exceeding four months in the aggregate : Provided that the President may extend this period of four months in which case the reasons for the extension shall be recorded in a minute: Provided further that the President shall also be entitled to the un-utilized period of leave of four months immediately after laying down his office. | (2) The leave allowance of the President shall be fifty seven thousand rupees per mensem and shall be subject to income-tax." }

def presDutyFreeText : StatutoryText :=
  { act := "President's Salary, Allowances and Privileges Act, 1975 (LVIII of 1975)"
    citation := "s. 14(1)(a)"
    pdfFile := presSalPdf
    pdfPage := 7
    verbatim := "(a) articles for the personal use, wear or consumption of the President or any member of the family of the President provided that the cost thereof shall not exceed two hundred thousand rupees per annum;" }

/-- President's air-accident death compensation (s. 11(1)): Rs. 1,000,000. -/
def presAirAccidentDeathCompRs : Nat := 1000000

/-- President's monthly leave allowance (s. 12(2), subject to income-tax): Rs. 57,000. -/
def presLeaveAllowanceMonthlyRs : Nat := 57000

/-- President's leave-duration lawfulness under s. 12(1): up to 4 months aggregate, or more
only if reasons for extension are recorded in a minute. -/
def presLeaveLawful (months : Nat) (reasonsRecordedInMinute : Bool) : Bool :=
  decide (months ≤ 4) || reasonsRecordedInMinute

/-- Un-utilized post-demission leave entitlement (s. 12(1) 2nd proviso): `4 - utilized`. -/
def presUnutilizedLeaveMonths (utilizedMonths : Nat) : Nat :=
  4 - utilizedMonths

/-- Duty-free personal articles ceiling under s. 14(1)(a): Rs. 200,000 per annum. -/
def presDutyFreePersonalWithinCap (annualCostRs : Nat) : Bool :=
  decide (annualCostRs ≤ 200000)

/-- **Air compensation, leave minute-gate, un-utilized balance, and duty-free cap.** -/
theorem pres_air_leave_and_dutyfree :
    presAirAccidentDeathCompRs = 1000000 ∧
    presLeaveAllowanceMonthlyRs = 57000 ∧
    presLeaveLawful 4 false = true ∧
    presLeaveLawful 5 false = false ∧
    presLeaveLawful 5 true = true ∧
    presDutyFreePersonalWithinCap 200000 = true ∧
    presDutyFreePersonalWithinCap 200001 = false := by
  decide +kernel

/-- **Exact leave conservation:** whenever utilized leave is within the 4-month aggregate,
utilized plus post-demission un-utilized leave sums to exactly 4 months. -/
theorem pres_unutilized_leave_conservation {u : Nat} (hu : u ≤ 4) :
    u + presUnutilizedLeaveMonths u = 4 := by
  unfold presUnutilizedLeaveMonths
  rw [Nat.add_comm]
  exact z_sub_add_cancel hu

def presPensionEligibilityText : StatutoryText :=
  { act := "President's Pension Act, 1974 (IX of 1975)"
    citation := "ss. 2 and 3(1)-(2)"
    pdfFile := presPenPdf
    pdfPage := 2
    verbatim := "There shall be payable to every person who, having held, after the nineteenth day of December, 1971, the office of President for not less than two years and not having been removed therefrom for violating the constitution or gross misconduct, has ceased to hold such office, a monthly pension for life of eighty five percentum of the salary payable to such person free from all taxes. | 3. Provision of other facilities.-(1) The President who is entitled to pension under this Act, shall further be entitled to the facilities specified in clause (a) of the Schedule. | (2) The widow of the President referred to in sub-section (1) shall be entitled to the facilities specified in clause (b) of the Schedule." }

def presPensionSchedAText : StatutoryText :=
  { act := "President's Pension Act, 1974 (IX of 1975)"
    citation := "Schedule, clause (a)(iv), (vii), (viii), (ix)"
    pdfFile := presPenPdf
    pdfPage := 3
    verbatim := "charges of calls made therefrom to the extent of rupees seventy two thousand during a financial year in the aggregate. | Free official residence for life or rent at the rate of fifty thousand rupees per month if official residence is not provided or occupied to be maintained at Government expenses. | provision of electricity to the extent of monthly consumption of 2000 units, gas to the extent of monthly consumption of 10 | (consumption of the electricity and gas to be adjusted at the close of each financial year) and water. | An amount of one hundred thousand rupees for movement of house-hold effects and collection of papers and books. | Car allowance at the rate of twenty thousand rupees per month" }

def presPensionSchedBText : StatutoryText :=
  { act := "President's Pension Act, 1974 (IX of 1975)"
    citation := "Schedule, clause (b)(i), (ii), (iv), (viii), (ix)"
    pdfFile := presPenPdf
    pdfPage := 4
    verbatim := "(i) Fifty per centum of the pension as is or may from time to time be, payable to the President | Free official residence for life or rent at the rate of twenty-five thousand rupees per month if official residence is not provided or occupied | provision of electricity to the extent of monthly consumption of 2000 units, gas to the extent of monthly consumption of 10 | (consumption of the electricity and gas to be adjusted at the close of each financial year) and water. | charges of calls made therefrom the extent of forty-eight thousand rupees during a financial year in the aggregate. | (viii) An amount of one hundred thousand rupees for movement of house-hold effects and collection of papers and books, if not already availed by the President. | (ix) Car allowance at the rate of ten thousand rupees per month" }

/-- Cutoff date in s. 2 of the President's Pension Act, 1974: 19 December 1971. -/
def presPensionCutoffDate : Date := ⟨1971, 12, 19⟩

/-- First day on which holding the office counts towards the s. 2 qualifying period. The office
must have been held `"after the nineteenth day of December, 1971"`, so the period is reckoned from
the day office was assumed or from 20 December 1971, whichever is later. -/
def presPensionQualifyingStart (officeStart : Date) : Date :=
  if Date.strictlyAfter officeStart presPensionCutoffDate then officeStart else ⟨1971, 12, 20⟩

/-- Eligibility for presidential pension under s. 2: `"having held, after the nineteenth day of
December, 1971, the office of President for not less than two years"`, not having been removed
for violating the Constitution or gross misconduct, and having ceased to hold office.

The two years must themselves be held after 19 December 1971. Time in office on or before that
date does not count, so a tenure that merely ran past the cut-off (for instance one ending on
20 December 1971, however long it had lasted before) does not qualify. `officeStart` and
`officeEnd` are the dates of assuming and of ceasing to hold office; the two years are complete
on the second anniversary of the qualifying start. -/
def presPensionEligible (officeStart officeEnd : Date)
    (removedForViolationOrMisconduct ceasedOffice : Bool) : Bool :=
  officeStart.valid && officeEnd.valid &&
    Date.onOrBefore ((presPensionQualifyingStart officeStart).addYears 2) officeEnd &&
    !removedForViolationOrMisconduct && ceasedOffice

/-- Exact monthly pension of a retired President in **paisas** (`1 Rs = 100 paisas`):
`85%` of `salaryRs` rupees = `salaryRs * 85` paisas (exact with zero rounding loss). -/
def presMonthlyPensionPaisas (salaryRs : Nat) : Nat :=
  salaryRs * 85

/-- Exact monthly pension of a President's widow under Schedule `(b)(i)` in **paisas**:
`50%` of the President's pension (`42.5%` of salary). For `2 * pensionPaisas`, we record the
exact half-paisa-free amount whenever `salaryRs` is even (which holds for Rs. 846,550). -/
def presWidowMonthlyPensionPaisas (salaryRs : Nat) : Nat :=
  presMonthlyPensionPaisas salaryRs / 2

/-- Comparative Schedule `(a)` (former President) vs `(b)` (widow) monetary ceilings. -/
def presPensionRentCapRs (isWidow : Bool) : Nat := if isWidow then 25000 else 50000
def presPensionCarFloorRs (isWidow : Bool) : Nat := if isWidow then 10000 else 20000
def presPensionPhoneCapRs (isWidow : Bool) : Nat := if isWidow then 48000 else 72000
def presPensionElecUnitsMonthly : Nat := 2000
def presPensionGasHM3Monthly    : Nat := 10

/-- Household-effects movement grant (Rs. 100,000): payable to the widow ONLY if not already
availed by the President (`Schedule (b)(viii)`). -/
def presWidowMovementGrantRs (alreadyAvailedByPresident : Bool) : Nat :=
  if alreadyAvailedByPresident then 0 else 100000

/-- **Presidential pension eligibility, exact 85% / 42.5% paisa figures, and Schedule (a)/(b)
ratios:** two years in office in total do not qualify where they end on 20 December 1971 (one
day after the cut-off), and neither does a longer tenure ending that day; a tenure that began
before the cut-off qualifies only from 20 December 1973, two years after the cut-off; a tenure
wholly after the cut-off qualifies on its second anniversary and not a day earlier. On the
Rs. 846,550 statutory salary, the President's monthly pension is exactly
Rs. 719,567.50 (`71,956,750` paisas) and the widow's 50% pension is exactly Rs. 359,783.75
(`35,978,375` paisas); rent and car floors stand at exact `2 : 1` and phone caps at `3 : 2`. -/
theorem pres_pension_rules_and_ratios :
    presPensionEligible ⟨1969, 12, 20⟩ ⟨1971, 12, 20⟩ false true = false ∧
    presPensionEligible ⟨1969, 3, 25⟩ ⟨1971, 12, 20⟩ false true = false ∧
    presPensionEligible ⟨1969, 3, 25⟩ ⟨1973, 12, 19⟩ false true = false ∧
    presPensionEligible ⟨1969, 3, 25⟩ ⟨1973, 12, 20⟩ false true = true ∧
    presPensionEligible ⟨1971, 12, 20⟩ ⟨1973, 8, 14⟩ false true = false ∧
    presPensionEligible ⟨1971, 12, 20⟩ ⟨1973, 12, 20⟩ false true = true ∧
    presPensionEligible ⟨1973, 8, 14⟩ ⟨1975, 8, 13⟩ false true = false ∧
    presPensionEligible ⟨1973, 8, 14⟩ ⟨1975, 8, 14⟩ false true = true ∧
    presPensionEligible ⟨1973, 8, 14⟩ ⟨1978, 9, 16⟩ true true = false ∧
    presPensionEligible ⟨1973, 8, 14⟩ ⟨1978, 9, 16⟩ false false = false ∧
    presPensionEligible ⟨1973, 2, 30⟩ ⟨1978, 9, 16⟩ false true = false ∧
    presMonthlyPensionPaisas presMonthlySalaryRs = 71956750 ∧
    presWidowMonthlyPensionPaisas presMonthlySalaryRs = 35978375 ∧
    2 * presWidowMonthlyPensionPaisas presMonthlySalaryRs =
      presMonthlyPensionPaisas presMonthlySalaryRs ∧
    presPensionRentCapRs false = 2 * presPensionRentCapRs true ∧
    presPensionCarFloorRs false = 2 * presPensionCarFloorRs true ∧
    2 * presPensionPhoneCapRs false = 3 * presPensionPhoneCapRs true ∧
    presWidowMovementGrantRs false = 100000 ∧
    presWidowMovementGrantRs true = 0 := by
  decide +kernel

private theorem presPensionQualifyingStart_year (s : Date) :
    1971 ≤ (presPensionQualifyingStart s).year := by
  unfold presPensionQualifyingStart
  by_cases hs : Date.strictlyAfter s presPensionCutoffDate = true
  · rw [if_pos hs]
    by_cases h1 : 1971 < s.year
    · exact Nat.le_of_lt h1
    · by_cases h2 : 1971 = s.year
      · exact Nat.le_of_eq h2
      · have hs' : (decide (1971 < s.year) ||
            (decide (1971 = s.year) &&
              (decide (12 < s.month) || (decide (12 = s.month) && decide (19 < s.day))))) =
            true := hs
        rw [decide_eq_false h1, decide_eq_false h2] at hs'
        have hft : false = true := hs'
        exact Bool.noConfusion hft
  · rw [if_neg hs]; exact Nat.le_refl 1971

/-- **No tenure ending in or before 1972 can qualify (s. 2):** whenever it began and however long
it lasted, the two post-cut-off years cannot be complete before 20 December 1973. -/
theorem pres_pension_requires_tenure_beyond_1972 (s e : Date) (r c : Bool)
    (h : e.year ≤ 1972) : presPensionEligible s e r c = false := by
  have hq : 1971 ≤ (presPensionQualifyingStart s).year := presPensionQualifyingStart_year s
  have h73 : 1972 < (presPensionQualifyingStart s).year + 2 :=
    Nat.lt_of_lt_of_le (by decide : 1972 < 1971 + 2) (Nat.add_le_add_right hq 2)
  have hlt : e.year < (presPensionQualifyingStart s).year + 2 := Nat.lt_of_le_of_lt h h73
  have hafter : Date.strictlyAfter ((presPensionQualifyingStart s).addYears 2) e = true := by
    show (decide (e.year < (presPensionQualifyingStart s).year + 2) || _) = true
    rw [decide_eq_true hlt]; rfl
  unfold presPensionEligible Date.onOrBefore
  rw [hafter]
  show (s.valid && e.valid && false && !r && c) = false
  rw [z_and_false_right]; rfl

/-- **No pension on removal for violating the Constitution or gross misconduct, and none while
still in office (s. 2).** -/
theorem pres_pension_removed_or_incumbent_ineligible (s e : Date) (b : Bool) :
    presPensionEligible s e true b = false ∧ presPensionEligible s e b false = false := by
  refine ⟨?_, ?_⟩
  · unfold presPensionEligible
    rw [show (!true) = false from rfl, z_and_false_right]; rfl
  · unfold presPensionEligible
    exact z_and_false_right _

/-! ## 2. Chairman & Speaker (LXXXII of 1975) and Deputy Chairman & Deputy Speaker
    (LXXXIII of 1975) (Salaries, Allowances and Privileges) Acts, 1975 -/

def csCorePayText : StatutoryText :=
  { act := "Chairman and Speaker (Salaries, Allowances and Privileges) Act, 1975 (LXXXII of 1975)"
    citation := "ss. 3, 4, 5(1)-(2), and 6"
    pdfFile := csPdf
    pdfPage := 3
    verbatim := "3. Salary. There shall be paid to the Chairman and the Speaker a salary at the rate of forty thousand rupees per mensem: Provided that, if a person who has retired from the service of Pakistan is elected as Chairman or Speaker after the commencement of this Act, his pension shall be held in abeyance and shall not be payable for the period he holds the office of Chairman or Speaker. | 4. Equipment allowance. The Chairman and the Speaker may, on his election as such, draw five thousand rupees as an allowance for equipping himself: Provided that, during the ten years immediately preceding the said election, he had not drawn an allowance for the same purpose | (a) the actual travelling expenses for himself and his family; | (b) the cost of transporting personal servants, not exceeding two, by the lowest class of accommodation; and (c) the cost of transporting household effects, not exceeding one hundred and twenty maunds, by goods train, steamer or other craft, excluding aircraft | (2) No claim shall lie for any travel or transportation not performed or effected within six months of the date of taking up or laying down office, as the case may be. | 6. Sumptuary allowance. The Chairman and the Speaker shall receive sumptuary allowance at the rate of six thousand rupees per mensem." }

def dcsCorePayText : StatutoryText :=
  { act := "Deputy Chairman and Deputy Speaker (Salaries, Allowances and Privileges) Act, 1975 (LXXXIII of 1975)"
    citation := "ss. 3, 4, and 5(1)-(2)"
    pdfFile := dcsPdf
    pdfPage := 4
    verbatim := "3. Salary. There shall be paid to the Deputy Chairman and the Deputy Speaker a salary at the rate of thirty seven-thousand rupees per mensem : Provided that, if a person who has retired from the service of Pakistan is elected as Deputy Chairman or Deputy Speaker after the commencement of this Act, his pension shall be held in abeyance and shall not be payable for the period he holds the office of Deputy Chairman or Deputy Speaker. | 4. Equipment Allowance. The Deputy Chairman and the Deputy Speaker may, on his election as such, draw five thousand rupees as an allowance for equipping himself: Provided that, during the ten years immediately preceding the said election, he had not drawn an allowance for the same purpose | (a) the actual travelling expenses for himself and his family; | (b) the cost of transporting personal servants, not exceeding two, by the lowest class of accommodation; and | (c) the cost of transporting household effects, not exceeding one hundred and twenty maunds, by goods train, steamer or other craft, excluding aircraft | (2) No claim shall lie for any travel or transportation not performed or effected within six months" }

def dcsSumptuaryAndResidenceText : StatutoryText :=
  { act := "Deputy Chairman and Deputy Speaker (Salaries, Allowances and Privileges) Act, 1975 (LXXXIII of 1975)"
    citation := "ss. 6 and 8(1)-(4)"
    pdfFile := dcsPdf
    pdfPage := 5
    verbatim := "6. Sumptuary allowance. The Deputy Chairman and the Deputy Speaker shall receive sumptuary allowance at the rate of six thousand rupees per mensem. | to the use of a residence throughout his term of office, and for a period of fifteen days immediately thereafter, and no charge shall fall on him personally in respect of its maintenance: Provided that half of the electricity and gas charges in excess of three thousand rupees per mensem shall be paid by the Deputy Chairman, or as the case may be, the Deputy Speaker. | (1A) the assessed rent of a house hired for the use of the Deputy Chairman, or Deputy Speaker shall in no use exceed fifteen thousand and five hundred rupees per mensem. | (2) The official resident shall be furnished by Government at a cost not exceeding one hundred thousand rupees. | (3) If, at the time a Deputy Chairman or a Deputy Speaker enters upon his office an official residence is not provided to him, he shall, until such residence is provided by the Government, be paid the actual expenditure incurred by him on furnished accommodation for himself and his family, subject to a maximum of fifteen thousand and five hundred rupees per mensem. | (4) Where the Deputy Chairman or the Deputy Speaker chooses to reside in his own house, he may be paid a monthly sum of seven thousand rupees in lieu of the furnished accommodation and to cover all expenses on its maintenance:" }

def csResidenceText : StatutoryText :=
  { act := "Chairman and Speaker (Salaries, Allowances and Privileges) Act, 1975 (LXXXII of 1975)"
    citation := "s. 8(1)-(4)"
    pdfFile := csPdf
    pdfPage := 4
    verbatim := "8. Official residence.-(1) The Chairman and the Speaker shall be entitled, without payment of rent, to the use of a residence throughout his term of office, and for a period of fifteen days immediately thereafter, and no charge shall fall on him personally in respect of its maintenance. | (1A) The assessed rent of house hired for the use of the Chairman or the Speaker shall in no case exceed seventeen thousand rupees per mensem. | (2) The official residence shall be furnished by Government at a cost not exceeding one hundred thousand rupees. | (3) If at the time a Chairman or a Speaker enters upon his office, an official residence is not provided to him, he shall, until such residence is provided by the Government, be paid the actual expenditure incurred by him on furnished accommodation for himself and his family, subject to a maximum of seventeen thousand rupees per mensem. | (4) Where the Chairman or the Speaker chooses to reside in his own house, he may be paid a monthly sum of seventeen thousand rupees in lieu of the furnished accommodation and to cover all expenses on its maintenance:" }

/-- Parliamentary presiding-office tier across Acts LXXXII and LXXXIII of 1975. -/
inductive PresidingOffice where
  | chairmanOrSpeaker
  | deputyChairmanOrSpeaker
  deriving DecidableEq, Repr

/-- Base statutory monthly salary (Rs.) under s. 3 (subject to Gazette revision under
ss. 19A/19AA of Act LXXXII and ss. 19A/19B of Act LXXXIII). -/
def presidingBaseSalaryRs : PresidingOffice → Nat
  | .chairmanOrSpeaker       => 40000
  | .deputyChairmanOrSpeaker => 37000

/-- Whether a retired civil servant's pension is payable while holding presiding office
(s. 3 proviso of both Acts: held in abeyance during tenure). -/
def presidingPensionPayableDuringTenure (retiredFromServiceOfPakistan : Bool) : Bool :=
  !retiredFromServiceOfPakistan

/-- Equipment allowance (Rs. 5,000) under s. 4 of both Acts: barred if drawn for an enumerated
constitutional or diplomatic office within the 10 immediately preceding years. -/
def presidingEquipmentAllowanceRs (drawnPriorOfficeAllowance : Bool)
    (yearsSincePriorDraw : Nat) : Nat :=
  if drawnPriorOfficeAllowance && decide (yearsSincePriorDraw < 10) then 0 else 5000

/-- Servant ceiling under s. 5(1)(b) of Acts LXXXII and LXXXIII of 1975: two. Taking-up and
laying-down claims of the presiding officers use the shared `OfficeTravelClaim` model of s. 5:
own and family travel by any mode (clause (a)); servants reimbursed up to two (clause (b));
household effects reimbursed up to 120 maunds unless sent by aircraft (clause (c)); and the
six-month bar (sub-section (2)). -/
def presidingTravelServantCap : Nat := 2

/-- **Presiding officers' taking-up / laying-down travel (s. 5 of both Acts):** the officer's own
journey is claimable even by air; three servants and 121 maunds are reimbursed as two servants
and 120 maunds; effects sent by air are not reimbursed while the other heads stand; and nothing
is claimable for a leg performed in the seventh month. -/
theorem presiding_travel_caps (t : Nat) :
    (OfficeTravelClaim.mk true 3 121 false t (t + 6)).ownTravelClaimable = true ∧
    (OfficeTravelClaim.mk true 3 121 false t (t + 6)).servantsReimbursed
      presidingTravelServantCap = 2 ∧
    (OfficeTravelClaim.mk true 3 121 false t (t + 6)).effectsMaundsReimbursed = 120 ∧
    (OfficeTravelClaim.mk true 2 120 true t (t + 6)).ownTravelClaimable = true ∧
    (OfficeTravelClaim.mk true 2 120 true t (t + 6)).servantsReimbursed
      presidingTravelServantCap = 2 ∧
    (OfficeTravelClaim.mk true 2 120 true t (t + 6)).effectsMaundsReimbursed = 0 ∧
    (OfficeTravelClaim.mk false 2 120 false t (t + 7)).ownTravelClaimable = false ∧
    (OfficeTravelClaim.mk false 2 120 false t (t + 7)).servantsReimbursed
      presidingTravelServantCap = 0 := by
  have h6 : withinWindow t (t + 6) 6 = true := (withinWindow_boundary t 6).1
  have h7 : withinWindow t (t + 7) 6 = false := (withinWindow_boundary t 6).2
  refine ⟨h6, ?_, ?_, h6, ?_, ?_, h7, ?_⟩
  · show (if withinWindow t (t + 6) 6 = true then min 3 2 else 0) = 2
    rw [h6]; rfl
  · show (if (withinWindow t (t + 6) 6 && !false) = true then min 121 120 else 0) = 120
    rw [h6]; rfl
  · show (if withinWindow t (t + 6) 6 = true then min 2 2 else 0) = 2
    rw [h6]; rfl
  · show (if (withinWindow t (t + 6) 6 && !true) = true then min 120 120 else 0) = 0
    rw [h6]; rfl
  · show (if withinWindow t (t + 7) 6 = true then min 2 2 else 0) = 0
    rw [h7]; rfl

/-- Sumptuary allowance (Rs. 6,000/month under s. 6 of both Acts), post-tenure residence
grace (15 days under s. 8(1)), furnishing cap (Rs. 100,000 under s. 8(2)), hired/unprovided
monthly rent ceiling (s. 8(1A),(3)), and own-house monthly allowance (s. 8(4)). -/
def presidingSumptuaryRs : Nat := 6000
def presidingPostTenureGraceDays : Nat := 15
def presidingFurnishingCapRs : Nat := 100000

def presidingHiredResidenceCapRs : PresidingOffice → Nat
  | .chairmanOrSpeaker       => 17000
  | .deputyChairmanOrSpeaker => 15500

def presidingOwnHouseAllowanceRs : PresidingOffice → Nat
  | .chairmanOrSpeaker       => 17000
  | .deputyChairmanOrSpeaker => 7000

/-- Monthly electricity and gas contribution (in **paisas**) payable by the Deputy Chairman or
Deputy Speaker under Act LXXXIII s. 8(1) proviso: half of charges in excess of Rs. 3,000/month
(`(billRs - 3000) * 50` paisas). The Chairman/Speaker's corresponding proviso was omitted by
Finance Act, 1997 (XXII of 1997), s. 6. -/
def presidingUtilitySharePaisas (office : PresidingOffice) (monthlyBillRs : Nat) : Nat :=
  match office with
  | .chairmanOrSpeaker       => 0
  | .deputyChairmanOrSpeaker => (monthlyBillRs - 3000) * 50

/-- **Presiding-office core pay, 10-year equipment bar, residence hierarchy, and Deputy's
utility excess rule:** proves every statutory threshold across Acts LXXXII and LXXXIII,
including the sharp gap in Deputy's own-house allowance (Rs. 7,000 vs Rs. 15,500 hired cap). -/
theorem presiding_core_pay_and_residence_caps :
    presidingBaseSalaryRs .chairmanOrSpeaker = 40000 ∧
    presidingBaseSalaryRs .deputyChairmanOrSpeaker = 37000 ∧
    presidingPensionPayableDuringTenure true = false ∧
    presidingEquipmentAllowanceRs true 9 = 0 ∧
    presidingEquipmentAllowanceRs true 10 = 5000 ∧
    presidingEquipmentAllowanceRs false 0 = 5000 ∧
    presidingHiredResidenceCapRs .chairmanOrSpeaker = 17000 ∧
    presidingHiredResidenceCapRs .deputyChairmanOrSpeaker = 15500 ∧
    presidingOwnHouseAllowanceRs .chairmanOrSpeaker = 17000 ∧
    presidingOwnHouseAllowanceRs .deputyChairmanOrSpeaker = 7000 ∧
    presidingUtilitySharePaisas .chairmanOrSpeaker 10000 = 0 ∧
    presidingUtilitySharePaisas .deputyChairmanOrSpeaker 3000 = 0 ∧
    presidingUtilitySharePaisas .deputyChairmanOrSpeaker 3001 = 50 ∧
    presidingUtilitySharePaisas .deputyChairmanOrSpeaker 5000 = 100000 := by
  decide +kernel

/-- **Deputy's utility share is zero up to Rs. 3,000 and exact half of excess above Rs. 3,000.** -/
theorem dcs_utility_share_formula (billRs : Nat) :
    (billRs ≤ 3000 → presidingUtilitySharePaisas .deputyChairmanOrSpeaker billRs = 0) ∧
    (3000 ≤ billRs →
      2 * presidingUtilitySharePaisas .deputyChairmanOrSpeaker billRs = (billRs - 3000) * 100) := by
  refine ⟨?_, ?_⟩
  · intro hle
    unfold presidingUtilitySharePaisas
    rw [z_sub_eq_zero_of_le hle, Nat.zero_mul]
  · intro _
    unfold presidingUtilitySharePaisas
    rw [Nat.mul_comm 2, z_mul_assoc]

def csDailyAllowanceText : StatutoryText :=
  { act := "Chairman and Speaker (Salaries, Allowances and Privileges) Act, 1975 (LXXXII of 1975)"
    citation := "ss. 9(5) and proviso, and 10(1)-(2)"
    pdfFile := csPdf
    pdfPage := 6
    verbatim := "for a journey performed on official business by road beyond a radius of five miles from his headquarters, to a mileage allowance of two rupees per kilometer if a public conveyance is used or one rupee and fifty paisa per kilometer if a private car is used, and in any other case to an allowance at the rate of one hundred and fifty rupees per day: | Provided that the allowance mentioned in this sub-section shall be admissible only in respect of | (a) a journey or that part of a journey which has to be undertaken by road in the public interest or in the absence of railway communication; and | (b) a short journey which cannot conveniently be undertaken by rail and which involves an absence from headquarters for more than eight consecutive hours. | 10. Daily allowance during halt.-(1) The Chairman and the Speaker, while on tour on official business, shall be entitled to receive a daily allowance of four hundred rupees for each day of halt except that, when he stays in a reserved railway saloon, the allowance shall be twenty-five rupees per day. | (2) The allowance mentioned in sub-section (1) shall be admissible | (a) at half of the full rate for the day of arrival at, and departure from, the place of halt, but no daily allowance shall be admissible in respect of a place of halt from which the Chairman or the Speaker departs on the same day on which he arrived at it; and | (b) except as provided in clause (a), at the full rate for first ten days of each continuous halt, at three-fourths of the full rate for the next twenty days and at half of the full rate thereafter." }

def csContinuousHaltAndAirLeaveText : StatutoryText :=
  { act := "Chairman and Speaker (Salaries, Allowances and Privileges) Act, 1975 (LXXXII of 1975)"
    citation := "ss. 11, 16(1), and 17(1)-(2)"
    pdfFile := csPdf
    pdfPage := 7
    verbatim := "11. Halt on tour. A halt on tour shall be treated as continuous halt unless terminated by an absence at a distance from the halting place exceeding five miles for a period which includes not less than seven successive nights. | a sum of three hundred thousand rupees in the case of death | 17. Leave.-(1)The President may grant to the Chairman and the Speaker during his term of office, at any one time or from time to time, leave of absence for urgent reasons of health or private affairs, for a period not exceeding in the aggregate three months. | (2) The Chairman and the Speaker shall be entitled to receive leave salary of twenty thousand two hundred and fifty rupees per mensem." }

def csDiscretionaryText : StatutoryText :=
  { act := "Chairman and Speaker (Salaries, Allowances and Privileges) Act, 1975 (LXXXII of 1975)"
    citation := "s. 17A (as substituted by Act XVI of 2010)"
    pdfFile := csPdf
    pdfPage := 8
    verbatim := "17A. Discretionary Grant. The Chairman and the Speaker shall be entitled to authorized discretionary grant of six hundred thousand rupees per annum or such amount as may be decided by the Finance Committee of each House; and" }

def dcsDailyAllowanceText : StatutoryText :=
  { act := "Deputy Chairman and Deputy Speaker (Salaries, Allowances and Privileges) Act, 1975 (LXXXIII of 1975)"
    citation := "ss. 10(1)-(2) and 11"
    pdfFile := dcsPdf
    pdfPage := 8
    verbatim := "10. Daily allowance during halt.- (1) The Deputy Chairman and the Deputy Speaker, while on tour on official business, shall be entitled to receive a daily allowance of four hundred rupees for each day of halt except that, when he stays in a reserved railway saloon, the allowance shall be twenty-five rupees per day. | (2) The allowance mentioned in sub-section (1) shall be admissible | (a) at half of the full rate for day of arrival at, and departure from, the place of halt, but no daily allowance shall be admissible in respect of a place of halt from which the Deputy Chairman or the Deputy Speaker departs on the same day on which he arrived at it; and | (b) except as provided in clause (a), at the full rate for the first ten days of each continuous halt at three-fourth of the full rate for the next twenty days and at halt of the full rate thereafter. | 11. Halt on tour. A halt on tour shall be treated as continuous halt unless terminated by an absence at a distance from the halting place exceeding five miles for a period which includes not less than seven successive nights." }

def dcsAirLeaveDiscretionaryText : StatutoryText :=
  { act := "Deputy Chairman and Deputy Speaker (Salaries, Allowances and Privileges) Act, 1975 (LXXXIII of 1975)"
    citation := "ss. 16(1), 17(1)-(2), and 17A"
    pdfFile := dcsPdf
    pdfPage := 9
    verbatim := "a sum of three hundred thousand rupees in the case of death | leave of absence for urgent reasons of health or private affairs, for a period not exceeding in the aggregate three months. | (2) The Deputy Chairman and the Deputy Speaker shall be entitled to receive leave salary of eighteen thousand rupees per mensem. | 17A. Discretionary Grant. The Deputy Chairman and Deputy Speaker shall be authorised to discretionary grant of four hundred thousand rupees per annum." }

/-- Kind of day during a tour halt under s. 10(2) of Acts LXXXII and LXXXIII of 1975.
`fullHaltDay d` is the `d`-th day (1-indexed) of the continuous halt as reckoned for clause (b);
the days of arrival and departure are governed by clause (a) (`"except as provided in clause
(a)"`). Whether the day of arrival is itself counted among `"the first ten days"` is not stated
by the text and is left to the caller's numbering. -/
inductive HaltDayKind where
  | sameDayArrivalAndDeparture
  | arrivalOrDepartureDay
  | fullHaltDay (continuousDayNumber : Nat) -- 1-indexed day of continuous halt
  deriving DecidableEq, Repr

/-- Full daily rate under s. 10(1), in **paisas** (`1 Rs = 100 paisas`): Rs. 400 (`40000`), or
Rs. 25 (`2500`) when the officer stays in a reserved railway saloon. -/
def presidingFullDailyRatePaisas (inReservedSaloon : Bool) : Nat :=
  if inReservedSaloon then 2500 else 40000

/-- Quarters of the full rate admissible on day `d` (1-indexed) of a continuous halt under
s. 10(2)(b): full (`4/4`) for the first ten days, three-fourths (`3/4`) for the next twenty, and
half (`2/4`) thereafter. Day number `0` is not a day of halt. -/
def haltTaperQuarters (d : Nat) : Nat :=
  if d = 0 then 0
  else if d ≤ 10 then 4
  else if d ≤ 30 then 3
  else 2

/-- Quarters of the full rate admissible on a day of halt under s. 10(2): none where arrival and
departure fall on the same day and half (`2/4`) on the day of arrival and on the day of
departure (clause (a)); otherwise the clause (b) taper. -/
def haltRateQuarters : HaltDayKind → Nat
  | .sameDayArrivalAndDeparture => 0
  | .arrivalOrDepartureDay      => 2
  | .fullHaltDay d              => haltTaperQuarters d

/-- Daily allowance for a day of halt under s. 10(1)-(2), in **paisas**. Sub-section (2) governs
`"the allowance mentioned in sub-section (1)"`, which includes the Rs. 25 saloon rate, so the
nil day, the half-rate days and the taper apply to the saloon rate exactly as to the Rs. 400
rate:
- ordinary: Rs. 400 (`40000`) full, Rs. 300 (`30000`) at three-fourths, Rs. 200 (`20000`) at half;
- saloon: Rs. 25 (`2500`) full, Rs. 18.75 (`1875`) at three-fourths, Rs. 12.50 (`1250`) at half.
Both full rates are divisible by four, so the division is exact
(`presiding_daily_allowance_exact`). -/
def presidingDailyAllowancePaisas (inReservedSaloon : Bool) (day : HaltDayKind) : Nat :=
  presidingFullDailyRatePaisas inReservedSaloon * haltRateQuarters day / 4

/-- Whether an absence terminates a continuous halt under s. 11 of both Acts: distance must
strictly exceed 5 miles AND cover at least 7 successive nights. -/
def continuousHaltBroken (distanceMiles successiveNights : Nat) : Bool :=
  decide (5 < distanceMiles) && decide (7 ≤ successiveNights)

/-- Admissibility of the road allowance under s. 9(5) and its proviso. The journey must be by
road `"beyond a radius of five miles from his headquarters"`, and the allowance is `"admissible
only in respect of"`:
- (a) a journey, or part of one, `"which has to be undertaken by road in the public interest or
  in the absence of railway communication"`; and
- (b) `"a short journey which cannot conveniently be undertaken by rail and which involves an
  absence from headquarters for more than eight consecutive hours"`.

**Interpretive flag:** clauses (a) and (b) are read as two kinds of admissible journey (either
suffices), the `"and"` joining the items of the list; they cannot sensibly be cumulative, since
(a) covers journeys with no railway while (b) presupposes one. -/
def presidingRoadMileageEligible (radiusMiles : Nat)
    (mustGoByRoadInPublicInterest noRailwayCommunication
      shortJourneyNotConvenientByRail : Bool) (absenceHours : Nat) : Bool :=
  decide (5 < radiusMiles) &&
    (mustGoByRoadInPublicInterest || noRailwayCommunication ||
      (shortJourneyNotConvenientByRail && decide (8 < absenceHours)))

/-- Air-accident death compensation, leave ceiling, leave salary, and discretionary grant across
Acts LXXXII and LXXXIII of 1975. -/
def presidingAirAccidentDeathCompRs : Nat := 300000
def presidingLeaveMaxMonths : Nat := 3

def presidingLeaveSalaryRs : PresidingOffice → Nat
  | .chairmanOrSpeaker       => 20250
  | .deputyChairmanOrSpeaker => 18000

/-- Discretionary grant per annum under s. 17A. For the Deputy Chairman and Deputy Speaker the
figure is Rs. 400,000. For the Chairman and Speaker the section gives `"six hundred thousand
rupees per annum or such amount as may be decided by the Finance Committee of each House"`:
Rs. 600,000 is therefore the **default statutory figure**, which the Finance Committee of either
House may replace with another amount. This function returns the default only. -/
def presidingDiscretionaryGrantRs : PresidingOffice → Nat
  | .chairmanOrSpeaker       => 600000
  | .deputyChairmanOrSpeaker => 400000

/-- **Daily allowance taper (ordinary and saloon rates), continuous-halt break, road allowance
proviso, air benefit, leave, and discretionary grants across Acts LXXXII and LXXXIII.** -/
theorem presiding_tour_leave_and_grants :
    presidingDailyAllowancePaisas false .sameDayArrivalAndDeparture = 0 ∧
    presidingDailyAllowancePaisas false .arrivalOrDepartureDay = 20000 ∧
    presidingDailyAllowancePaisas false (.fullHaltDay 1) = 40000 ∧
    presidingDailyAllowancePaisas false (.fullHaltDay 10) = 40000 ∧
    presidingDailyAllowancePaisas false (.fullHaltDay 11) = 30000 ∧
    presidingDailyAllowancePaisas false (.fullHaltDay 30) = 30000 ∧
    presidingDailyAllowancePaisas false (.fullHaltDay 31) = 20000 ∧
    presidingDailyAllowancePaisas true .sameDayArrivalAndDeparture = 0 ∧
    presidingDailyAllowancePaisas true .arrivalOrDepartureDay = 1250 ∧
    presidingDailyAllowancePaisas true (.fullHaltDay 1) = 2500 ∧
    presidingDailyAllowancePaisas true (.fullHaltDay 10) = 2500 ∧
    presidingDailyAllowancePaisas true (.fullHaltDay 11) = 1875 ∧
    presidingDailyAllowancePaisas true (.fullHaltDay 30) = 1875 ∧
    presidingDailyAllowancePaisas true (.fullHaltDay 31) = 1250 ∧
    continuousHaltBroken 5 7 = false ∧
    continuousHaltBroken 6 6 = false ∧
    continuousHaltBroken 6 7 = true ∧
    presidingRoadMileageEligible 5 true true true 10 = false ∧
    presidingRoadMileageEligible 6 true false false 0 = true ∧
    presidingRoadMileageEligible 6 false true false 0 = true ∧
    presidingRoadMileageEligible 6 false false true 8 = false ∧
    presidingRoadMileageEligible 6 false false true 9 = true ∧
    presidingRoadMileageEligible 6 false false false 24 = false ∧
    presidingAirAccidentDeathCompRs = 300000 ∧
    presidingLeaveMaxMonths = 3 ∧
    presidingLeaveSalaryRs .chairmanOrSpeaker = 20250 ∧
    presidingLeaveSalaryRs .deputyChairmanOrSpeaker = 18000 ∧
    presidingDiscretionaryGrantRs .chairmanOrSpeaker = 600000 ∧
    presidingDiscretionaryGrantRs .deputyChairmanOrSpeaker = 400000 := by
  decide +kernel

private theorem haltTaperQuarters_values (d : Nat) :
    haltTaperQuarters d = 0 ∨ haltTaperQuarters d = 2 ∨
    haltTaperQuarters d = 3 ∨ haltTaperQuarters d = 4 := by
  unfold haltTaperQuarters
  by_cases h0 : d = 0
  · rw [if_pos h0]; exact Or.inl rfl
  · rw [if_neg h0]
    by_cases h10 : d ≤ 10
    · rw [if_pos h10]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [if_neg h10]
      by_cases h30 : d ≤ 30
      · rw [if_pos h30]; exact Or.inr (Or.inr (Or.inl rfl))
      · rw [if_neg h30]; exact Or.inr (Or.inl rfl)

private theorem haltRateQuarters_values (day : HaltDayKind) :
    haltRateQuarters day = 0 ∨ haltRateQuarters day = 2 ∨
    haltRateQuarters day = 3 ∨ haltRateQuarters day = 4 := by
  cases day with
  | sameDayArrivalAndDeparture => exact Or.inl rfl
  | arrivalOrDepartureDay => exact Or.inr (Or.inl rfl)
  | fullHaltDay d => exact haltTaperQuarters_values d

/-- **Exactness of the s. 10(2) fractions:** four times the allowance equals the full rate times
the admissible number of quarters, for the saloon rate as for the ordinary rate; no paisa is
lost to rounding on any kind of day. -/
theorem presiding_daily_allowance_exact (inSaloon : Bool) (day : HaltDayKind) :
    4 * presidingDailyAllowancePaisas inSaloon day =
      presidingFullDailyRatePaisas inSaloon * haltRateQuarters day := by
  unfold presidingDailyAllowancePaisas
  cases haltRateQuarters_values day with
  | inl h => rw [h]; cases inSaloon <;> decide
  | inr h =>
    cases h with
    | inl h => rw [h]; cases inSaloon <;> decide
    | inr h =>
      cases h with
      | inl h => rw [h]; cases inSaloon <;> decide
      | inr h => rw [h]; cases inSaloon <;> decide

private theorem haltTaperQuarters_antitone {d₁ d₂ : Nat} (h1 : 0 < d₁) (hle : d₁ ≤ d₂) :
    haltTaperQuarters d₂ ≤ haltTaperQuarters d₁ := by
  have h2 : 0 < d₂ := Nat.lt_of_lt_of_le h1 hle
  have hne1 : d₁ ≠ 0 := Nat.ne_of_gt h1
  have hne2 : d₂ ≠ 0 := Nat.ne_of_gt h2
  unfold haltTaperQuarters
  rw [if_neg hne2, if_neg hne1]
  by_cases ha : d₁ ≤ 10
  · rw [if_pos ha]
    by_cases hb : d₂ ≤ 10
    · rw [if_pos hb]; exact Nat.le_refl 4
    · rw [if_neg hb]
      by_cases hc : d₂ ≤ 30
      · rw [if_pos hc]; decide
      · rw [if_neg hc]; decide
  · rw [if_neg ha]
    have hnotb : ¬ d₂ ≤ 10 := fun hb => ha (Nat.le_trans hle hb)
    rw [if_neg hnotb]
    by_cases hc1 : d₁ ≤ 30
    · rw [if_pos hc1]
      by_cases hc2 : d₂ ≤ 30
      · rw [if_pos hc2]; exact Nat.le_refl 3
      · rw [if_neg hc2]; decide
    · rw [if_neg hc1]
      have hnotc2 : ¬ d₂ ≤ 30 := fun hc2 => hc1 (Nat.le_trans hle hc2)
      rw [if_neg hnotc2]; exact Nat.le_refl 2

/-- **Monotone taper of continuous-halt daily allowance:** for any two positive halt days
`1 ≤ d₁ ≤ d₂`, the daily allowance on `d₂` never exceeds that on `d₁`, at the saloon rate as at
the ordinary rate. -/
theorem presiding_daily_allowance_taper (inSaloon : Bool) {d₁ d₂ : Nat}
    (h1 : 0 < d₁) (hle : d₁ ≤ d₂) :
    presidingDailyAllowancePaisas inSaloon (.fullHaltDay d₂) ≤
      presidingDailyAllowancePaisas inSaloon (.fullHaltDay d₁) :=
  z_div_le_div_right 4
    (z_mul_le_mul_left (presidingFullDailyRatePaisas inSaloon)
      (haltTaperQuarters_antitone h1 hle))

/-- **Cross-Act constitutional-office hierarchy:** compares the President (Act LVIII of 1975),
Chairman/Speaker (Act LXXXII of 1975), and Deputy Chairman/Deputy Speaker (Act LXXXIII of 1975)
across statutory salary, equipment allowance, air-accident death benefit, leave duration and
leave pay, and discretionary grant. The Chairman/Speaker grant compared is the **default
statutory figure** of Rs. 600,000 in s. 17A; the section also allows `"such amount as may be
decided by the Finance Committee of each House"`, and a Committee-decided amount is not ranked
by this theorem. -/
theorem constitutional_office_hierarchy :
    presidingBaseSalaryRs .deputyChairmanOrSpeaker < presidingBaseSalaryRs .chairmanOrSpeaker ∧
    presidingBaseSalaryRs .chairmanOrSpeaker < presMonthlySalaryRs ∧
    presidingEquipmentAllowanceRs false 0 < presEquipmentAllowanceRs true ∧
    presidingAirAccidentDeathCompRs < presAirAccidentDeathCompRs ∧
    presidingLeaveMaxMonths < 4 ∧
    presidingLeaveSalaryRs .deputyChairmanOrSpeaker < presidingLeaveSalaryRs .chairmanOrSpeaker ∧
    presidingLeaveSalaryRs .chairmanOrSpeaker < presLeaveAllowanceMonthlyRs ∧
    presidingDiscretionaryGrantRs .deputyChairmanOrSpeaker <
      presidingDiscretionaryGrantRs .chairmanOrSpeaker ∧
    presidingDiscretionaryGrantRs .chairmanOrSpeaker <
      presSecondSchedCapRs .discretionaryGrant := by
  decide +kernel

/-! ## 3. Societies Registration Act, 1860 (XXI of 1860) -/

def socFormationText : StatutoryText :=
  { act := "Societies Registration Act, 1860 (XXI of 1860)"
    citation := "s. 1"
    pdfFile := socPdf
    pdfPage := 3
    verbatim := "1. Societies formed by memorandum of association and registration.-Any seven or more persons associated for any literary, scientific or charitable purpose, or for any such purpose as is described in section 20 of this Act, may, by subscribing their names to a memorandum of association and filing the same with the Registrar of Joint-stock Companies | from themselves into a society under this Act." }

def socCertFeeAnnualListText : StatutoryText :=
  { act := "Societies Registration Act, 1860 (XXI of 1860)"
    citation := "ss. 2, 3, and 4"
    pdfFile := socPdf
    pdfPage := 4
    verbatim := "A copy of the rules and regulations of the society, certified to be a correct copy by not less than three of the members of the governing body, shall be filed with the memorandum of association. | There shall be paid to the registrar for every such registration a fee of fifty rupees, or such smaller fee as the Provincial Government may, from time to time, direct; | Once in every year, on or before the fourteenth day succeeding the day on which, according to the rules of the society, the annual general meeting of the society is held, or, if the rules do not provide for an annual general meeting, in the month of January, a list shall be filed with the Registrar of Joint-stock Companies" }

/-- Formation eligibility under s. 1 and s. 2: at least 7 subscribers to the memorandum and at
least 3 governing-body members certifying the copy of rules and regulations. -/
def socRegistrationEligible (founders certifyingGoverningMembers : Nat) : Bool :=
  decide (7 ≤ founders) && decide (3 ≤ certifyingGoverningMembers)

/-- Lawfulness of registration fee under s. 3: Rs. 50 or any smaller fee directed by the
Provincial Government. -/
def socRegistrationFeeLawful (feeRs : Nat) : Bool :=
  decide (feeRs ≤ 50)

/-- Timeliness of annual managing-body list filing under s. 4 when rules provide for an AGM:
on or before the 14th day succeeding the AGM day. -/
def socAnnualListTimely (agmDay filingDay : Nat) : Bool :=
  withinWindow agmDay filingDay 14

/-- **Societies formation thresholds, Rs. 50 fee ceiling, and 14-day AGM filing clock.** -/
theorem soc_formation_fee_and_annual_list (t : Nat) :
    socRegistrationEligible 6 3 = false ∧
    socRegistrationEligible 7 2 = false ∧
    socRegistrationEligible 7 3 = true ∧
    socRegistrationFeeLawful 50 = true ∧
    socRegistrationFeeLawful 51 = false ∧
    socAnnualListTimely t (t + 14) = true ∧
    socAnnualListTimely t (t + 15) = false := by
  have hb := withinWindow_boundary t 14
  exact ⟨rfl, rfl, rfl, rfl, rfl, hb.1, hb.2⟩

def socAlterationDissolutionText : StatutoryText :=
  { act := "Societies Registration Act, 1860 (XXI of 1860)"
    citation := "ss. 9, 12, and 13"
    pdfFile := socPdf
    pdfPage := 5
    verbatim := "(for the making of which the concurrent votes of three-fifths of the members present at such meeting shall be necessary) | but no such proposition shall be carried into effect unless such report shall have been delivered or sent by post to every member of the society ten days previous to the special meeting convened by the governing body for the consideration thereof, nor unless such proposition shall have been agreed to by the votes of three-fifths of the members delivered in person or by proxy, and confirmed by the votes of three-fifths of the members present at a second special meeting convened by the governing body at an interval of one month after the former meeting. | 13. Provision for dissolution of societies and adjustment of their affairs.-Any number not less than three-fifths of the members of any society may determine that it shall be dissolved" }

def socDissolutionSurplusMemberText : StatutoryText :=
  { act := "Societies Registration Act, 1860 (XXI of 1860)"
    citation := "ss. 13 provisos, 14, 15, and 17"
    pdfFile := socPdf
    pdfPage := 6
    verbatim := "Provided that no society shall be dissolved unless three-fifths of the members shall have expressed a wish for such dissolution by their votes delivered in person, or by proxy, at a general meeting convened for the purpose: | Provided that whenever any Government is a member of, or a contributor to, or otherwise interested in, any society registered under this Act, such society shall not be dissolved without the consent of the Government of the Province of registration. | shall not be paid to or distributed among the members of the said society or any of them, but shall be given to some other society, to be determined by the votes of not less than three-fifths of the members present personally or by proxy at the time of the dissolution | Provided, however, that this clause shall not apply to any society which shall have been founded or established by the contributions of shareholders in the nature of a Joint-stock Company. | no person shall be entitled to vote or to be counted as a member whose subscription at the time shall have been in arrear for a period exceeding three months. | unless an assent to its being so registered has been given by three-fifths of the members present personally, or by proxy, at some general meeting convened for that purpose by the governing body." }

/-- Member voting and counting eligibility under s. 15: disqualified iff subscription has been
in arrear for a period strictly exceeding 3 months (`3 < arrearMonths`). -/
def socMemberEligibleToVote (arrearMonths : Nat) : Bool :=
  decide (arrearMonths ≤ 3)

/-- Validity of alteration, extension, abridgment, or amalgamation under s. 12:
1. written/printed report delivered or sent to every member ten days previous to the first
   special meeting (`10 ≤ reportNoticeDays`);
2. agreed by ≥ 3/5 of members (in person or by proxy) at the first special meeting;
3. confirmed by ≥ 3/5 of members present at a second special meeting convened
   `"at an interval of one month after the former meeting"`.

**Interpretive flag (interval):** the text says `"an interval of one month"`; it does not say
"not less than one month". This definition takes the **literal** reading, `intervalMonths = 1`,
`intervalMonths` being the interval between the two meetings in whole months. On the alternative
**minimum** reading (one month is the least interval and a longer one also satisfies the
section) use `socAlterationValidMinimumInterval`. The readings agree at exactly one month, and
both reject a second meeting held sooner. -/
def socAlterationValid (reportNoticeDays firstVotes firstTotal
    secondVotes secondTotal intervalMonths : Nat) : Bool :=
  decide (10 ≤ reportNoticeDays) &&
    meetsThreeFifths firstVotes firstTotal &&
    meetsThreeFifths secondVotes secondTotal &&
    decide (intervalMonths = 1)

/-- Section 12 validity on the minimum reading of the interval (`1 ≤ intervalMonths`); see the
interpretive flag on `socAlterationValid`. -/
def socAlterationValidMinimumInterval (reportNoticeDays firstVotes firstTotal
    secondVotes secondTotal intervalMonths : Nat) : Bool :=
  decide (10 ≤ reportNoticeDays) &&
    meetsThreeFifths firstVotes firstTotal &&
    meetsThreeFifths secondVotes secondTotal &&
    decide (1 ≤ intervalMonths)

/-- **The two readings of the s. 12 interval:** whatever is valid on the literal reading is valid
on the minimum reading; both reject a confirming meeting held within the month; they part only
when the interval is longer than one month. -/
theorem soc_alteration_interval_readings (n fv ft sv st iv : Nat) :
    (socAlterationValid n fv ft sv st iv = true →
      socAlterationValidMinimumInterval n fv ft sv st iv = true) ∧
    socAlterationValid n fv ft sv st 0 = false ∧
    socAlterationValidMinimumInterval n fv ft sv st 0 = false ∧
    socAlterationValid 10 5 7 5 7 2 = false ∧
    socAlterationValidMinimumInterval 10 5 7 5 7 2 = true := by
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro h
    unfold socAlterationValid at h
    unfold socAlterationValidMinimumInterval
    have hiv : iv = 1 := of_decide_eq_true (z_and_right h)
    exact z_and_intro (z_and_left h) (decide_eq_true (Nat.le_of_eq hiv.symm))
  · unfold socAlterationValid
    exact z_and_false_right _
  · unfold socAlterationValidMinimumInterval
    exact z_and_false_right _

/-- Validity of society dissolution under s. 13: ≥ 3/5 of members voting in person or by proxy
at a general meeting convened for the purpose, PLUS consent of the Provincial Government of
registration whenever any Government is a member, contributor, or otherwise interested. -/
def socDissolutionValid (votes total : Nat)
    (anyGovernmentInterested provincialGovtConsent : Bool) : Bool :=
  meetsThreeFifths votes total &&
    (!anyGovernmentInterested || provincialGovtConsent)

/-- Whether surplus property upon dissolution may be distributed among members under s. 14:
forbidden unless the society was founded by shareholder contributions in the nature of a
Joint-stock Company; otherwise requires transfer to another society chosen by ≥ 3/5 of members
present (or by the principal Civil Court in default). -/
def socSurplusDistributableToMembers (jointStockNature : Bool) : Bool :=
  jointStockNature

def socSurplusTransferVoteValid (votes totalPresent : Nat) : Bool :=
  meetsThreeFifths votes totalPresent

/-- **Societies 3/5 supermajority, 10-day notice, 1-month confirmation, Government veto,
arrear disqualification (> 3 months), and Joint-stock surplus exception.** -/
theorem soc_supermajority_dissolution_and_arrears :
    socMemberEligibleToVote 3 = true ∧
    socMemberEligibleToVote 4 = false ∧
    meetsThreeFifths 2 5 = false ∧
    meetsThreeFifths 3 5 = true ∧
    meetsThreeFifths 4 7 = false ∧
    meetsThreeFifths 5 7 = true ∧
    socAlterationValid 9 5 7 5 7 1 = false ∧
    socAlterationValid 10 5 7 5 7 1 = true ∧
    socAlterationValid 10 5 7 4 7 1 = false ∧
    socAlterationValid 10 5 7 5 7 0 = false ∧
    socDissolutionValid 6 10 false false = true ∧
    socDissolutionValid 5 10 false false = false ∧
    socDissolutionValid 10 10 true false = false ∧
    socDissolutionValid 6 10 true true = true ∧
    socSurplusDistributableToMembers false = false ∧
    socSurplusDistributableToMembers true = true ∧
    socSurplusTransferVoteValid 3 5 = true := by
  decide +kernel

/-- **Provincial Government veto under s. 13 is absolute:** whenever any Government is a member,
contributor, or otherwise interested, even a unanimous vote cannot dissolve the society without
Provincial Government consent. -/
theorem soc_dissolution_govt_veto (votes total : Nat) :
    socDissolutionValid votes total true false = false := by
  unfold socDissolutionValid
  exact z_and_false_right _

/-- **Section 12 requires ≥ 10 days' prior report AND both three-fifths meetings:** short
notice (< 10 days) or zero-electorate meetings can never carry an alteration or amalgamation. -/
theorem soc_alteration_requires_10_day_notice {noticeDays : Nat} (hlt : noticeDays < 10)
    (v1 t1 v2 t2 iv : Nat) :
    socAlterationValid noticeDays v1 t1 v2 t2 iv = false := by
  unfold socAlterationValid
  rw [decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

def socFeesAndMadarisText : StatutoryText :=
  { act := "Societies Registration Act, 1860 (XXI of 1860)"
    citation := "ss. 19 and 21(1)(a)-(b) (inserted by Act XXXVIII of 2024; amended by Act XXXI of 2025)"
    pdfFile := socPdf
    pdfPage := 7
    verbatim := "19. Inspection of documents.-Any person may inspect all documents filed with the registrar under this Act on payment of a fee of one rupee for each inspection, and any person may require a copy or extract of any document or any part of any document, to be certified by the registrar, on payment of two annas for every hundred words of such copy or extract; | (a) the Deeni Madrasa in existence before the commencement of the Societies Registration (Amendment) Act, 2024, (XXXVIII of 2024), if not already registered, may get itself registered under this Act within six months from commencement of the Societies Registration (Amendment) Act, 2024 (XXXVIII of 2024); | (b) a Deeni Madrasa established after commencement of the Societies Registration (Amendment) Act, 2024, (XXXVIII of 2024), may get itself registered under this Act or otherwise, within one year of its establishment; and" }

def socMadarisExplanationText : StatutoryText :=
  { act := "Societies Registration Act, 1860 (XXI of 1860)"
    citation := "s. 21(1) Explanation and clause (c) (Act XXXVIII of 2024 & Act XXXI of 2025)"
    pdfFile := socPdf
    pdfPage := 8
    verbatim := "Explanation.-A Deeni Madrasa having more than one campus shall need only one registration. | (c) those Madaris and Wafaqs already registered or desirous to register themselves directly with Directorate General of Religious Education, Ministry of Federal Education and Professional Training, shall be reckoned to have been registered and shall be dealt with accordingly under the relevant dispensations." }

/-- Inspection fee (Re. 1) and certified-copy fee (2 annas per 100 words) under s. 19. -/
def socInspectionFeeRs : Nat := 1
def socCertifiedCopyAnnasPer100Words : Nat := 2

/-- Deeni Madrasa registration clock (in months) under s. 21(1): 6 months from commencement
of Act XXXVIII of 2024 for pre-existing Madaris; 12 months (1 year) from establishment for
newly established Madaris. -/
def socMadrasaRegTimely (existedBefore2024Act : Bool) (triggerMonth regMonth : Nat) : Bool :=
  withinWindow triggerMonth regMonth (if existedBefore2024Act then 6 else 12)

/-- Number of registrations required for a Deeni Madrasa with `campuses ≥ 1` campuses under
s. 21(1) Explanation: always 1 regardless of campus count. -/
def socMadrasaRegistrationsNeeded (campuses : Nat) : Nat :=
  if 0 < campuses then 1 else 0

/-- **Section 19 fees and s. 21 Deeni Madaris clocks & single-registration rule.** -/
theorem soc_fees_and_madaris_rules (t : Nat) :
    socInspectionFeeRs = 1 ∧
    socCertifiedCopyAnnasPer100Words = 2 ∧
    socMadrasaRegTimely true t (t + 6) = true ∧
    socMadrasaRegTimely true t (t + 7) = false ∧
    socMadrasaRegTimely false t (t + 12) = true ∧
    socMadrasaRegTimely false t (t + 13) = false ∧
    socMadrasaRegistrationsNeeded 1 = 1 ∧
    socMadrasaRegistrationsNeeded 5 = 1 := by
  have h6 := withinWindow_boundary t 6
  have h12 := withinWindow_boundary t 12
  exact ⟨rfl, rfl, h6.1, h6.2, h12.1, h12.2, rfl, rfl⟩

/-! ## 4. Special Marriage Act, 1872 (III of 1872) -/

def smConditionsText : StatutoryText :=
  { act := "Special Marriage Act, 1872 (III of 1872)"
    citation := "s. 2 (as amended by Act XXX of 1923)"
    pdfFile := smPdf
    pdfPage := 3
    verbatim := "Marriages may be celebrated under this Act between persons neither of whom professes the Christian or the Jewish, or the Hindu or the Muslim, or the Parsi or the Buddhist, or the Sikh or the Jaina religion, or between persons each of whom professes one or other of the following religions, that is to say, the Hindu, Buddhist, Sikh or Jaina religion upon the following conditions:__ | (1) neither party must, at the time of the marriage, have a husband or wife living: | (2) the man must have completed his age of eighteen years, and the woman her age of fourteen years, according to the Gregorian calendar: | (3) each party must, if he or she has not completed the age of twenty-one years, have obtained the consent of his or her father or guardian to the marriage: | 2nd Proviso.__ No law or custom as to consanguinity shall prevent them from marrying, unless a relationship can be traced between the parties through some common ancestor, who stands to each of them in a nearer relationship than that of great-great-grand-father or great-great-grand mother, or unless one of the parties is the lineal ancestor, or the brother or sister of some lineal ancestor, of the other." }

def smNoticeObjectionText : StatutoryText :=
  { act := "Special Marriage Act, 1872 (III of 1872)"
    citation := "ss. 4, 6, 7, and 9"
    pdfFile := smPdf
    pdfPage := 4
    verbatim := "The Registrar to whom such notice is given must be the Registrar of a district within which one at least of the parties to the marriage has resided for fourteen days before such notice is given. | 6. Objection to Marriage. Fourteen days after notice of an intended marriage has been given under section 4, such marriage may be solemnized, unless it has been previously objected to in the manner hereinafter mentioned. | 7. Procedure on receipt of objection. On receipt of such notice of objection the Registrar shall not proceed to solemnize the marriage until the lapse of fourteen days from the receipt of such objection, if there be a Court of competent jurisdiction open at the time, or, if there be no such Court open at the time, until the lapse of fourteen days from the opening of such Court. | If such certificate be lodged with the registrar within fourteen days from the receipt of notice of objection, if there be a Court of competent jurisdiction open at the time, or, if there be no such Court open at the time, within fourteen days of the opening of such Court, the marriage shall not be solemnized till the decision of such Court has been given" }

def smFineAndWitnessesText : StatutoryText :=
  { act := "Special Marriage Act, 1872 (III of 1872)"
    citation := "ss. 10, 11, 12, and 13 (body numbering)"
    pdfFile := smPdf
    pdfPage := 5
    verbatim := "10. Court may fine when objection not reasonable. Any Court in which any such suit as is referred to in section 7 is filed may, if it shall appear to it that the objection was not reasonable and bona fide, inflict a fine, not exceeding one thousand rupees, on the person objecting, and award it, or any part of it, to the parties to the intended marriage. | 11. Declaration by parties and witnesses. Before the marriage is solemnized, the parties and three witnesses shall, in the presence of the Registrar, sign a declaration in the form contained in the second schedule to this Act. If either party has not completed the age of twenty-one years, the declaration shall also be signed by his or her father or guardian, except in the case of a widow, and, in every case, it shall be countersigned by the Registrar. | 12. Marriage how to be solemnized. The marriage shall be solemnized in the presence of the Registrar and of the three witnesses who signed the declaration. | such certificate shall be signed by the parties to the marriage and the three witnesses." }

def smFirstScheduleNoticeText : StatutoryText :=
  { act := "Special Marriage Act, 1872 (III of 1872)"
    citation := "First Schedule (Notice of Marriage, see s. 4)"
    pdfFile := smPdf
    pdfPage := 7
    verbatim := "I hereby give you notice that a marriage under Act III of 1872 is intended to be had, within three calendar months from the date hereof, between me and the other party herein named and described" }

def smSecondScheduleConsentText : StatutoryText :=
  { act := "Special Marriage Act, 1872 (III of 1872)"
    citation := "Second Schedule (declarations by the bridegroom and the bride)"
    pdfFile := smPdf
    pdfPage := 8
    verbatim := "And when the bridegroom has not completed his age of twenty one years: | And when the bride has not completed her age of twenty one years, unless she is a widow:" }

def smThirdScheduleWitnessText : StatutoryText :=
  { act := "Special Marriage Act, 1872 (III of 1872)"
    citation := "Third Schedule (Registrar's certificate)"
    pdfFile := smPdf
    pdfPage := 9
    verbatim := "each of whom in my presence and in the presence of three credible witnesses, whose names are signed hereunder, made the declarations required by Act III of 1872" }

def smBigamyText : StatutoryText :=
  { act := "Special Marriage Act, 1872 (III of 1872)"
    citation := "ss. 15 and 16"
    pdfFile := smPdf
    pdfPage := 6
    verbatim := "15. Penalty on married person marrying again under Act. Every person who, being at the time married, procures a marriage of himself to be solemnized under this Act, shall be deemed to have committed an offence under section 494 or section 495 of the Pakistan Penal Code (XLV of 1860), as the case may be | and the marriage so solemnized is void. | 16. Punishment of bigamy. Every person married under this Act who, during the life time of his or her wife or husband, contracts any other marriage, shall be subject to the penalties provided in sections 494 and 495 of the Pakistan Penal Code (XLV of 1860) for the offence of marrying again during the lifetime of a husband or wife, whatever may be the religion which he or she professed at the time of such second marriage." }

/-- Religious classification relevant to s. 2 of the Special Marriage Act, 1872. -/
inductive SmReligionClass where
  | noneOfEightListed
  | hinduBuddhistSikhOrJaina
  | muslimChristianJewishOrParsi
  deriving DecidableEq, Repr

/-- Whether two parties fall within the religious scope of s. 2 (either neither professes any
of the eight listed religions, or each professes one of Hindu, Buddhist, Sikh, or Jaina). -/
def smReligionScopeEligible (r1 r2 : SmReligionClass) : Bool :=
  (r1 == .noneOfEightListed && r2 == .noneOfEightListed) ||
    (r1 == .hinduBuddhistSikhOrJaina && r2 == .hinduBuddhistSikhOrJaina)

/-- Substantive consent condition of s. 2(3): a party who `"has not completed the age of
twenty-one years"` must `"have obtained the consent of his or her father or guardian to the
marriage"`. Clause (3) contains no exception for a widow. -/
def smSec2ConsentRequired (ageYears : Nat) : Bool :=
  decide (ageYears < 21)

/-- Declaration co-signature rule of s. 11: where a party has not completed 21 years the
declaration `"shall also be signed by his or her father or guardian, except in the case of a
widow"`. The widow exception belongs to this signing formality (and to the bride's recital of
consent in the Second Schedule, `"unless she is a widow"`); it is not found in s. 2(3). -/
def smSec11CoSignatureRequired (ageYears : Nat) (isWidow : Bool) : Bool :=
  decide (ageYears < 21) && !isWidow

/-- Substantive religion, monogamy, age and consent eligibility under s. 2(1)-(3). The statutory
minimum ages in Act III of 1872 are 18 (man) and 14 (woman); provincial child-marriage restraint
statutes operate independently alongside this Act.

**Interpretive flag (widow under 21):** s. 11 and the Second Schedule excuse a widow under 21
from the father's or guardian's signature and from reciting his consent, which may suggest that
no such consent was expected in her case; but s. 2(3) itself is unqualified. This definition
follows the literal text of s. 2(3) and requires consent for every party under 21, widow or not.
Whether a widow under 21 is impliedly outside s. 2(3) is a question of construction that the
text does not settle and that is not decided here. -/
def smPartiesEligible (r1 r2 : SmReligionClass)
    (manAgeYears womanAgeYears : Nat)
    (eitherCurrentlyMarried : Bool)
    (manParentConsent womanParentConsent : Bool) : Bool :=
  smReligionScopeEligible r1 r2 &&
    !eitherCurrentlyMarried &&
    decide (18 ≤ manAgeYears) &&
    decide (14 ≤ womanAgeYears) &&
    (!smSec2ConsentRequired manAgeYears || manParentConsent) &&
    (!smSec2ConsentRequired womanAgeYears || womanParentConsent)

/-- Whether the s. 11 declaration carries every signature the section requires: the parties,
three witnesses, the father or guardian of each party under 21 other than a widow, and the
Registrar's countersignature (`"in every case"`). -/
def smDeclarationSignaturesComplete (partiesSigned : Bool) (witnessesSigned : Nat)
    (manAgeYears womanAgeYears : Nat) (womanIsWidow : Bool)
    (manFatherOrGuardianSigned womanFatherOrGuardianSigned registrarCountersigned : Bool) :
    Bool :=
  partiesSigned && decide (3 ≤ witnessesSigned) &&
    (!smSec11CoSignatureRequired manAgeYears false || manFatherOrGuardianSigned) &&
    (!smSec11CoSignatureRequired womanAgeYears womanIsWidow || womanFatherOrGuardianSigned) &&
    registrarCountersigned

/-- Section 15: a person who, `"being at the time married"`, procures a marriage of himself to be
solemnized under the Act is deemed to have committed an offence under s. 494 or s. 495 of the
Pakistan Penal Code, `"and the marriage so solemnized is void"`. (The Penal Code penalties are
not reproduced here; they are fixed by that Code, not by this Act.) -/
def smSec15OffenceAndMarriageVoid (marriedAtTimeOfSolemnization : Bool) : Bool :=
  marriedAtTimeOfSolemnization

/-- Section 16: a person married under the Act who, during the lifetime of his or her wife or
husband, contracts any other marriage is subject to the penalties of ss. 494 and 495 of the
Pakistan Penal Code, `"whatever may be the religion which he or she professed at the time of
such second marriage"`; the religion professed is accordingly not an input. -/
def smSec16BigamyPenaltiesApply (marriedUnderAct spouseLiving contractsOtherMarriage : Bool) :
    Bool :=
  marriedUnderAct && spouseLiving && contractsOtherMarriage

/-- Consanguinity prohibition under s. 2 2nd Proviso: barred only if one party is a lineal
ancestor or sibling of a lineal ancestor of the other, OR both trace to a common ancestor
strictly nearer than great-great-grandparent (generation distance ≤ 3 from each party, where
parent = 1, grandparent = 2, great-grandparent = 3, great-great-grandparent = 4). -/
def smConsanguinityBarred (isLinealOrSiblingOfLineal : Bool)
    (hasCommonAncestor : Bool) (genDistParty1 genDistParty2 : Nat) : Bool :=
  isLinealOrSiblingOfLineal ||
    (hasCommonAncestor && decide (genDistParty1 < 4) && decide (genDistParty2 < 4))

/-- Procedural clocks & witness gate under ss. 4, 6, 7, 9, 10, 11–13:
- district residence by at least one party: ≥ 14 days before notice (s. 4);
- notice-to-solemnization waiting period: ≥ 14 days (s. 6);
- objection waiting period & suit-certificate lodging clock: 14 days from objection receipt if
  Court is open, else 14 days from Court opening (ss. 7, 9);
- unreasonable-objection fine: discretionary, ≤ Rs. 1,000 (s. 10 — note PDF body numbering
  shifts relative to Contents, where s. 10 refers back to "section 7" and s. 13 appears twice);
- witnesses: three (ss. 11–13 say `"three witnesses"`; the word `"credible"` appears only in the
  Registrar's certificate form in the Third Schedule). -/
def smResidenceValid (party1ResDays party2ResDays : Nat) : Bool :=
  decide (14 ≤ party1ResDays) || decide (14 ≤ party2ResDays)

def smSolemnizationWaitMet (noticeDay solemnizationDay : Nat) : Bool :=
  afterElapsed noticeDay solemnizationDay 14

def smObjectionClockStart (objectionDay courtOpenDay : Nat) (courtOpenAtObjection : Bool) :
    Nat :=
  if courtOpenAtObjection then objectionDay else courtOpenDay

def smSuitCertificateTimely (objectionDay courtOpenDay lodgeDay : Nat)
    (courtOpenAtObjection : Bool) : Bool :=
  withinWindow (smObjectionClockStart objectionDay courtOpenDay courtOpenAtObjection) lodgeDay 14

/-- Lawfulness of a fine under s. 10. The power is discretionary (the Court `"may ... inflict a
fine, not exceeding one thousand rupees"`) and arises only `"if it shall appear to it that the
objection was not reasonable and bona fide"`; the Court may award the fine `"or any part of it"`
to the parties. Inflicting no fine is always lawful, so this is not modelled as a penal
`SentenceBand`. -/
def smObjectionFineLawful (objectionFoundNotReasonableAndBonaFide : Bool)
    (fineRs awardedToPartiesRs : Nat) : Bool :=
  (fineRs == 0 || objectionFoundNotReasonableAndBonaFide) &&
    decide (fineRs ≤ 1000) && decide (awardedToPartiesRs ≤ fineRs)

def smWitnessCountValid (witnesses : Nat) : Bool :=
  decide (3 ≤ witnesses)

def smNoticeValidWindowMonths : Nat := 3

/-- **Special Marriage Act eligibility boundaries:** ages 18/14, consent of father or guardian
for every party under 21 under s. 2(3) (a 19-year-old bride needs it whether or not she is a
widow, there being no widow input to s. 2(3)), the separate s. 11 co-signature rule with its
widow exception, religion scope, and the 2nd Proviso common-ancestor threshold (`< 4`
generations). -/
theorem sm_substantive_eligibility_boundaries :
    smPartiesEligible .hinduBuddhistSikhOrJaina .hinduBuddhistSikhOrJaina 18 14 false true true = true ∧
    smPartiesEligible .hinduBuddhistSikhOrJaina .hinduBuddhistSikhOrJaina 17 14 false true true = false ∧
    smPartiesEligible .hinduBuddhistSikhOrJaina .hinduBuddhistSikhOrJaina 18 13 false true true = false ∧
    smPartiesEligible .hinduBuddhistSikhOrJaina .hinduBuddhistSikhOrJaina 20 20 false false true = false ∧
    smPartiesEligible .hinduBuddhistSikhOrJaina .hinduBuddhistSikhOrJaina 21 21 false false false = true ∧
    smPartiesEligible .hinduBuddhistSikhOrJaina .hinduBuddhistSikhOrJaina 21 19 false false false = false ∧
    smPartiesEligible .hinduBuddhistSikhOrJaina .hinduBuddhistSikhOrJaina 21 19 false false true = true ∧
    smPartiesEligible .muslimChristianJewishOrParsi .hinduBuddhistSikhOrJaina 25 25 false false false = false ∧
    smPartiesEligible .noneOfEightListed .noneOfEightListed 25 25 true false false = false ∧
    smSec2ConsentRequired 20 = true ∧
    smSec2ConsentRequired 21 = false ∧
    smSec11CoSignatureRequired 19 false = true ∧
    smSec11CoSignatureRequired 19 true = false ∧
    smSec11CoSignatureRequired 21 false = false ∧
    smDeclarationSignaturesComplete true 3 25 19 true false false true = true ∧
    smDeclarationSignaturesComplete true 3 25 19 false false false true = false ∧
    smDeclarationSignaturesComplete true 3 25 19 false false true true = true ∧
    smDeclarationSignaturesComplete true 3 20 25 false false false true = false ∧
    smDeclarationSignaturesComplete true 2 25 25 false false false true = false ∧
    smDeclarationSignaturesComplete true 3 25 25 false false false false = false ∧
    smConsanguinityBarred false true 3 3 = true ∧
    smConsanguinityBarred false true 4 3 = false ∧
    smConsanguinityBarred true false 10 10 = true := by
  decide +kernel

/-- **Bigamy provisions (ss. 15-16) and their fit with s. 2(1):** a marriage procured by a person
already married is an offence and void, and such a party is in any case ineligible under
s. 2(1); the s. 16 penalties need all three of a marriage under the Act, a living spouse, and a
further marriage. -/
theorem sm_bigamy_rules (r1 r2 : SmReligionClass) (mAge wAge : Nat) (mCons wCons : Bool) :
    smSec15OffenceAndMarriageVoid true = true ∧
    smSec15OffenceAndMarriageVoid false = false ∧
    smPartiesEligible r1 r2 mAge wAge (smSec15OffenceAndMarriageVoid true) mCons wCons = false ∧
    smSec16BigamyPenaltiesApply true true true = true ∧
    smSec16BigamyPenaltiesApply false true true = false ∧
    smSec16BigamyPenaltiesApply true false true = false ∧
    smSec16BigamyPenaltiesApply true true false = false := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  unfold smPartiesEligible smSec15OffenceAndMarriageVoid
  rw [show (!true) = false from rfl, z_and_false_right]; rfl

/-- **Special Marriage Act 14-day procedural clocks, closed-court deferral, discretionary s. 10
fine (nil always lawful; at most Rs. 1,000 and only on an objection found not reasonable and bona
fide; award to the parties not exceeding the fine), 3-month notice window, and 3-witness
requirement.** -/
theorem sm_clocks_fine_and_witnesses (t : Nat) :
    smResidenceValid 13 13 = false ∧
    smResidenceValid 14 0 = true ∧
    smSolemnizationWaitMet t (t + 14) = true ∧
    smSolemnizationWaitMet t (t + 13) = false ∧
    smSuitCertificateTimely t (t + 20) (t + 14) true = true ∧
    smSuitCertificateTimely t (t + 20) (t + 15) true = false ∧
    smSuitCertificateTimely t (t + 20) (t + 34) false = true ∧
    smSuitCertificateTimely t (t + 20) (t + 35) false = false ∧
    smObjectionFineLawful true 0 0 = true ∧
    smObjectionFineLawful false 0 0 = true ∧
    smObjectionFineLawful true 1000 1000 = true ∧
    smObjectionFineLawful true 1001 0 = false ∧
    smObjectionFineLawful false 500 0 = false ∧
    smObjectionFineLawful true 500 501 = false ∧
    smWitnessCountValid 2 = false ∧
    smWitnessCountValid 3 = true ∧
    smNoticeValidWindowMonths = 3 := by
  have hw := afterElapsed_boundary t 14
  have h14 := withinWindow_boundary t 14
  have hopen := withinWindow_boundary (t + 20) 14
  refine ⟨rfl, rfl, hw.1, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hlt : t + 13 < t + 14 := Nat.add_lt_add_left (by decide : 13 < 14) t
    exact decide_eq_false (Nat.not_le_of_gt hlt)
  · unfold smSuitCertificateTimely smObjectionClockStart; exact h14.1
  · unfold smSuitCertificateTimely smObjectionClockStart; exact h14.2
  · unfold smSuitCertificateTimely smObjectionClockStart
    change withinWindow (t + 20) (t + 34) 14 = true
    have heq : t + 34 = (t + 20) + 14 := by rw [Nat.add_assoc]
    rw [heq]; exact hopen.1
  · unfold smSuitCertificateTimely smObjectionClockStart
    change withinWindow (t + 20) (t + 35) 14 = false
    have heq : t + 35 = (t + 20) + 14 + 1 := by rw [Nat.add_assoc, Nat.add_assoc]
    rw [heq]; exact hopen.2

/-- **Monogamy, minimum age, and consent invariants (ss. 2 & 11):**
(1) a currently married person is never eligible; (2) a man under 18 or woman under 14 is never
eligible even with consent; (3) under the literal text of s. 2(3) a woman under 21 without her
father's or guardian's consent is never eligible (the definition has no widow input); and (4) the
s. 11 co-signature is never required in the case of a widow. -/
theorem sm_core_invariants (r1 r2 : SmReligionClass) (mAge wAge : Nat)
    (mCons wCons : Bool) :
    smPartiesEligible r1 r2 mAge wAge true mCons wCons = false ∧
    (mAge < 18 → smPartiesEligible r1 r2 mAge wAge false mCons wCons = false) ∧
    (wAge < 14 → smPartiesEligible r1 r2 mAge wAge false mCons wCons = false) ∧
    (wAge < 21 → smPartiesEligible r1 r2 mAge wAge false mCons false = false) ∧
    smSec11CoSignatureRequired wAge true = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold smPartiesEligible
    rw [show (!true) = false from rfl, z_and_false_right]; rfl
  · intro hm
    unfold smPartiesEligible
    rw [decide_eq_false (Nat.not_le_of_gt hm), z_and_false_right]; rfl
  · intro hw
    unfold smPartiesEligible
    rw [decide_eq_false (Nat.not_le_of_gt hw), z_and_false_right]; rfl
  · intro hw
    unfold smPartiesEligible smSec2ConsentRequired
    rw [decide_eq_true hw]
    exact z_and_false_right _
  · unfold smSec11CoSignatureRequired
    exact z_and_false_right _

/-! ## 5. Naturalization Act, 1926 (VII of 1926) -/

def natMinorDefinitionText : StatutoryText :=
  { act := "Naturalization Act, 1926 (VII of 1926)"
    citation := "s. 2(c) (overriding the Majority Act, 1875)"
    pdfFile := natPdf
    pdfPage := 2
    verbatim := "(c) “minor” means, notwithstanding anything in the Majority Act, 1875 (IX of 1875), any person who has not completed his age of twenty-one years." }

def natResidencyQualificationText : StatutoryText :=
  { act := "Naturalization Act, 1926 (VII of 1926)"
    citation := "s. 3(1)(a), (c), (f) and proviso"
    pdfFile := natPdf
    pdfPage := 3
    verbatim := "(a) that he is not a minor; | (c) that he has resided in Pakistan throughout the period of twelve months immediately preceding the date of the application, and has, during the seven years immediately preceding the said period of twelve months, resided in Pakistan for a period amounting in the aggregate to not less than four years; | (f) that he intends, if the application is granted, to reside in Pakistan or to enter or continue in the service of the State in Pakistan: | Provided that nothing in clause (c) or clause (f) shall apply in the case of a woman who was a citizen of Pakistan previously to her marriage to a person not a citizen of Pakistan and whose husband has died or whose marriage has been dissolved." }

/-- Statutory age of majority under s. 2(c) of Act VII of 1926 (notwithstanding Majority Act,
1875): 21 completed years. -/
def natIsAdult (ageYears : Nat) : Bool :=
  decide (21 ≤ ageYears)

/-- Exact residency condition under s. 3(1)(c), measured in months:
1. resided in Pakistan throughout the 12 months immediately preceding application
   (`lastYearMonths = 12`); AND
2. during the 7 years (84 months) immediately preceding those 12 months, resided in Pakistan
   for at least 4 years (`48 ≤ priorSevenYearMonths ≤ 84`). -/
def natResidencyMet (lastYearMonths priorSevenYearMonths : Nat) : Bool :=
  decide (lastYearMonths = 12) &&
    decide (48 ≤ priorSevenYearMonths) &&
    decide (priorSevenYearMonths ≤ 84)

/-- Full qualification under s. 3(1) (incorporating the former-citizen woman proviso waiving
clauses (c) and (f) while retaining clauses (a), (b), (d), and (e)). -/
def natQualified (ageYears lastYearMonths priorSevenYearMonths : Nat)
    (eligibleNationality goodCharacter adequateLanguage intendsResideOrServe
      formerCitizenWomanWidowedOrDivorced : Bool) : Bool :=
  natIsAdult ageYears &&
    eligibleNationality &&
    goodCharacter &&
    adequateLanguage &&
    (formerCitizenWomanWidowedOrDivorced ||
      (natResidencyMet lastYearMonths priorSevenYearMonths && intendsResideOrServe))

/-- **Naturalization age (21), strict 12 + ≥ 48 month residency, and former-citizen proviso:**
proves that `5` years (60 months) in the prior 7 years with only 11 months in the final year
still FAILS s. 3(1)(c), and that the former-citizen woman proviso waives (c) and (f) without
waiving majority (21) or good character. -/
theorem nat_age_residency_and_proviso :
    natIsAdult 20 = false ∧
    natIsAdult 21 = true ∧
    natResidencyMet 12 48 = true ∧
    natResidencyMet 12 47 = false ∧
    natResidencyMet 11 60 = false ∧
    natResidencyMet 12 85 = false ∧
    natQualified 21 0 0 true true true false true = true ∧
    natQualified 20 0 0 true true true false true = false ∧
    natQualified 21 0 0 true false true false true = false := by
  decide +kernel

/-- **Every residency-qualified applicant has at least 5 years (60 months) aggregate residence
within the 8-year window (`12 + 48 = 60`).** -/
theorem nat_residency_implies_five_years {lastMo priorMo : Nat}
    (h : natResidencyMet lastMo priorMo = true) :
    60 ≤ lastMo + priorMo := by
  unfold natResidencyMet at h
  have h12 : lastMo = 12 := of_decide_eq_true (z_and_left (z_and_left h))
  have h48 : 48 ≤ priorMo := of_decide_eq_true (z_and_right (z_and_left h))
  rw [h12]
  exact Nat.add_le_add_left h48 12

/-- **Minors (< 21) are unconditionally ineligible under s. 3(1)(a),** even when the
former-citizen woman proviso waives clauses (c) and (f). -/
theorem nat_minor_always_ineligible {age : Nat} (hlt : age < 21)
    (l p : Nat) (n gc lang ir w : Bool) :
    natQualified age l p n gc lang ir w = false := by
  unfold natQualified natIsAdult
  rw [decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

def natOathText : StatutoryText :=
  { act := "Naturalization Act, 1926 (VII of 1926)"
    citation := "s. 6 (oath of allegiance clock; amended by Act XVI of 2025)"
    pdfFile := natPdf
    pdfPage := 4
    verbatim := "Every person to whom a certificate of naturalization has been granted shall, within thirty days, from the date of the grant thereof, take and subscribe the following oath, namely:" }

def natOathProvisoAndEffectText : StatutoryText :=
  { act := "Naturalization Act, 1926 (VII of 1926)"
    citation := "s. 6 proviso, s. 7(1), and s. 8(1)"
    pdfFile := natPdf
    pdfPage := 5
    verbatim := "Provided that the Secretary of the administrative division may extend the time allowed under this section in any case in which he is satisfied that failure to take and subscribe the oath within that time was due to sufficient cause. | No certificate of naturalisation shall have effect until the person to whom it is granted has taken and subscribed the oath prescribed by section 6 | if within one year, or such longer period as the Secretary of the administrative division may in special circumstances allow, from the date of the taking and subscribing of such oath by her husband, she makes to the Secretary of the administrative division a declaration that she desires to be deemed to be a citizen of Pakistan | 8. Revocation of certificate.___(1) Where the Secretary of the administrative division is satisfied that a certificate of naturalization granted under this Act | was obtained by false representation or fraud or by concealment of material circumstances, or that the person to whom the certificate has been granted has shown himself by act or speech to be disaffected or disloyal to Pakistan, the Secretary of the administrative division shall, by order in writing, revoke the certificate." }

def natWifeDomicileOathText : StatutoryText :=
  { act := "Naturalization Act, 1926 (VII of 1926)"
    citation := "s. 7(1) (wife: certificate of domicile and oath) and s. 7(2)"
    pdfFile := natPdf
    pdfPage := 5
    verbatim := "and if she is an alien as defined in the Pakistan Citizenship Act, 1951, obtains a certificate of domicile under that Act, and takes and subscribes the oath prescribed by section 6 of this Act. | a declaration as provided in sub-section (1) and, if necessary, upon obtaining the certificate of domicile and making and subscribing the oath as further provided in that sub-section" }

/-- Timeliness of oath of allegiance under s. 6: within 30 days of grant, or within any
extension granted by the Secretary of the administrative division for sufficient cause. -/
def natOathTimely (grantDay oathDay : Nat) (extendedLimitDays : Option Nat) : Bool :=
  match extendedLimitDays with
  | none       => withinWindow grantDay oathDay 30
  | some limit => withinWindow grantDay oathDay (max 30 limit)

/-- Whether a certificate of naturalization has taken legal effect under s. 7(1): never before
the oath of allegiance is taken and subscribed. -/
def natCertificateEffective (certificateGranted oathTaken : Bool) : Bool :=
  certificateGranted && oathTaken

/-- Wife's declaration window under s. 7(1): `"within one year, or such longer period as the
Secretary of the administrative division may in special circumstances allow"`, from the date of
her husband's oath. `specialCircumstancesExtendedMonths = some n` records an allowed longer
period of `n` months from that date (the power is to allow a *longer* period, so it never
shortens the year). Month arguments are whole-month counters. -/
def natWifeDeclarationTimely (husbandOathMonth declMonth : Nat)
    (specialCircumstancesExtendedMonths : Option Nat) : Bool :=
  match specialCircumstancesExtendedMonths with
  | none     => withinWindow husbandOathMonth declMonth 12
  | some ext => withinWindow husbandOathMonth declMonth (max 12 ext)

/-- Whether a wife who is not already a citizen is deemed a citizen under s. 7(1): her husband's
certificate must have taken effect by his oath, she must make her declaration in time, `"and if
she is an alien as defined in the Pakistan Citizenship Act, 1951, obtains a certificate of
domicile under that Act, and takes and subscribes the oath prescribed by section 6"`.

**Interpretive flag:** the certificate of domicile and the oath are both read as required only of
a wife who is an alien within the 1951 Act, in line with s. 7(2), which requires them `"if
necessary"`. On the other possible reading the oath would be required of every wife. -/
def natWifeDeemedCitizen (husbandCertificateEffective declarationTimely
    alienUnderCitizenshipAct1951 obtainedDomicileCertificate tookSection6Oath : Bool) : Bool :=
  husbandCertificateEffective && declarationTimely &&
    (!alienUnderCitizenshipAct1951 || (obtainedDomicileCertificate && tookSection6Oath))

/-- **Oath 30-day clock, sufficient-cause extension, no-effect-before-oath gate, wife's 1-year
declaration clock with special-circumstances extension, and the alien wife's certificate of
domicile and oath.** -/
theorem nat_oath_effect_and_wife_clock (t : Nat) :
    natOathTimely t (t + 30) none = true ∧
    natOathTimely t (t + 31) none = false ∧
    natOathTimely t (t + 45) (some 45) = true ∧
    natCertificateEffective true false = false ∧
    natCertificateEffective true true = true ∧
    natWifeDeclarationTimely t (t + 12) none = true ∧
    natWifeDeclarationTimely t (t + 13) none = false ∧
    natWifeDeclarationTimely t (t + 18) (some 18) = true ∧
    natWifeDeclarationTimely t (t + 12) (some 6) = true ∧
    natWifeDeemedCitizen true true false false false = true ∧
    natWifeDeemedCitizen true true true true true = true ∧
    natWifeDeemedCitizen true true true true false = false ∧
    natWifeDeemedCitizen true true true false true = false ∧
    natWifeDeemedCitizen true false false true true = false ∧
    natWifeDeemedCitizen false true false true true = false := by
  have h30 := withinWindow_boundary t 30
  have h45 := (withinWindow_boundary t 45).1
  have h12 := withinWindow_boundary t 12
  have h18 := (withinWindow_boundary t 18).1
  refine ⟨h30.1, h30.2, ?_, rfl, rfl, h12.1, h12.2, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · unfold natOathTimely
    change withinWindow t (t + 45) 45 = true
    exact h45
  · unfold natWifeDeclarationTimely
    change withinWindow t (t + 18) 18 = true
    exact h18
  · unfold natWifeDeclarationTimely
    change withinWindow t (t + 12) 12 = true
    exact h12.1

def natRevocationText : StatutoryText :=
  { act := "Naturalization Act, 1926 (VII of 1926)"
    citation := "s. 8(2)(b), (d), (4), and (6) (amended by Act XVI of 2025)"
    pdfFile := natPdf
    pdfPage := 6
    verbatim := "(b) has, within five years of the date of the grant of the certificate, been sentenced by any Court in Pakistan | to imprisonment for a term of not less than twelve months, or to pay a fine of not less than one thousand rupees; or | (d) has since the grant of the certificate been, for a period of not less than seven years, ordinarily resident out of Pakistan otherwise than as a representative of a citizen of Pakistan, or of a Pakistan firm or company or a Pakistan institution, or in the service of a Government in Pakistan or in the armed forces of Pakistan, and has not maintained substantial connection with Pakistan; or | in any case to which sub-section (1) or clause (a), clause (c) or clause (e) of sub-section (2) applies, the Secretary of the administrative division shall by notice given to or sent by post to the last known address of, the holder of the certificate, give him an opportunity of claiming that the case be referred for such inquiry | and any person who, without reasonable cause the burden of proving which shall lie upon him, fails to give up his certificate within one month from the aforesaid date, shall be punishable with fine, which may extend to one thousand rupees." }

def natAlienageText : StatutoryText :=
  { act := "Naturalization Act, 1926 (VII of 1926)"
    citation := "s. 10(1)(a)-(b)"
    pdfFile := natPdf
    pdfPage := 7
    verbatim := "(a) within one year of his attaining majority, by any child who has acquired any of the rights, privileges or capacities of naturalization under sub-section (2) of section 5; or sub-section (2) of section 7; or | (b) within six months from the date of the revocation of a certificate under section 8, or of the death of, or of the dissolution of her marriage with, the holder of any such certificate" }

/-- Revocation grounds under s. 8(1) and s. 8(2)(a)-(e). -/
inductive NatRevocationGround where
  | fraudOrDisloyalty_s8_1
  | enemyWarTrade_s8_2_a
  | criminalSentence_s8_2_b
  | badCharacterAtGrant_s8_2_c
  | foreignResidence7Yr_s8_2_d
  | enemyStateSubject_s8_2_e
  deriving DecidableEq, Repr

/-- Whether the s. 8(2)(b) criminal-sentence ground is met (with the public-good finding):
sentenced by a Court in Pakistan `"within five years of the date of the grant of the
certificate"` to imprisonment for not less than twelve months or to a fine of not less than one
thousand rupees, and continuance of the certificate not conducive to the public good.

The five years are tested on calendar dates (`Date.withinYearsOf`): the sentence must be passed
on or after the date of grant and not later than its fifth anniversary, so a sentence passed five
years and some months after the grant is outside the clause. `sentenceMonths` is the number of
*completed* months in the term imposed, which is exact for a `"not less than twelve months"`
test. -/
def natRevocableCriminalSentence (grantDate sentenceDate : Date) (sentenceMonths fineRs : Nat)
    (notConduciveToPublicGood : Bool) : Bool :=
  Date.withinYearsOf grantDate sentenceDate 5 &&
    (decide (12 ≤ sentenceMonths) || decide (1000 ≤ fineRs)) &&
    notConduciveToPublicGood

/-- Whether s. 8(2)(d) foreign-residence threshold is met: ≥ 7 years (`yearsAbroad` counted in
*completed* years, exact for a `"not less than seven years"` test) ordinarily resident out of
Pakistan, not in excepted service/representation, not maintaining substantial connection, and
continuance not conducive to the public good. -/
def natRevocableForeignResidence (yearsAbroad : Nat)
    (inExceptedServiceOrRep maintainedSubstantialConnection
      notConduciveToPublicGood : Bool) : Bool :=
  decide (7 ≤ yearsAbroad) && !inExceptedServiceOrRep &&
    !maintainedSubstantialConnection && notConduciveToPublicGood

/-- Whether the Secretary MUST give notice offering reference to an inquiry under s. 8(4):
mandatory for s. 8(1) and s. 8(2)(a), (c), (e); discretionary for s. 8(2)(b) and (d). -/
def natMandatoryInquiryNotice : NatRevocationGround → Bool
  | .fraudOrDisloyalty_s8_1    => true
  | .enemyWarTrade_s8_2_a      => true
  | .badCharacterAtGrant_s8_2_c => true
  | .enemyStateSubject_s8_2_e  => true
  | .criminalSentence_s8_2_b   => false
  | .foreignResidence7Yr_s8_2_d => false

/-- Surrender clock under s. 8(6): the certificate is to be given up within one month from the
date from which the revocation is directed to have effect (whole-month counters). -/
def natSurrenderTimely (revocationMonth surrenderMonth : Nat) : Bool :=
  withinWindow revocationMonth surrenderMonth 1

/-- Whether the s. 8(6) offence is made out: failure to give up the certificate within the month
`"without reasonable cause the burden of proving which shall lie upon him"`. A holder who proves
reasonable cause commits no offence; the fine band below (≤ Rs. 1,000) applies only where the
offence is made out. -/
def natSurrenderDefaultPunishable (surrenderedWithinOneMonth reasonableCauseProved : Bool) :
    Bool :=
  !surrenderedWithinOneMonth && !reasonableCauseProved

def natSurrenderDefaultFineBand : SentenceBand :=
  { maxTermMonths := 0, minFineRs := 1, maxFineRs := some 1000,
    mode := .fineOnly }

/-- Declarations of alienage under s. 10(1): child within 12 months of attaining majority
(age 21); wife within 6 months of revocation, husband's death, or dissolution of marriage. -/
def natChildAlienageTimely (majorityMonth declMonth : Nat) : Bool :=
  withinWindow majorityMonth declMonth 12

def natWifeAlienageTimely (eventMonth declMonth : Nat) : Bool :=
  withinWindow eventMonth declMonth 6

/-- **Naturalization revocation thresholds, inquiry partition, surrender offence and fine, and
alienage clocks.** A sentence on the fifth anniversary of the grant is within s. 8(2)(b); one
passed the next day, or five years and ten months after the grant, or before the grant, is not. -/
theorem nat_revocation_surrender_and_alienage (t : Nat) :
    natRevocableCriminalSentence ⟨2020, 1, 15⟩ ⟨2025, 1, 15⟩ 12 0 true = true ∧
    natRevocableCriminalSentence ⟨2020, 1, 15⟩ ⟨2025, 1, 15⟩ 11 999 true = false ∧
    natRevocableCriminalSentence ⟨2020, 1, 15⟩ ⟨2025, 1, 15⟩ 0 1000 true = true ∧
    natRevocableCriminalSentence ⟨2020, 1, 15⟩ ⟨2025, 1, 16⟩ 24 5000 true = false ∧
    natRevocableCriminalSentence ⟨2020, 1, 15⟩ ⟨2025, 12, 1⟩ 24 5000 true = false ∧
    natRevocableCriminalSentence ⟨2020, 1, 15⟩ ⟨2019, 12, 31⟩ 24 5000 true = false ∧
    natRevocableCriminalSentence ⟨2020, 1, 15⟩ ⟨2025, 1, 15⟩ 12 0 false = false ∧
    natRevocableForeignResidence 7 false false true = true ∧
    natRevocableForeignResidence 6 false false true = false ∧
    natRevocableForeignResidence 10 true false true = false ∧
    natRevocableForeignResidence 10 false true true = false ∧
    natMandatoryInquiryNotice .fraudOrDisloyalty_s8_1 = true ∧
    natMandatoryInquiryNotice .criminalSentence_s8_2_b = false ∧
    natMandatoryInquiryNotice .foreignResidence7Yr_s8_2_d = false ∧
    natSurrenderTimely t (t + 1) = true ∧
    natSurrenderTimely t (t + 2) = false ∧
    natSurrenderDefaultPunishable false false = true ∧
    natSurrenderDefaultPunishable false true = false ∧
    natSurrenderDefaultPunishable true false = false ∧
    lawfulSentence natSurrenderDefaultFineBand 0 0 1000 = true ∧
    lawfulSentence natSurrenderDefaultFineBand 0 0 1001 = false ∧
    natChildAlienageTimely t (t + 12) = true ∧
    natChildAlienageTimely t (t + 13) = false ∧
    natWifeAlienageTimely t (t + 6) = true ∧
    natWifeAlienageTimely t (t + 7) = false := by
  have h1 := withinWindow_boundary t 1
  have h12 := withinWindow_boundary t 12
  have h6 := withinWindow_boundary t 6
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         h1.1, h1.2, rfl, rfl, rfl, rfl, rfl, h12.1, h12.2, h6.1, h6.2⟩

/-! ## 6. Official Trustees Act, 1913 (II of 1913) -/

def otQualificationAndProhibitionsText : StatutoryText :=
  { act := "Official Trustees Act, 1913 (II of 1913)"
    citation := "ss. 4(2) and 7(4)-(5)"
    pdfFile := otPdf
    pdfPage := 4
    verbatim := "(2) No person shall be appointed to the office of Official Trustee who is not an advocate practising in a High Court or a person already in the service of the State. | (4) The Official Trustee shall not accept any trust under any composition or scheme of arrangement for the benefit of creditors, nor of any estate known or believed by him to be insolvent. | (5) The Official Trustee shall not, save as provided by any rules made under this Act, accept any trust for a religious purpose or any trust which involves the management or carrying on of any business." }

def otSoleTrusteeAndConsentText : StatutoryText :=
  { act := "Official Trustees Act, 1913 (II of 1913)"
    citation := "ss. 7(6)-(7) and 8(1) proviso"
    pdfFile := otPdf
    pdfPage := 5
    verbatim := "(6) The Official Trustee shall not administer the estate of a deceased person, unless he is expressly appointed sole executor of, and sole trustee under, the will of such person. | (7) The Official Trustee shall always be sole trustee, and it shall not be lawful to appoint the Official Trustee to be trustee along with any other person. | Provided that the consent of the Official Trustee shall be recited in the said instrument and that such instrument shall be duly executed by the Official Trustee." }

/-- Qualification for appointment as Official Trustee under s. 4(2). -/
def otAppointmentQualified (highCourtAdvocate inServiceOfState : Bool) : Bool :=
  highCourtAdvocate || inServiceOfState

/-- Lawfulness of accepting a trust under s. 7(4)-(7):
- never a creditor composition/arrangement or insolvent estate (s. 7(4));
- religious or business trust only if permitted by rules made under the Act (s. 7(5));
- deceased estate only if expressly appointed BOTH sole executor AND sole trustee (s. 7(6));
- strictly zero co-trustees (always sole trustee, s. 7(7)). -/
def otTrustAcceptanceLawful (coTrustees : Nat)
    (creditorArrangementOrInsolvent religiousOrBusiness rulesPermitReligiousOrBusiness
      deceasedEstate soleExecutorAndSoleTrustee : Bool) : Bool :=
  decide (coTrustees = 0) &&
    !creditorArrangementOrInsolvent &&
    (!religiousOrBusiness || rulesPermitReligiousOrBusiness) &&
    (!deceasedEstate || soleExecutorAndSoleTrustee)

/-- Formal validity of voluntary/will/private-trustee/infant-legacy transfer instrument under
ss. 8(1), 9, 11(1), and 12(1) provisos: consent recited in the instrument AND duly executed by
the Official Trustee. -/
def otInstrumentExecutionValid (consentRecited executedByOfficialTrustee : Bool) : Bool :=
  consentRecited && executedByOfficialTrustee

/-- **Official Trustee qualification, sole-trustee rule, and prohibited trusts.** -/
theorem ot_qualification_and_trust_restrictions :
    otAppointmentQualified false false = false ∧
    otAppointmentQualified true false = true ∧
    otAppointmentQualified false true = true ∧
    otTrustAcceptanceLawful 0 false false false false false = true ∧
    otTrustAcceptanceLawful 1 false false false false false = false ∧
    otTrustAcceptanceLawful 0 true false false false false = false ∧
    otTrustAcceptanceLawful 0 false true false false false = false ∧
    otTrustAcceptanceLawful 0 false true true false false = true ∧
    otTrustAcceptanceLawful 0 false false false true false = false ∧
    otTrustAcceptanceLawful 0 false false false true true = true ∧
    otInstrumentExecutionValid true false = false ∧
    otInstrumentExecutionValid false true = false ∧
    otInstrumentExecutionValid true true = true := by
  decide +kernel

/-- **Strict sole-trustee bar (s. 7(7)):** any positive co-trustee count renders appointment
unlawful regardless of every other circumstance. -/
theorem ot_forbids_any_cotrustee {c : Nat} (hc : 0 < c) (a b r d e : Bool) :
    otTrustAcceptanceLawful c a b r d e = false := by
  unfold otTrustAcceptanceLawful
  rw [decide_eq_false (Nat.ne_of_gt hc)]
  rfl

def otLiabilityText : StatutoryText :=
  { act := "Official Trustees Act, 1913 (II of 1913)"
    citation := "s. 15(1)"
    pdfFile := otPdf
    pdfPage := 6
    verbatim := "The revenues of the Government | shall be liable to make good all sums required to discharge any liability which the Official Trustee, if he were a private trustee, would be personally liable to discharge, except when the liability is one to which neither the Official Trustee nor any of his officers has in any way contributed or which neither he nor any of his officers could by the exercise of reasonable diligence have averted" }

def otFeesAndAuditText : StatutoryText :=
  { act := "Official Trustees Act, 1913 (II of 1913)"
    citation := "ss. 17(1) proviso and 19(1)"
    pdfFile := otPdf
    pdfPage := 7
    verbatim := "Provided that in the case of a trust accepted by the Official Trustee before the commencement of this Act the fees prescribed under this section shall not exceed the fees leviable in respect of such trust under the Official Trustees Act, 1864 | (1) The accounts of the Official Trustee shall be audited at least once annually and at any other time if the Government so direct by the prescribed person and in the prescribed manner." }

def otInspectionAndTransferText : StatutoryText :=
  { act := "Official Trustees Act, 1913 (II of 1913)"
    citation := "ss. 22 and 23"
    pdfFile := otPdf
    pdfPage := 8
    verbatim := "Every beneficiary under a trust which is being administered by the Official Trustee shall, subject to such conditions and restrictions as may be prescribed, be entitled, at all reasonable times, to inspect the accounts of such trust, and the report and certificate of the auditor and, on payment of the prescribed fee, to be furnished with copies thereof or extracts therefrom | 23. Transfer to Government of accumulations in the hands of Official Trustee. When any moneys payable to a beneficiary under a trust have been in the hands of any Official Trustee for a period of twelve years or upwards whether before or after the commencement of this Act in consequence of the Official Trustee having been unable to trace the person entitled to receive the same, such moneys shall be transferred in the prescribed manner to the account and credit of the Government | Provided that no such moneys shall be so transferred if any suit or proceeding is pending in respect thereof in any Court." }

def otClaimRecoveryText : StatutoryText :=
  { act := "Official Trustees Act, 1913 (II of 1913)"
    citation := "s. 24(1)-(2)"
    pdfFile := otPdf
    pdfPage := 9
    verbatim := "If any claim is made to any moneys so transferred and such claim is established to the satisfaction of the prescribed authority, the Government | shall pay to the claimant the amount in respect of which the claim is established. | (2) If such claim is not established to the satisfaction of the prescribed authority, the claimant may, without prejudice to his right to take any other proceedings for the recovery of such moneys, apply by petition to the High Court against the Government and, after taking such evidence as it thinks fit, such Court shall make such order on the petition in regard to the payment of such moneys as it thinks fit, and such order shall be binding on all parties to the proceedings:" }

/-- Whether the revenues of the Government are liable under s. 15(1). They must make good a
liability which the Official Trustee would be personally liable to discharge if he were a
private trustee, `"except when the liability is one to which neither the Official Trustee nor
any of his officers has in any way contributed or which neither he nor any of his officers could
by the exercise of reasonable diligence have averted"`. The exception has two alternative limbs
(no contribution by the office, or not avertable by reasonable diligence), so the revenues are
liable only where a private trustee would be liable **and** the office contributed to the
liability **and** it could have been averted by reasonable diligence. -/
def otGovtRevenuesLiable (privateTrusteeWouldBeLiable contributedByOffice
    avertableByReasonableDiligence : Bool) : Bool :=
  privateTrusteeWouldBeLiable && contributedByOffice && avertableByReasonableDiligence

/-- Lawfulness of fee charged on a trust accepted before 1 April 1914 (s. 17(1) proviso). -/
def otPreActTrustFeeLawful (feeCharged1913 act1864FeeCap : Nat) : Bool :=
  decide (feeCharged1913 ≤ act1864FeeCap)

/-- Annual audit compliance under s. 19(1): at least 1 audit per year. -/
def otAuditScheduleCompliant (auditsInYear : Nat) : Bool :=
  decide (1 ≤ auditsInYear)

/-- Transfer of unclaimed beneficiary accumulations to Government under s. 23: held for
≥ 12 years while beneficiary untraceable, AND no suit or proceeding is pending in any Court. -/
def otUnclaimedTransferRequired (yearsHeld : Nat)
    (beneficiaryUntraceable suitOrProceedingPending : Bool) : Bool :=
  decide (12 ≤ yearsHeld) && beneficiaryUntraceable && !suitOrProceedingPending

/-- **Official Trustee liability, pre-Act fee cap, annual audit floor, and 12-year unclaimed
transfer with pending-suit veto.** -/
theorem ot_liability_audit_and_12yr_transfer :
    otGovtRevenuesLiable true true true = true ∧
    otGovtRevenuesLiable true false true = false ∧
    otGovtRevenuesLiable true true false = false ∧
    otGovtRevenuesLiable false true true = false ∧
    otPreActTrustFeeLawful 500 500 = true ∧
    otPreActTrustFeeLawful 501 500 = false ∧
    otAuditScheduleCompliant 0 = false ∧
    otAuditScheduleCompliant 1 = true ∧
    otUnclaimedTransferRequired 11 true false = false ∧
    otUnclaimedTransferRequired 12 true false = true ∧
    otUnclaimedTransferRequired 12 false false = false ∧
    otUnclaimedTransferRequired 25 true true = false := by
  decide +kernel

/-- Route open to a person claiming moneys already transferred to Government under s. 23, as laid
down by s. 24. -/
inductive OtTransferredClaimRoute where
  | governmentShallPay   -- s. 24(1): claim established to the satisfaction of the prescribed authority
  | petitionHighCourt    -- s. 24(2): not so established; claimant may petition the High Court
  deriving DecidableEq, Repr

/-- Section 24: if the claim is established to the satisfaction of the prescribed authority the
Government shall pay; if not, the claimant may (without prejudice to any other proceedings)
petition the High Court, whose order binds all parties. -/
def otTransferredClaimRoute (establishedBeforePrescribedAuthority : Bool) :
    OtTransferredClaimRoute :=
  if establishedBeforePrescribedAuthority then .governmentShallPay else .petitionHighCourt

/-- Amount the Government must pay on the prescribed authority's finding under s. 24(1): `"the
amount in respect of which the claim is established"`, and nothing on that finding where the
claim is not established (payment then depends on the High Court's order under s. 24(2)). -/
def otTransferredClaimPayableRs (establishedBeforePrescribedAuthority : Bool)
    (amountEstablishedRs : Nat) : Nat :=
  if establishedBeforePrescribedAuthority then amountEstablishedRs else 0

/-- **Post-transfer recovery under s. 24:** an established claim is paid in the amount
established; an unestablished claim is not paid by the authority and goes to the High Court. -/
theorem ot_post_transfer_claim_recovery (amountRs : Nat) :
    otTransferredClaimRoute true = .governmentShallPay ∧
    otTransferredClaimRoute false = .petitionHighCourt ∧
    otTransferredClaimPayableRs true amountRs = amountRs ∧
    otTransferredClaimPayableRs false amountRs = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Pending-suit veto under s. 23 proviso is absolute:** no matter how many years unclaimed
moneys have been held, a pending Court suit or proceeding bars transfer to Government. -/
theorem ot_pending_suit_bars_transfer (yearsHeld : Nat) (untraceable : Bool) :
    otUnclaimedTransferRequired yearsHeld untraceable true = false := by
  unfold otUnclaimedTransferRequired
  exact z_and_false_right _

/-! ## 7. Prevention of Cruelty to Animals Act, 1890 (XI of 1890)
    (as amended by the Prevention of Cruelty to Animals (Amendment) Act, 2018 (XVI of 2018)) -/

def pcaCrueltyAndOverloadingText : StatutoryText :=
  { act := "Prevention of Cruelty to Animals Act, 1890 (XI of 1890)"
    citation := "ss. 3 and 3A (fine bands substituted by Act XVI of 2018, ss. 2-3)"
    pdfFile := pcaPdf
    pdfPage := 4
    verbatim := "he shall be punished, in the case of a first offence, with fine which may extend to one hundred thousand rupees, but shall not be less than ten thousand rupees, or with imprisonment for a term which may extend to one month and, in the case of a second or subsequent offence committed within three years of the previous offence, with fine which may extend to two hundred thousand rupees, but shall not be less than twenty five thousand rupees, or with imprisonment for a term which may extend to three months, or with both. | 3A. Penalty for overloading animals.___(1)If any person overloads any animal, he shall be punished with fine which may extend to one hundred thousand rupees, but shall not be less than ten thousand rupees, or with imprisonment for a term which may extend to one month. | (2) If the owner of any animal, or any person who, either as a trader, carrier or contractor or by virtue of his employment by a trader, carrier or contractor, is in possession of, or in control of the loading of, any animal, permits the overloading of such animal, he shall be punished with fine which may extend to two hundred thousand rupees, but shall not be less than twenty five thousand rupees." }

/-- Section 3 first offence (2018 Act): Rs. 10,000–100,000 OR imprisonment up to 1 month
(`eitherNotBoth` — the first-offence limb is read without the closing `"or with both"`). Any
positive term up to one month is within the band, including a term of days. -/
def pcaSec3FirstBand : SentenceBand :=
  { maxTermMonths := 1, minFineRs := 10000, maxFineRs := some 100000,
    mode := .eitherNotBoth }

/-- Section 3 second or subsequent offence committed within 3 years of the previous offence
(2018 Act): Rs. 25,000–200,000 OR imprisonment up to 3 months OR BOTH (`eitherOrBoth`). -/
def pcaSec3RepeatBand : SentenceBand :=
  { maxTermMonths := 3, minFineRs := 25000, maxFineRs := some 200000,
    mode := .eitherOrBoth }

/-- Selects the applicable s. 3 band. The repeat tier applies to `"a second or subsequent offence
committed within three years of the previous offence"`, tested on calendar dates
(`Date.withinYearsOf`): the later offence must fall on or after the previous one and not later
than its third anniversary, so an offence three years and some months after the previous one is
not within the tier. `previousOffenceDate = none` means no previous offence. The section
prescribes no separate band for a later offence outside the three years; it is given the
first-offence band here. -/
def pcaSec3Band (previousOffenceDate : Option Date) (currentOffenceDate : Date) : SentenceBand :=
  match previousOffenceDate with
  | some prev =>
      if Date.withinYearsOf prev currentOffenceDate 3 then pcaSec3RepeatBand else pcaSec3FirstBand
  | none => pcaSec3FirstBand

/-- Section 3A(1) direct overloading: Rs. 10,000–100,000 OR ≤ 1 month (`eitherNotBoth`). -/
def pcaSec3ADirectBand : SentenceBand :=
  { maxTermMonths := 1, minFineRs := 10000, maxFineRs := some 100000,
    mode := .eitherNotBoth }

/-- Section 3A(2) owner/trader/carrier/contractor permitting overloading: fine ONLY
Rs. 25,000–200,000 (`fineOnly`). -/
def pcaSec3AOwnerPermitBand : SentenceBand :=
  { maxTermMonths := 0, minFineRs := 25000, maxFineRs := some 200000,
    mode := .fineOnly }

/-- **Cruelty (s. 3) & overloading (s. 3A) 2018 statutory floors, ceilings, exclusive-OR
first-offence rule, sub-month terms, and the 3-year repeat window on calendar dates.** A 15-day
term is a lawful first-offence sentence under ss. 3 and 3A(1); one month and a day is not. A
repeat offence on the third anniversary of the previous one is within the repeat tier; one a day
later, or three years and ten months later, is not. -/
theorem pca_s3_s3a_bands_and_repeat_window :
    lawfulSentence pcaSec3FirstBand 0 0 9999 = false ∧
    lawfulSentence pcaSec3FirstBand 0 0 10000 = true ∧
    lawfulSentence pcaSec3FirstBand 0 0 100000 = true ∧
    lawfulSentence pcaSec3FirstBand 0 0 100001 = false ∧
    lawfulSentence pcaSec3FirstBand 1 0 0 = true ∧
    lawfulSentence pcaSec3FirstBand 0 15 0 = true ∧
    lawfulSentence pcaSec3FirstBand 1 1 0 = false ∧
    lawfulSentence pcaSec3FirstBand 2 0 0 = false ∧
    lawfulSentence pcaSec3FirstBand 1 0 10000 = false ∧
    lawfulSentence pcaSec3FirstBand 0 15 10000 = false ∧
    lawfulSentence (pcaSec3Band (some ⟨2020, 1, 15⟩) ⟨2023, 1, 15⟩) 3 0 200000 = true ∧
    lawfulSentence (pcaSec3Band (some ⟨2020, 1, 15⟩) ⟨2023, 1, 15⟩) 0 0 24999 = false ∧
    lawfulSentence (pcaSec3Band (some ⟨2020, 1, 15⟩) ⟨2023, 1, 16⟩) 3 0 200000 = false ∧
    lawfulSentence (pcaSec3Band (some ⟨2020, 1, 15⟩) ⟨2023, 12, 1⟩) 3 0 200000 = false ∧
    lawfulSentence (pcaSec3Band none ⟨2023, 1, 15⟩) 3 0 200000 = false ∧
    lawfulSentence pcaSec3ADirectBand 0 15 0 = true ∧
    lawfulSentence pcaSec3ADirectBand 1 0 10000 = false ∧
    lawfulSentence pcaSec3AOwnerPermitBand 0 0 25000 = true ∧
    lawfulSentence pcaSec3AOwnerPermitBand 0 0 200000 = true ∧
    lawfulSentence pcaSec3AOwnerPermitBand 1 0 25000 = false ∧
    lawfulSentence pcaSec3AOwnerPermitBand 0 15 25000 = false := by
  decide +kernel

def pcaPhookaKillingUnfitText : StatutoryText :=
  { act := "Prevention of Cruelty to Animals Act, 1890 (XI of 1890)"
    citation := "ss. 4(1)-(2), 5, 5A, and 6 (fine bands substituted by Act XVI of 2018, ss. 4-7)"
    pdfFile := pcaPdf
    pdfPage := 5
    verbatim := "he shall be punished with fine which may extend to three hundred thousand rupees, but shall not be less than fifty thousand rupees, or with imprisonment for a term which may extend to two years, or with both, and the animal on which the operation was performed shall be forfeited to Government: | Provided that in the case of a second or subsequent conviction of a person under this section he shall be punished with fine which may extend to five hundred thousand rupees, but shall not be less than fifty thousand rupees and with imprisonment for a term which may extend to two years. | (2) A Court may order payment out of any fine imposed under this section of an amount not exceeding one-tenth of the fine to any person other than a police officer or officer of a society or institution concerned with the prevention of cruelty to animals who has given information leading to the conviction. | 5. Penalty for killing animals with unnecessary cruelty anywhere. If any person kills any animal in an unnecessarily cruel manner, he shall be punished with fine which may extend to three hundred thousand rupees, but shall not be less than fifty thousand rupees, or with imprisonment for a term which may extend to six months, or with both. | 5A. Penalty for being in possession of the skin of a goat killed with unnecessary cruelty. | with fine which may extend to two hundred thousand rupees, but shall not be less than twenty five thousand rupees, or with imprisonment which may extend to three months, or with both, and the skin shall be confiscated. | 6. Penalty for employing anywhere animals unfit for labour. | with fine which may extend to two hundred thousand rupees, but shall not be less than twenty five thousand rupees." }

def pcaInfirmaryAndFightingText : StatutoryText :=
  { act := "Prevention of Cruelty to Animals Act, 1890 (XI of 1890)"
    citation := "ss. 6B(6) and 6C (fighting fine substituted by Act XVI of 2018, s. 8)"
    pdfFile := pcaPdf
    pdfPage := 6
    verbatim := "(6) The surplus, if any, of the proceeds of such sale shall, on application made by the owner within two months from the date of the sale, be paid to him. | 6C. Penalty for baiting or inciting animals to fight. If any person___ (a) incites any animal to fight, or (b) baits any animal, or (c) aids or abets any such incitement or baiting," }

def pcaFightingExceptionAndDiseasedText : StatutoryText :=
  { act := "Prevention of Cruelty to Animals Act, 1890 (XI of 1890)"
    citation := "ss. 6C (penalty & Exception) and 7 (Act XVI of 2018, ss. 8-9)"
    pdfFile := pcaPdf
    pdfPage := 7
    verbatim := "he shall be punished with fine which may extend to three hundred thousand rupees, but shall not be less than fifty thousand rupees. | Exception.___It shall not be an offence under this section to incite animals to fight if such fighting is not likely to cause injury or suffering to such animals and all reasonable precautions are taken to prevent injury or suffering from being so caused. | 7. Penalty for permitting diseased animals to go at large or to die in public places. | with fine which may extend to two hundred thousand rupees, but shall not be less than twenty five thousand rupees where he is the owner of the animal, or to one hundred thousand rupees, but shall not be less than ten thousand rupees where he is in charge of but not the owner of the animal." }

def pcaLimitationAndReligiousText : StatutoryText :=
  { act := "Prevention of Cruelty to Animals Act, 1890 (XI of 1890)"
    citation := "ss. 9 and 11"
    pdfFile := pcaPdf
    pdfPage := 8
    verbatim := "9. Limitation for prosecutions. A prosecution for an offence against this Act shall not be instituted after the expiration of three months from the date of the commission of the offence. | 11. Saving with respect to religious rites and usages. Nothing in this Act shall render it an offence to kill any animal in a manner required by the religion or religious rites and usages of any race, sect, tribe or class." }

def pcaCognizableAndRulePenaltyText : StatutoryText :=
  { act := "Prevention of Cruelty to Animals Act, 1890 (XI of 1890)"
    citation := "s. 13"
    pdfFile := pcaPdf
    pdfPage := 9
    verbatim := "13. Offence under section 4 to be cognizable. Notwithstanding anything contained in the Code of Criminal Procedure Act, 1898 (V of 1898), an offence punishable under section 4 shall be a cognizable offence within the meaning of that Code." }

def pcaRulePenaltyText : StatutoryText :=
  { act := "Prevention of Cruelty to Animals Act, 1890 (XI of 1890)"
    citation := "s. 15(3) (fine band substituted by Act XVI of 2018, s. 10)"
    pdfFile := pcaPdf
    pdfPage := 10
    verbatim := "(3) If any person contravenes, or abets the contravention of, any rule made under this section, he shall be punished with fine which may extend to one hundred thousand rupees, but shall not be less than ten thousand rupees." }

/-- Phooka/doom dev bands (s. 4(1)): first conviction Rs. 50k–300k OR ≤ 24 mo OR both
(`eitherOrBoth`); repeat conviction Rs. 50k–500k **AND** ≤ 24 mo (`both`, conjunctive!). -/
def pcaSec4FirstBand : SentenceBand :=
  { maxTermMonths := 24, minFineRs := 50000, maxFineRs := some 300000,
    mode := .eitherOrBoth }

def pcaSec4RepeatBand : SentenceBand :=
  { maxTermMonths := 24, minFineRs := 50000, maxFineRs := some 500000,
    mode := .both }

/-- Lawfulness of informer reward under s. 4(2): ≤ 1/10 of imposed fine (`10 * reward ≤ fine`),
and recipient is neither a police officer nor an officer of a cruelty-prevention society. -/
def pcaPhookaInformerRewardLawful (fineImposedRs rewardRs : Nat)
    (isPoliceOfficer isCrueltySocietyOfficer : Bool) : Bool :=
  !isPoliceOfficer && !isCrueltySocietyOfficer && decide (10 * rewardRs ≤ fineImposedRs)

/-- Remaining 2018 penalty bands: ss. 5, 5A, 6, 6C, 7 (owner vs non-owner), and 15(3). -/
def pcaSec5CruelKillingBand : SentenceBand :=
  { maxTermMonths := 6, minFineRs := 50000, maxFineRs := some 300000,
    mode := .eitherOrBoth }

def pcaSec5AGoatSkinBand : SentenceBand :=
  { maxTermMonths := 3, minFineRs := 25000, maxFineRs := some 200000,
    mode := .eitherOrBoth }

def pcaSec6UnfitLabourBand : SentenceBand :=
  { maxTermMonths := 0, minFineRs := 25000, maxFineRs := some 200000,
    mode := .fineOnly }

def pcaSec6CFightingBand : SentenceBand :=
  { maxTermMonths := 0, minFineRs := 50000, maxFineRs := some 300000,
    mode := .fineOnly }

def pcaSec7DiseasedBand (isOwner : Bool) : SentenceBand :=
  if isOwner then
    { maxTermMonths := 0, minFineRs := 25000, maxFineRs := some 200000,
      mode := .fineOnly }
  else
    { maxTermMonths := 0, minFineRs := 10000, maxFineRs := some 100000,
      mode := .fineOnly }

def pcaSec15RuleBreachBand : SentenceBand :=
  { maxTermMonths := 0, minFineRs := 10000, maxFineRs := some 100000,
    mode := .fineOnly }

/-- Section 6C Exception: inciting fighting is NOT an offence if not likely to cause injury or
suffering AND all reasonable precautions are taken. -/
def pcaFightingIsOffence (isBaiting likelyInjuryOrSuffering allPrecautionsTaken : Bool) : Bool :=
  isBaiting || likelyInjuryOrSuffering || !allPrecautionsTaken

/-- Section 11 saving: killing in a manner required by religious rites/usages is not an offence. -/
def pcaKillingOffenceUnderS5 (unnecessarilyCruel requiredByReligiousRites : Bool) : Bool :=
  unnecessarilyCruel && !requiredByReligiousRites

/-- Section 6B(6) infirmary sale surplus claim clock (2 months) and **s. 9** prosecution
limitation clock (3 months from commission of offence — note s. 9, NOT s. 14, carries the
limitation bar; s. 14 is the general power of seizure for examination). -/
def pcaInfirmarySurplusClaimTimely (saleMonth claimMonth : Nat) : Bool :=
  withinWindow saleMonth claimMonth 2

def pcaProsecutionTimely (offenceMonth instituteMonth : Nat) : Bool :=
  withinWindow offenceMonth instituteMonth 3

/-- **Phooka bands, repeat conjunctive mandate, 1/10 informer reward, ss. 5–7 & 15(3) bands,
s. 6C & s. 11 exceptions, and s. 6B(6) / s. 9 clocks.** -/
theorem pca_phooka_offences_and_clocks (t : Nat) :
    lawfulSentence pcaSec4FirstBand 0 0 50000 = true ∧
    lawfulSentence pcaSec4FirstBand 24 0 300000 = true ∧
    lawfulSentence pcaSec4RepeatBand 0 0 50000 = false ∧
    lawfulSentence pcaSec4RepeatBand 1 0 0 = false ∧
    lawfulSentence pcaSec4RepeatBand 24 0 500000 = true ∧
    lawfulSentence pcaSec4RepeatBand 24 0 500001 = false ∧
    pcaPhookaInformerRewardLawful 300000 30000 false false = true ∧
    pcaPhookaInformerRewardLawful 300000 30001 false false = false ∧
    pcaPhookaInformerRewardLawful 300000 1000 true false = false ∧
    pcaPhookaInformerRewardLawful 300000 1000 false true = false ∧
    lawfulSentence pcaSec5CruelKillingBand 6 0 300000 = true ∧
    lawfulSentence pcaSec5AGoatSkinBand 3 0 200000 = true ∧
    lawfulSentence pcaSec6UnfitLabourBand 0 0 25000 = true ∧
    lawfulSentence pcaSec6CFightingBand 0 0 300000 = true ∧
    lawfulSentence (pcaSec7DiseasedBand true) 0 0 200000 = true ∧
    lawfulSentence (pcaSec7DiseasedBand false) 0 0 100000 = true ∧
    lawfulSentence (pcaSec7DiseasedBand false) 0 0 100001 = false ∧
    lawfulSentence pcaSec15RuleBreachBand 0 0 10000 = true ∧
    pcaFightingIsOffence false false true = false ∧
    pcaFightingIsOffence false false false = true ∧
    pcaKillingOffenceUnderS5 true true = false ∧
    pcaInfirmarySurplusClaimTimely t (t + 2) = true ∧
    pcaInfirmarySurplusClaimTimely t (t + 3) = false ∧
    pcaProsecutionTimely t (t + 3) = true ∧
    pcaProsecutionTimely t (t + 4) = false := by
  have h2 := withinWindow_boundary t 2
  have h3 := withinWindow_boundary t 3
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         h2.1, h2.2, h3.1, h3.2⟩

/-- **Repeat phooka conviction (s. 4(1) proviso) strictly mandates BOTH imprisonment and fine.** -/
theorem pca_phooka_repeat_conjunctive (m d f : Nat) :
    lawfulSentence pcaSec4RepeatBand 0 0 f = false ∧
    lawfulSentence pcaSec4RepeatBand m d 0 = false :=
  lawfulSentence_both_requires_both pcaSec4RepeatBand rfl m d f

/-- **Exclusive-OR and fine-only sentence discipline across Act XI of 1890:**
first-offence s. 3 cruelty and s. 3A(1) direct overloading forbid combining any imprisonment
(months or days) with a fine, whereas ss. 3A(2), 6, 6C, 7, and 15(3) forbid any imprisonment at
all. -/
theorem pca_mode_discipline {m d f : Nat} (hm : termImposed m d = true) (hf : 0 < f)
    (isOwner : Bool) :
    lawfulSentence pcaSec3FirstBand m d f = false ∧
    lawfulSentence pcaSec3ADirectBand m d f = false ∧
    lawfulSentence pcaSec3AOwnerPermitBand m d f = false ∧
    lawfulSentence pcaSec6UnfitLabourBand m d f = false ∧
    lawfulSentence pcaSec6CFightingBand m d f = false ∧
    lawfulSentence (pcaSec7DiseasedBand isOwner) m d f = false ∧
    lawfulSentence pcaSec15RuleBreachBand m d f = false := by
  refine ⟨lawfulSentence_eitherNotBoth_forbids_both pcaSec3FirstBand rfl hm hf,
          lawfulSentence_eitherNotBoth_forbids_both pcaSec3ADirectBand rfl hm hf,
          lawfulSentence_fineOnly_forbids_term pcaSec3AOwnerPermitBand rfl hm f,
          lawfulSentence_fineOnly_forbids_term pcaSec6UnfitLabourBand rfl hm f,
          lawfulSentence_fineOnly_forbids_term pcaSec6CFightingBand rfl hm f,
          ?_,
          lawfulSentence_fineOnly_forbids_term pcaSec15RuleBreachBand rfl hm f⟩
  cases isOwner
  · exact lawfulSentence_fineOnly_forbids_term (pcaSec7DiseasedBand false) rfl hm f
  · exact lawfulSentence_fineOnly_forbids_term (pcaSec7DiseasedBand true) rfl hm f

/-- **Informer reward bar under s. 4(2):** neither a police officer nor an officer of an
animal-cruelty prevention society may receive any portion of a phooka fine. -/
theorem pca_phooka_reward_bars_officers (fineRs rewardRs : Nat) (b : Bool) :
    pcaPhookaInformerRewardLawful fineRs rewardRs true b = false ∧
    pcaPhookaInformerRewardLawful fineRs rewardRs b true = false := by
  refine ⟨rfl, ?_⟩
  unfold pcaPhookaInformerRewardLawful
  rw [show (!true) = false from rfl, z_and_false_right]
  rfl

/-! ## 8. Cattle-Trespass Act, 1871 (I of 1871) -/

def ctExtentAnd24HrDeliveryText : StatutoryText :=
  { act := "Cattle-Trespass Act, 1871 (I of 1871)"
    citation := "s. 10"
    pdfFile := ctPdf
    pdfPage := 5
    verbatim := "may seize or cause to be seized any cattle trespassing on such land. and doing damage thereto or to any crop or produce thereon, and send them or cause them to be sent within twenty-four hours to the pound established for the village in which the land is situate." }

def ctExtentFootnoteText : StatutoryText :=
  { act := "Cattle-Trespass Act, 1871 (I of 1871)"
    citation := "s. 1(2) and footnote 1 (territorial extent & Punjab repeal)"
    pdfFile := ctPdf
    pdfPage := 4
    verbatim := "It extends to the whole of Pakistan, | such local areas as the Provincial Government, by notification in the official Gazette, may from time to time exclude from its operation. | The Act, has been repealed in its application to the Province of Punjab by Punjab Act XXXIV of 1975, s. 233." }

def ctRoadAndSaleStage1Text : StatutoryText :=
  { act := "Cattle-Trespass Act, 1871 (I of 1871)"
    citation := "ss. 11, 12, 13, and 14 (first stage 7-day report clock)"
    pdfFile := ctPdf
    pdfPage := 6
    verbatim := "and shall send them or cause them to be sent within twenty-four hours to the nearest pound. | For every head of cattle impounded as aforesaid, the pound-keepers shall levy a fine in accordance with the scale for the time being prescribed by the Provincial Government in this behalf by notification in the official Gazette. | 13. Procedure when owner claims the cattle and pays fines and charges. If the owner of the impounded cattle or his agent appear and claim the cattle, the pound-keeper shall deliver them to him on payment of the fines and charges incurred in respect of such cattle. | 14. Procedure if cattle be not claimed within a week. If the cattle be not claimed within seven days from the date of their being impounded, the pound-keeper shall report the fact to the officer in charge of the nearest police-station, or to such other officer as the Magistrate of the District appoints in this behalf." }

def ctSaleStage2Text : StatutoryText :=
  { act := "Cattle-Trespass Act, 1871 (I of 1871)"
    citation := "s. 14 (second stage 7-day notice-to-auction clock)"
    pdfFile := ctPdf
    pdfPage := 7
    verbatim := "If the cattle be not claimed within seven days from the date of the notice, they shall be sold by public auction by the said officer, or an officer of his establishment deputed for that purpose" }

def ctSurplusAndComplaintText : StatutoryText :=
  { act := "Cattle-Trespass Act, 1871 (I of 1871)"
    citation := "ss. 17, 20, and 22"
    pdfFile := ctPdf
    pdfPage := 8
    verbatim := "The surplus unclaimed proceeds of the sale of cattle shall be sent to the Magistrate of the District, who shall hold them in deposit for three months, and, if no claim thereto be preferred and established within that period, shall, at its expiry, | deemed to hold them as part of the revenues of the Province. | 20. Power to make complaints. Any person whose cattle have been seized under this Act, or, having been so seized, have been detained in contravention of this Act, may, at any time within ten days from the date of the seizure, make a complaint | reasonable compensation, not exceeding one hundred rupees, to be paid by the person who made the seizure or detained the cattle together with all fines paid and expenses incurred by the complainant in procuring the release of the cattle," }

/-- Pound-delivery clock under ss. 10 and 11: seized cattle must be sent to the pound within
24 hours of seizure. (Note territorial scope per s. 1(2) & fn. 1: repealed in Punjab by
Punjab Act XXXIV of 1975, s. 233; pound-fine scales under s. 12 are fixed by Provincial Govt
notification since Act XVII of 1921.) -/
def ctPoundDeliveryTimely (seizureHour deliveryHour : Nat) : Bool :=
  withinWindow seizureHour deliveryHour 24

/-- Two-stage unclaimed-cattle procedure under s. 14, in day numbers. Each stage opens only when
its seven days have run out without a claim, that is, strictly after the seventh day:
1. the pound-keeper's report, and the officer's notice that follows it, only once the cattle
   are `"not claimed within seven days from the date of their being impounded"`
   (`impoundDay + 7 < noticeDay`: day 8 at the earliest);
2. sale by public auction only once they are `"not claimed within seven days from the date of
   the notice"` (`noticeDay + 7 < saleDay`).
A claim made on the seventh day of either stage is still within the seven days, so it can never
fall on a day on which the next stage may lawfully open. -/
def ctReportAndNoticeReady (impoundDay noticeDay : Nat) : Bool :=
  decide (impoundDay + 7 < noticeDay)

def ctAuctionReady (impoundDay noticeDay saleDay : Nat) : Bool :=
  ctReportAndNoticeReady impoundDay noticeDay && decide (noticeDay + 7 < saleDay)

/-- Delivery to a claiming owner under s. 13. The section sets no time limit: whenever the owner
or his agent appears and claims the cattle, the pound-keeper `"shall deliver them to him on
payment of the fines and charges incurred"`. The right therefore lasts for as long as the cattle
are still impounded, that is, until they are sold (`saleDay = none` while unsold), and is not cut
off by the running of either seven-day stage of s. 14. Day numbers do not resolve the order of
events within the day of sale, so a claim on the sale day itself is not treated as preceding the
sale. -/
def ctOwnerDeliveryDue (claimDay : Nat) (saleDay : Option Nat) (finesAndChargesPaid : Bool) :
    Bool :=
  finesAndChargesPaid &&
    (match saleDay with
     | none   => true
     | some sd => decide (claimDay < sd))

/-- Surplus proceeds claim clock (s. 17): 3 months deposit with Magistrate of the District. -/
def ctSurplusClaimTimely (depositMonth claimMonth : Nat) : Bool :=
  withinWindow depositMonth claimMonth 3

/-- Illegal-seizure or detention complaint clock (s. 20): 10 days from date of **seizure**. -/
def ctIllegalSeizureComplaintTimely (seizureDay complaintDay : Nat) : Bool :=
  withinWindow seizureDay complaintDay 10

/-- Maximum total Magistrate award under s. 22: reasonable compensation ≤ Rs. 100 PLUS full
fines paid and expenses incurred in procuring release. -/
def ctIllegalSeizureAwardLawful (compRs finesPaidRs releaseExpRs totalAwardRs : Nat) : Bool :=
  decide (compRs ≤ 100) && decide (totalAwardRs = compRs + finesPaidRs + releaseExpRs)

/-- **Cattle-Trespass clocks (24 hr delivery, 3 mo surplus, 10 day complaint) and Rs. 100
compensation ceiling.** (The two-stage s. 14 procedure is proved separately below.) -/
theorem ct_clocks_and_compensation (t : Nat) :
    ctPoundDeliveryTimely t (t + 24) = true ∧
    ctPoundDeliveryTimely t (t + 25) = false ∧
    ctSurplusClaimTimely t (t + 3) = true ∧
    ctSurplusClaimTimely t (t + 4) = false ∧
    ctIllegalSeizureComplaintTimely t (t + 10) = true ∧
    ctIllegalSeizureComplaintTimely t (t + 11) = false ∧
    ctIllegalSeizureAwardLawful 100 30 20 150 = true ∧
    ctIllegalSeizureAwardLawful 101 30 20 151 = false := by
  have h24 := withinWindow_boundary t 24
  have h3 := withinWindow_boundary t 3
  have h10 := withinWindow_boundary t 10
  exact ⟨h24.1, h24.2, h3.1, h3.2, h10.1, h10.2, rfl, rfl⟩

/-- **Stage-stopping claim windows under s. 14:** a claim within seven days of impounding
prevents the report-and-notice stage from opening, and a claim within seven days of the notice
prevents the sale. These are not deadlines on the owner's right to recover the cattle, which
under s. 13 continues until sale (`ctOwnerDeliveryDue`). -/
def ctClaimBeforeNoticeTimely (impoundDay claimDay : Nat) : Bool :=
  withinWindow impoundDay claimDay 7

def ctClaimBeforeSaleTimely (noticeDay claimDay : Nat) : Bool :=
  withinWindow noticeDay claimDay 7

/-- **Section 14 claim-window boundaries (7 days from impounding; 7 days from notice).** -/
theorem ct_claim_window_boundaries (t : Nat) :
    ctClaimBeforeNoticeTimely t (t + 7) = true ∧
    ctClaimBeforeNoticeTimely t (t + 8) = false ∧
    ctClaimBeforeSaleTimely t (t + 7) = true ∧
    ctClaimBeforeSaleTimely t (t + 8) = false := by
  have h7 := withinWindow_boundary t 7
  exact ⟨h7.1, h7.2, h7.1, h7.2⟩

/-- **No overlap between a timely claim and the next stage (s. 14):** on any day on which a claim
is still within the first seven days, the report-and-notice stage is not yet open; and on any
day on which a claim is still within seven days of the notice, the auction is not yet lawful. -/
theorem ct_timely_claim_never_meets_next_stage (impoundDay noticeDay day : Nat) :
    (ctClaimBeforeNoticeTimely impoundDay day = true →
      ctReportAndNoticeReady impoundDay day = false) ∧
    (ctClaimBeforeSaleTimely noticeDay day = true →
      ctAuctionReady impoundDay noticeDay day = false) := by
  refine ⟨?_, ?_⟩
  · intro h
    have hle : day ≤ impoundDay + 7 := withinWindow_le h
    exact decide_eq_false (fun hlt => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hle))
  · intro h
    have hle : day ≤ noticeDay + 7 := withinWindow_le h
    unfold ctAuctionReady
    rw [decide_eq_false (fun hlt => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hle))]
    exact z_and_false_right _

/-- **Two-stage floor under s. 14:** the notice cannot issue before day 8 and the auction cannot
be held before the eighth day after the notice, so a lawful auction falls at least 16 days after
impounding. -/
theorem ct_auction_requires_at_least_16_days {impoundDay noticeDay saleDay : Nat}
    (h : ctAuctionReady impoundDay noticeDay saleDay = true) :
    impoundDay + 16 ≤ saleDay := by
  unfold ctAuctionReady ctReportAndNoticeReady at h
  have h1 : impoundDay + 8 ≤ noticeDay := of_decide_eq_true (z_and_left h)
  have h2 : noticeDay + 8 ≤ saleDay := of_decide_eq_true (z_and_right h)
  have hstep : impoundDay + 8 + 8 ≤ noticeDay + 8 := Nat.add_le_add_right h1 8
  have h16 : impoundDay + 16 = impoundDay + 8 + 8 := by rw [Nat.add_assoc]
  rw [h16]
  exact Nat.le_trans hstep h2

/-- **The 16-day floor is attained, and the owner's s. 13 right outlasts both stages:** notice on
day 8 and sale on day 16 is lawful, while notice on day 7 or sale on day 15 is not; an owner who
appears on day 15 and pays the fines and charges is still entitled to delivery before a sale on
day 16, but not once the cattle are sold, and not without payment. -/
theorem ct_floor_attained_and_s13_claim_until_sale :
    ctAuctionReady 0 8 16 = true ∧
    ctAuctionReady 0 7 16 = false ∧
    ctAuctionReady 0 8 15 = false ∧
    ctOwnerDeliveryDue 15 (some 16) true = true ∧
    ctOwnerDeliveryDue 15 none true = true ∧
    ctOwnerDeliveryDue 16 (some 16) true = false ∧
    ctOwnerDeliveryDue 17 (some 16) true = false ∧
    ctOwnerDeliveryDue 15 (some 16) false = false := by
  decide +kernel

def ctPenaltiesText : StatutoryText :=
  { act := "Cattle-Trespass Act, 1871 (I of 1871)"
    citation := "ss. 24, 26, and 27"
    pdfFile := ctPdf
    pdfPage := 9
    verbatim := "24. Penalty for forcibly opposing the seizure of cattle or rescuing the same. | be punished with imprisonment for a period not exceeding six months, or with fine not exceeding five hundred rupees, or with both. | 26. Penalty for damages caused to land or crops or public roads by pigs. | be punished with fine not exceeding ten rupees. | or as if the words \"fifty rupees\" were substituted for the words \"ten rupees,\" | 27. Penalty on pound-keeper failing to perform duties. | be punished, on conviction before a Magistrate, with fine not exceeding fifty rupees." }

def ctSetOffText : StatutoryText :=
  { act := "Cattle-Trespass Act, 1871 (I of 1871)"
    citation := "ss. 29 and 30"
    pdfFile := ctPdf
    pdfPage := 10
    verbatim := "29. Saving of right to sue for compensation. Nothing herein contained prohibits any person whose crops or other produce of land have been damaged by trespass of cattle from suing for compensation in any competent Court. | 30. Set-off. Any compensation paid to such person under this Act by order of the convicting Magistrate shall be set-off and deducted from any sum claimed by or awarded to him as compensation in such suit." }

/-- Section 24 (forcible opposition/rescue): ≤ 6 months OR ≤ Rs. 500 OR both (`eitherOrBoth`). -/
def ctSec24RescueBand : SentenceBand :=
  { maxTermMonths := 6, minFineRs := 1, maxFineRs := some 500,
    mode := .eitherOrBoth }

/-- Section 26 (pig trespass, or notified cattle): fine ONLY ≤ Rs. 10 (or ≤ Rs. 50 if
Provincial Government notified the higher Rs. 50 limit for that local area). -/
def ctSec26PigOrCattleBand (enhancedRs50Notified : Bool) : SentenceBand :=
  { maxTermMonths := 0, minFineRs := 1,
    maxFineRs := some (if enhancedRs50Notified then 50 else 10), mode := .fineOnly }

/-- Section 27 (pound-keeper breach of duty): fine ONLY ≤ Rs. 50. -/
def ctSec27PoundKeeperBand : SentenceBand :=
  { maxTermMonths := 0, minFineRs := 1, maxFineRs := some 50,
    mode := .fineOnly }

/-- Net civil-suit recovery after s. 30 set-off of Magistrate-ordered compensation. -/
def ctCivilSuitNetAfterSetOff (civilAwardRs magistrateCompPaidRs : Nat) : Nat :=
  civilAwardRs - magistrateCompPaidRs

/-- **Cattle-Trespass penalty ceilings (ss. 24, 26, 27) and no-double-recovery set-off (s. 30).** -/
theorem ct_penalties_and_setoff :
    lawfulSentence ctSec24RescueBand 6 0 500 = true ∧
    lawfulSentence ctSec24RescueBand 7 0 500 = false ∧
    lawfulSentence ctSec24RescueBand 6 0 501 = false ∧
    lawfulSentence (ctSec26PigOrCattleBand false) 0 0 10 = true ∧
    lawfulSentence (ctSec26PigOrCattleBand false) 0 0 11 = false ∧
    lawfulSentence (ctSec26PigOrCattleBand true) 0 0 50 = true ∧
    lawfulSentence (ctSec26PigOrCattleBand true) 0 0 51 = false ∧
    lawfulSentence (ctSec26PigOrCattleBand true) 1 0 50 = false ∧
    lawfulSentence ctSec27PoundKeeperBand 0 0 50 = true ∧
    lawfulSentence ctSec27PoundKeeperBand 0 0 51 = false ∧
    lawfulSentence ctSec27PoundKeeperBand 1 0 50 = false := by
  decide +kernel

/-- **Section 30 set-off exact conservation:** total recovery (civil net + prior Magistrate
award) never exceeds the civil court's total damages assessment when `magPaid ≤ civilAward`. -/
theorem ct_setoff_prevents_double_recovery {civilAward magPaid : Nat} (h : magPaid ≤ civilAward) :
    ctCivilSuitNetAfterSetOff civilAward magPaid + magPaid = civilAward :=
  z_sub_add_cancel h

/-! ## 9. Excise Duty on Minerals (Labour Welfare) Act, 1967 (VIII of 1967) -/

def minExciseBandText : StatutoryText :=
  { act := "Excise Duty on Minerals (Labour Welfare) Act, 1967 (VIII of 1967)"
    citation := "s. 3(1) (rate band substituted by Ordinance XXVIII of 1979, s. 2)"
    pdfFile := minPdf
    pdfPage := 2
    verbatim := "3. Imposition and collection of duty.-(1) There shall be levied and collected as a cess for the purposes of this Act a duty of excise on all minerals specified in the Schedule despatched from the mines, at such rate not less than one rupee and not more than five rupees per ton as may be fixed by the Federal Government by notification in the official Gazette: Provided that the Federal Government may, by notification in the official Gazette, exempt from liability to the duty any of such minerals or any class thereof." }

def minScheduleP10Text : StatutoryText :=
  { act := "Excise Duty on Minerals (Labour Welfare) Act, 1967 (VIII of 1967)"
    citation := "The Schedule, Serial Nos. 1-20 (as amended through S.R.O. 1006(I)/2006)"
    pdfFile := minPdf
    pdfPage := 10
    verbatim := "THE SHCEDULE (See sections 3 and 10) | 1. Coal Rs. 5/- | 2. Limestone Rs. 3/- | 10. Bentonite Rs. 5/- | 12. Chromite Rs. 5/- | 15. Fluorite Rs. 5/- | 19. Iron Ore Rs. 5/- | 20. Marble Rs. 5/-" }

def minScheduleP11Text : StatutoryText :=
  { act := "Excise Duty on Minerals (Labour Welfare) Act, 1967 (VIII of 1967)"
    citation := "The Schedule, Serial Nos. 21-43"
    pdfFile := minPdf
    pdfPage := 11
    verbatim := "21. Lead Rs. 5/- | 22. Maganese Rs. 5/- | 23. Magnesite Rs. 3/- | 25. Soap-tone Rs. 5/- | 26. Sulphur Rs. 5/- | 43. Molybdenum Rs. 3/-" }

def minScheduleP12Text : StatutoryText :=
  { act := "Excise Duty on Minerals (Labour Welfare) Act, 1967 (VIII of 1967)"
    citation := "The Schedule, Serial Nos. 44-61"
    pdfFile := minPdf
    pdfPage := 12
    verbatim := "44. Nephline Synite Rs. 3/- | 53. Rock Salt (all kinds) Rs. 3/- | 56. Shale Rs. 5/- | 59. Zinc Rs. 3/- | 60. Phosphate Rs. 3/- | 61. Red Ochrc Rs. 3/-" }

/-- Statutory per-ton excise rate band under s. 3(1) (Ord. XXVIII of 1979): Rs. 1 to Rs. 5
per ton inclusive. -/
def minRateWithinBand (ratePerTonRs : Nat) : Bool :=
  decide (1 ≤ ratePerTonRs) && decide (ratePerTonRs ≤ 5)

/-- Exact scheduled per-ton rate (Rs.) for each of the 61 serial entries in the Schedule
(pp. 10–12): 11 minerals at Rs. 5 per ton (Serial Nos. 1 Coal, 10 Bentonite, 12 Chromite,
15 Fluorite, 19 Iron Ore, 20 Marble, 21 Lead, 22 Manganese [printed "Maganese"],
25 Soapstone [printed "Soap-tone"], 26 Sulphur, 56 Shale) and 50 minerals at Rs. 3 per ton. -/
def minScheduledRateRs (serialNo : Nat) : Option Nat :=
  if serialNo = 0 || 61 < serialNo then none
  else if serialNo = 1 || serialNo = 10 || serialNo = 12 || serialNo = 15 ||
          serialNo = 19 || serialNo = 20 || serialNo = 21 || serialNo = 22 ||
          serialNo = 25 || serialNo = 26 || serialNo = 56 then some 5
  else some 3

/-- Excise duty payable (Rs.) on `tons` despatched of a scheduled mineral at `ratePerTonRs`,
respecting the s. 3(1) exemption proviso. -/
def minExciseDutyRs (tons ratePerTonRs : Nat) (exemptedByNotification : Bool) : Nat :=
  if exemptedByNotification then 0 else tons * ratePerTonRs

/-- **Minerals excise band `[1, 5]` Rs/ton and exhaustive verification of all 61 Schedule
entries:** proves that every one of the 61 entries (1..61) falls inside `[1, 5]`, exactly 11
are Rs. 5/ton and 50 are Rs. 3/ton, and exemption zeroes liability. -/
theorem min_rate_band_and_full_61_schedule :
    minRateWithinBand 0 = false ∧
    minRateWithinBand 1 = true ∧
    minRateWithinBand 5 = true ∧
    minRateWithinBand 6 = false ∧
    ((List.range 61).all fun i =>
      match minScheduledRateRs (i + 1) with
      | some r => minRateWithinBand r
      | none   => false) = true ∧
    ((List.range 61).filter fun i => minScheduledRateRs (i + 1) == some 5).length = 11 ∧
    ((List.range 61).filter fun i => minScheduledRateRs (i + 1) == some 3).length = 50 ∧
    minScheduledRateRs 0 = none ∧
    minScheduledRateRs 62 = none ∧
    minExciseDutyRs 100 5 false = 500 ∧
    minExciseDutyRs 100 5 true = 0 := by
  decide +kernel

/-- **Mineral excise duty monotonicity & exemption zeroing (s. 3(1)).** -/
theorem min_duty_monotone_and_exempt {t₁ t₂ r : Nat} (hle : t₁ ≤ t₂) :
    minExciseDutyRs t₁ r false ≤ minExciseDutyRs t₂ r false ∧
    minExciseDutyRs t₂ r true = 0 :=
  ⟨z_mul_le_mul_right hle r, rfl⟩

def minDispensaryGrantP3Text : StatutoryText :=
  { act := "Excise Duty on Minerals (Labour Welfare) Act, 1967 (VIII of 1967)"
    citation := "s. 5(2)(a)-(b)"
    pdfFile := minPdf
    pdfPage := 3
    verbatim := "so however that the amount payable as grant-in-aid to the owner of a mine shall not exceed- (a) such proportion of the duty recovered in respect of the mineral dispatched from the mine less the proportionate cost of recovery as the Federal Government may, by notification in the official Gazette, fix, or (b) the amount spent by the owner in the maintenance of the dispensary service, as determined by the Commissioner, whichever is less:" }

def minDispensaryProvisoP4Text : StatutoryText :=
  { act := "Excise Duty on Minerals (Labour Welfare) Act, 1967 (VIII of 1967)"
    citation := "s. 5(2) proviso"
    pdfFile := minPdf
    pdfPage := 4
    verbatim := "Provided that no grant-in-aid shall be payable in respect of any dispensary service maintained by the owner of the mine if the amount expended thereon, is determined by the Commissioner, is less than eighty rupees per mensem." }

/-- Maximum annual dispensary grant-in-aid (Rs.) payable to a mine owner under s. 5(2):
zero if monthly dispensary expenditure is `< Rs. 80`; otherwise capped at the lesser of
(a) the notified proportion of net mineral duty and (b) the owner's annual dispensary expenditure. -/
def minDispensaryMaxGrantRs (monthlyExpRs annualExpRs notifiedNetDutyCapRs : Nat) : Nat :=
  if monthlyExpRs < 80 then 0 else min notifiedNetDutyCapRs annualExpRs

/-- **Dispensary grant-in-aid floor (Rs. 80/month) and dual ceiling (`min`):** proves the
exact Rs. 79 vs Rs. 80 cutoff and proves universally that the grant never exceeds either the
notified net-duty share or the owner's actual expenditure. -/
theorem min_dispensary_grant_bounds (monthlyExpRs annualExpRs dutyCapRs : Nat) :
    minDispensaryMaxGrantRs 79 948 5000 = 0 ∧
    minDispensaryMaxGrantRs 80 960 5000 = 960 ∧
    minDispensaryMaxGrantRs monthlyExpRs annualExpRs dutyCapRs ≤ dutyCapRs ∧
    minDispensaryMaxGrantRs monthlyExpRs annualExpRs dutyCapRs ≤ annualExpRs := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · unfold minDispensaryMaxGrantRs
    by_cases h : monthlyExpRs < 80
    · rw [if_pos h]; exact Nat.zero_le _
    · rw [if_neg h]; exact z_min_le_left _ _
  · unfold minDispensaryMaxGrantRs
    by_cases h : monthlyExpRs < 80
    · rw [if_pos h]; exact Nat.zero_le _
    · rw [if_neg h]; exact z_min_le_right _ _

def minHousingEvictionText : StatutoryText :=
  { act := "Excise Duty on Minerals (Labour Welfare) Act, 1967 (VIII of 1967)"
    citation := "s. 7(3)"
    pdfFile := minPdf
    pdfPage := 6
    verbatim := "it may, by notice in writing, requires him to vacate the accommodation on or before such date, not being less than thirty days after the service of the notice, as may be specified in the notice;" }

def minRentRevocationAndBoardText : StatutoryText :=
  { act := "Excise Duty on Minerals (Labour Welfare) Act, 1967 (VIII of 1967)"
    citation := "ss. 7(4) second proviso and 8(2) proviso"
    pdfFile := minPdf
    pdfPage := 7
    verbatim := "it may by notice in writing require such person to pay, for the period of occupation commencing immediately after the expiry of seven days of the service of the notice, rent for the accommodation occupied by him at the full prescribed rate. | Provided that the Board shall include an equal number of members representing Government, the owners of mines and workmen employed in the mining industry, and that at least one member of the Board shall be a woman." }

def minRulePenaltyText : StatutoryText :=
  { act := "Excise Duty on Minerals (Labour Welfare) Act, 1967 (VIII of 1967)"
    citation := "s. 11(2)(xiii)"
    pdfFile := minPdf
    pdfPage := 9
    verbatim := "(xiii) the furnishing by owners, agents or managers of mines of statistical or other information, and the punishment by fine not exceeding two hundred rupees on failure to comply with the requirements of any rules made under this clause;" }

/-- Lawfulness of a Housing Board eviction notice vacate date under s. 7(3): not less than
30 days after service of the notice (`serviceDay + 30 ≤ vacateDay`). -/
def minEvictionNoticeValid (serviceDay vacateDay : Nat) : Bool :=
  afterElapsed serviceDay vacateDay 30

/-- Effective day when full prescribed rent resumes after a contravention notice under s. 7(4)
second proviso: immediately after the expiry of 7 days from service (`serviceDay + 7 < occDay`). -/
def minFullRentResumed (noticeServiceDay occupationDay : Nat) : Bool :=
  decide (noticeServiceDay + 7 < occupationDay)

/-- Tripartite Miners Welfare Board composition compliance under s. 8(2) proviso: equal positive
representation of Government, mine owners, and workmen, plus at least one woman member. -/
def minWelfareBoardValid (govtReps ownerReps workmenReps womenCount : Nat) : Bool :=
  decide (0 < govtReps) &&
    decide (govtReps = ownerReps) &&
    decide (ownerReps = workmenReps) &&
    decide (1 ≤ womenCount) &&
    decide (womenCount ≤ govtReps + ownerReps + workmenReps)

/-- Statistical-return rule breach penalty band under s. 11(2)(xiii): fine ONLY ≤ Rs. 200. -/
def minStatisticalRulePenaltyBand : SentenceBand :=
  { maxTermMonths := 0, minFineRs := 1, maxFineRs := some 200,
    mode := .fineOnly }

/-- **Housing eviction 30-day notice, 7-day rent-remission revocation, tripartite Board, and
Rs. 200 statistical-rule penalty ceiling.** -/
theorem min_housing_board_and_penalty_rules (t : Nat) :
    minEvictionNoticeValid t (t + 30) = true ∧
    minEvictionNoticeValid t (t + 29) = false ∧
    minFullRentResumed t (t + 7) = false ∧
    minFullRentResumed t (t + 8) = true ∧
    minWelfareBoardValid 2 2 2 1 = true ∧
    minWelfareBoardValid 2 2 2 0 = false ∧
    minWelfareBoardValid 2 3 2 1 = false ∧
    minWelfareBoardValid 0 0 0 0 = false ∧
    lawfulSentence minStatisticalRulePenaltyBand 0 0 200 = true ∧
    lawfulSentence minStatisticalRulePenaltyBand 0 0 201 = false ∧
    lawfulSentence minStatisticalRulePenaltyBand 1 0 200 = false := by
  have h30 := (afterElapsed_boundary t 30).1
  refine ⟨h30, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact decide_eq_false (Nat.not_le_of_gt (Nat.add_lt_add_left (by decide : 29 < 30) t))
  · exact decide_eq_false (Nat.lt_irrefl (t + 7))
  · exact decide_eq_true (Nat.lt_succ_self (t + 7))

/-- **Tripartite parity invariant (s. 8(2) proviso):** every validly constituted Miners Welfare
Board has total tripartite membership equal to `3 * govtReps` (divisible by 3 and ≥ 3). -/
theorem min_welfare_board_tripartite_total {g o w f : Nat}
    (h : minWelfareBoardValid g o w f = true) :
    g + o + w = 3 * g ∧ 3 ≤ g + o + w := by
  unfold minWelfareBoardValid at h
  have h4 := z_and_left h
  have h3 := z_and_left h4
  have h2 := z_and_left h3
  have hg : 0 < g := of_decide_eq_true (z_and_left h2)
  have hgo : g = o := of_decide_eq_true (z_and_right h2)
  have how : o = w := of_decide_eq_true (z_and_right h3)
  rw [← how, ← hgo]
  have hsum : g + g + g = 3 * g := by
    change g + g + g = (2 + 1) * g
    rw [z_add_mul, Nat.one_mul]
    change g + g + g = (1 + 1) * g + g
    rw [z_add_mul, Nat.one_mul]
  refine ⟨hsum, ?_⟩
  rw [hsum]
  exact z_mul_le_mul_left 3 hg

/-! ## 10. West Pakistan Urban Immovable Property Tax Act, 1958 (W.P. Act V of 1958) -/

def uipExtentText : StatutoryText :=
  { act := "West Pakistan Urban Immovable Property Tax Act, 1958 (W.P. Act V of 1958)"
    citation := "s. 1(2) (territorial extent; substituted by W.P. Ord. I of 1963)"
    pdfFile := uipPdf
    pdfPage := 3
    verbatim := "(2) It extends to the whole of West Pakistan, except the Tribal Areas." }

def uipTaxRateText : StatutoryText :=
  { act := "West Pakistan Urban Immovable Property Tax Act, 1958 (W.P. Act V of 1958)"
    citation := "s. 3(2) (substituted by W.P. Ord. XXVIII of 1963, s. 3)"
    pdfFile := uipPdf
    pdfPage := 4
    verbatim := "(2) There shall be charged, levied and paid a tax on the annual value of buildings and lands in a rating area at the rate of ten per cent of such annual value : Provided that where a building is occupied by the owner, the tax shall be levied at the said rate on one-half of the annual value of such building, if the owner or any member of his family does not own any other property in that rating area" }

/-- Urban immovable property tax in **paisas** (`1 Rs = 100 paisas`) under s. 3(2):
- standard rate: 10% of annual value (`annualValueRs * 10` paisas);
- single owner-occupied building (neither owner nor family owns any other property in that
  rating area): 10% of one-half of annual value = 5% (`annualValueRs * 5` paisas).
(Territorial scope per s. 1(2): West Pakistan except Tribal Areas; post-1970 provincial
amendments operate separately in each Province.) -/
def uipTaxPaisas (annualValueRs : Nat)
    (ownerOccupied noOtherPropertyInRatingArea : Bool) : Nat :=
  if ownerOccupied && noOtherPropertyInRatingArea then annualValueRs * 5
  else annualValueRs * 10

/-- **Exact 10% vs 5% effective tax relation (s. 3(2)):** single owner-occupied property pays
exactly half the tax of a standard property with the same annual value. -/
theorem uip_owner_occupied_is_exact_half (av : Nat) :
    2 * uipTaxPaisas av true true = uipTaxPaisas av false true ∧
    uipTaxPaisas 1000 false true = 10000 ∧
    uipTaxPaisas 1000 true true = 5000 ∧
    uipTaxPaisas 1000 true false = 10000 := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold uipTaxPaisas
  change 2 * (av * 5) = av * 10
  rw [Nat.mul_comm 2 (av * 5), z_mul_assoc]

def uipExemptionsP5Text : StatutoryText :=
  { act := "West Pakistan Urban Immovable Property Tax Act, 1958 (W.P. Act V of 1958)"
    citation := "s. 4(c)(i)-(ii) and aggregation proviso (W.P. Ord. XXVIII of 1963, s. 4)"
    pdfFile := uipPdf
    pdfPage := 5
    verbatim := "(i) buildings and lands the annual value of which does not exceed two hundred and sixteen rupees ; or | (ii) one building occupied by an owner for his residence, the annual value of which- (1) does not exceed four hundred and eighty-six rupees in the rating areas of a municipality of the first class ; or (2) does not exceed three hundred and seventy-eight rupees in other rating areas, Subject to the condition that the owner or any member of his family does not own any other property in that rating area | Provided that if such building or land is in the ownership of a person who owns any other building or land in the same rating area, the annual value of such building or land shall, for the purposes of this clause, be deemed to be the aggregate annual value of all buildings or lands owned by him in that area :" }

def uipWidowExemptionAndAnnualValueText : StatutoryText :=
  { act := "West Pakistan Urban Immovable Property Tax Act, 1958 (W.P. Act V of 1958)"
    citation := "ss. 4(g), 5(a)-(c), and 7(1)"
    pdfFile := uipPdf
    pdfPage := 6
    verbatim := "(g) buildings and lands the annual value of which does not exceed one thousand rupees, belonging to widows and minor orphans. | (a) any allowance not exceeding twenty per centum of the gross annual rent as the assessing authority in each particular case may consider reasonable rent for the furniture let with any such building ; | (b) an allowance of ten per centum for the cost of repairs and for all other expenses necessary to maintain such building in a state to command such gross annual rent. Such deduction shall be calculated on the balance of the gross annual rent after the deduction, if any, under clause (a); and | (c) any land revenue actually paid in respect of such building or land : | the interval between the dates on which one valuation list and the next succeeding valuation list respectively come into force shall be a period of five years : Provided that Government may by order- (a) reduce by a period not exceeding one year or extend by a period not exceeding three years the interval which would otherwise elapse between the coming into force of any two successive valuation lists for any rating area" }

/-- Monetary annual-value exemption predicate under s. 4(c) and s. 4(g):
- general threshold: annual value ≤ Rs. 216 (s. 4(c)(i)), where by the proviso to clause (c) the
  annual value of property whose owner has other property in the same rating area is `"deemed to
  be the aggregate annual value of all buildings or lands owned by him in that area"`
  (`aggregateAnnualValueRs`);
- single owner-occupied residence (no other property owned by owner or family in rating area):
  ≤ Rs. 486 in a first-class municipality, or ≤ Rs. 378 in other rating areas (s. 4(c)(ii));
- widows and minor orphans: annual value ≤ Rs. 1,000 (s. 4(g)).

**Interpretive flag (s. 4(g) and aggregation):** the aggregation proviso is expressed to be
`"for the purposes of this clause"`, that is clause (c), and the Explanation to s. 3 aggregates
`"for the purposes of this section"`, that is s. 3. Neither is applied to clause (g) by its
terms. This definition therefore tests clause (g) against the annual value of the property
itself (`propertyAnnualValueRs`). The alternative construction, which carries the aggregation
over to clause (g) by analogy with clause (c) and s. 3, is `uipWidowOrphanExemptIfAggregated`;
the text does not settle which is right. -/
def uipMonetaryExempt (propertyAnnualValueRs aggregateAnnualValueRs : Nat)
    (singleOwnerOccupied firstClassMunicipality noOtherFamilyProperty
      widowOrMinorOrphan : Bool) : Bool :=
  decide (aggregateAnnualValueRs ≤ 216) ||
    (singleOwnerOccupied && noOtherFamilyProperty &&
      decide (aggregateAnnualValueRs ≤ (if firstClassMunicipality then 486 else 378))) ||
    (widowOrMinorOrphan && decide (propertyAnnualValueRs ≤ 1000))

/-- Clause (g) on the alternative reading that aggregates all of the widow's or minor orphan's
property in the rating area; see the interpretive flag on `uipMonetaryExempt`. -/
def uipWidowOrphanExemptIfAggregated (aggregateAnnualValueRs : Nat)
    (widowOrMinorOrphan : Bool) : Bool :=
  widowOrMinorOrphan && decide (aggregateAnnualValueRs ≤ 1000)

/-- Exact sequential annual-value computation under s. 5 (in **paisas**, given gross annual
rent `grossRs`, furniture allowance `furnRs` satisfying `5 * furnRs ≤ grossRs`, and land
revenue `landRevRs`):
1. `balanceRs = grossRs - furnRs` (`balancePaisas = balanceRs * 100`);
2. repairs allowance = 10% of the *balance* (`balanceRs * 10` paisas), leaving 90% of balance
   (`balanceRs * 90` paisas);
3. less land revenue (`landRevRs * 100` paisas). -/
def uipFurnitureAllowanceLawful (grossRs furnRs : Nat) : Bool :=
  decide (5 * furnRs ≤ grossRs)

def uipAnnualValuePaisas (grossRs furnRs landRevRs : Nat) : Nat :=
  (grossRs - furnRs) * 90 - landRevRs * 100

/-- Lawfulness of a valuation-list interval (years) under s. 7(1) and proviso (a):
standard 5 years, reducible by ≤ 1 year (min 4) and extendable by ≤ 3 years (max 8). -/
def uipValuationIntervalLawful (years : Nat) : Bool :=
  decide (4 ≤ years) && decide (years ≤ 8)

/-- **Property-tax exemption thresholds (`216 < 378 < 486 < 1000`), valuation interval `[4, 8]`,
and sequential s. 5 annual-value deduction (`72%`, NOT `70%`, at maximum 20% furniture).** The
two readings of clause (g) part where a widow owns two Rs. 600 properties in one rating area:
each is exempt on the per-property reading, neither on the aggregated reading. -/
theorem uip_exemptions_valuation_and_s5_example :
    uipMonetaryExempt 216 216 false false false false = true ∧
    uipMonetaryExempt 217 217 false false false false = false ∧
    uipMonetaryExempt 378 378 true false true false = true ∧
    uipMonetaryExempt 379 379 true false true false = false ∧
    uipMonetaryExempt 486 486 true true true false = true ∧
    uipMonetaryExempt 487 487 true true true false = false ∧
    uipMonetaryExempt 486 486 true true false false = false ∧
    uipMonetaryExempt 1000 1000 false false false true = true ∧
    uipMonetaryExempt 1001 1001 false false false true = false ∧
    uipMonetaryExempt 600 1200 false false false true = true ∧
    uipWidowOrphanExemptIfAggregated 1200 true = false ∧
    uipWidowOrphanExemptIfAggregated 1000 true = true ∧
    uipValuationIntervalLawful 3 = false ∧
    uipValuationIntervalLawful 4 = true ∧
    uipValuationIntervalLawful 5 = true ∧
    uipValuationIntervalLawful 8 = true ∧
    uipValuationIntervalLawful 9 = false ∧
    uipFurnitureAllowanceLawful 1000 200 = true ∧
    uipFurnitureAllowanceLawful 1000 201 = false ∧
    uipAnnualValuePaisas 1000 200 0 = 72000 := by
  decide +kernel

/-- **Exact s. 5 sequential-deduction theorem (72% vs 70%):** for any gross annual rent
`5 * k` rupees with maximum lawful 20% furniture deduction (`k` rupees) and zero land revenue,
the s. 5(b) balance-based repairs deduction leaves **72%** of gross rent (`360 * k` paisas),
strictly exceeding a naive flat `20% + 10% = 30%` deduction (`350 * k` paisas) by `10 * k`
paisas (`2%` of gross rent). -/
theorem uip_s5_max_furniture_yields_72_percent (k : Nat) :
    uipAnnualValuePaisas (5 * k) k 0 = 72 * (5 * k) ∧
    uipAnnualValuePaisas (5 * k) k 0 = 70 * (5 * k) + 10 * k := by
  unfold uipAnnualValuePaisas
  rw [Nat.zero_mul, Nat.sub_zero]
  have hsub : 5 * k - k = 4 * k := by
    have h5 : 5 * k = 4 * k + k := by
      change (4 + 1) * k = 4 * k + k
      rw [z_add_mul, Nat.one_mul]
    rw [h5]
    exact z_add_sub_cancel (4 * k) k
  rw [hsub]
  have h1 : 4 * k * 90 = 72 * (5 * k) := by
    rw [Nat.mul_comm (4 * k) 90, ← z_mul_assoc, ← z_mul_assoc]
  have h2 : 4 * k * 90 = 70 * (5 * k) + 10 * k := by
    rw [Nat.mul_comm (4 * k) 90, ← z_mul_assoc, ← z_mul_assoc]
    show 360 * k = 350 * k + 10 * k
    change (350 + 10) * k = 350 * k + 10 * k
    exact z_add_mul 350 10 k
  exact ⟨h1, h2⟩

def uipDraftObjectionText : StatutoryText :=
  { act := "West Pakistan Urban Immovable Property Tax Act, 1958 (W.P. Act V of 1958)"
    citation := "s. 8(2) and proviso (W.P. Ord. XXVIII of 1963, s. 5)"
    pdfFile := uipPdf
    pdfPage := 7
    verbatim := "lodge an objection with the assessing authority at any time before the expiration of thirty days from the date on which the draft valuation list is published: Provided that in special circumstances the Commissioner may, by notification, extend the period to a maximum of sixty days." }

def uipAmendmentAppealRevisionText : StatutoryText :=
  { act := "West Pakistan Urban Immovable Property Tax Act, 1958 (W.P. Act V of 1958)"
    citation := "ss. 9 proviso and 10(1), (1A), (2)"
    pdfFile := uipPdf
    pdfPage := 8
    verbatim := "Provided that not less than fourteen days before making any such amendment in the valuation list for the time being in force, other than the correction of a clerical or arithmetical error, or the correction of an erroneous insertion, omission or misdescription, the assessing authority shall send notice of the proposed amendment to the owner of the building or land | may appeal against such order, at any time before the expiration of thirty days from the date of such order, to the Collector | may, within sixty days of the dato on which the list is to come into force; prefer an appeal in respect of such entry or matter, to the Collector | The Commissioner or such other officer as may be appointed by the Government by notification in this behalf, may of his own motion at any time, or on application made within a period of one year from the date of the taking of any proceedings or passing of any order by an authority subordinate to the Commissioner call for and examine the record" }

def uipDefaultPenaltyText : StatutoryText :=
  { act := "West Pakistan Urban Immovable Property Tax Act, 1958 (W.P. Act V of 1958)"
    citation := "s. 15(1)-(2)"
    pdfFile := uipPdf
    pdfPage := 9
    verbatim := "the prescribed authority may recover from him as penalty a sum not exceeding the amount of the tax so unpaid, in addition to the amount of the tax payable by him. | (2) No such penalty shall be imposed unless the prescribed authority is satisfied that the person liable to pay the tax has wilfully failed to pay the same." }

def uipReturnAndRulePenaltyText : StatutoryText :=
  { act := "West Pakistan Urban Immovable Property Tax Act, 1958 (W.P. Act V of 1958)"
    citation := "ss. 18(2) and 19 (p. 10)"
    pdfFile := uipPdf
    pdfPage := 10
    verbatim := "Every person on whom a notice to make a return is served in pursuance of the provisions of this section shall, within thirty days of the date of the service of the notice, make a return | that person shall, within thirty days from the service of the notice send the required return to the assessing authority : Provided that the assessing authority may, in its discretion, extend the period for the delivery of any such return." }

def uipRuleBreachPenaltyText : StatutoryText :=
  { act := "West Pakistan Urban Immovable Property Tax Act, 1958 (W.P. Act V of 1958)"
    citation := "s. 23(3)"
    pdfFile := uipPdf
    pdfPage := 11
    verbatim := "(3) In making any rules under sub-sections (1) and (2) Government may direct that the prescribed authority may impose a penalty not exceeding two hundred rupees on a person who is guilty of a breach of the provisions thereof." }

/-! ### Procedural clocks & penalties under ss. 8–10, 15, 18–19, and 23(3)
- Draft valuation list objection: 30 days, Commissioner may extend to a maximum of 60 days
  (s. 8(2)); an extension beyond 60 days is outside the proviso but leaves the 30 days intact;
- Substantive current-list amendment notice: ≥ 14 days (unless clerical/misdescription, s. 9);
- Appeal from s. 8/9/14/15 order to Collector: 30 days (s. 10(1));
- Appeal from valuation list entry to Collector: 60 days from coming into force (s. 10(1A));
- Revision by Commissioner: suo motu at any time, or on application within 12 months (s. 10(2));
- Default penalty: discretionary; a positive penalty requires wilful failure AND must be
  ≤ unpaid tax (s. 15(1)-(2));
- Returns: 30 days from service (ss. 18(2), 19), the s. 19 period being extendable in the
  assessing authority's discretion; discretionary rule-breach penalty ≤ Rs. 200 (s. 23(3)). -/

/-- Whether a Commissioner's extension of the objection period is within the s. 8(2) proviso:
the period may be extended `"to a maximum of sixty days"` from publication of the draft list. -/
def uipObjectionExtensionLawful (extendedPeriodDays : Nat) : Bool :=
  decide (extendedPeriodDays ≤ 60)

/-- Objection period, in days from publication of the draft list, that s. 8(2) secures: thirty
days, or the notified longer period where the Commissioner has made a lawful extension
(`some n`, `n ≤ 60`). A notification purporting to extend beyond sixty days is outside the
proviso and is given no effect here, but it cannot take away the thirty days given by the
sub-section itself. (Whether such a notification would still be good up to the sixtieth day is
not settled by the text; the model credits only what the text guarantees.) -/
def uipObjectionPeriodDays (commissionerExtDays : Option Nat) : Nat :=
  match commissionerExtDays with
  | none     => 30
  | some ext => if uipObjectionExtensionLawful ext then max 30 ext else 30

/-- Timeliness of an objection to the draft valuation list under s. 8(2). -/
def uipDraftObjectionTimely (pubDay objDay : Nat) (commissionerExtDays : Option Nat) : Bool :=
  withinWindow pubDay objDay (uipObjectionPeriodDays commissionerExtDays)

def uipAmendmentNoticeValid (noticeDay amendDay : Nat) (isClericalOrMisdescription : Bool) :
    Bool :=
  isClericalOrMisdescription || afterElapsed noticeDay amendDay 14

def uipOrderAppealTimely (orderDay appealDay : Nat) : Bool :=
  withinWindow orderDay appealDay 30

def uipListAppealTimely (listForceDay appealDay : Nat) : Bool :=
  withinWindow listForceDay appealDay 60

def uipRevisionTimely (orderMonth actionMonth : Nat) (isSuoMotu : Bool) : Bool :=
  isSuoMotu || withinWindow orderMonth actionMonth 12

/-- Lawfulness of a default penalty under s. 15. The prescribed authority `"may recover ... as
penalty a sum not exceeding the amount of the tax so unpaid"`, and `"no such penalty shall be
imposed unless"` it is satisfied that the failure to pay was wilful. The power is discretionary:
a nil penalty is always lawful; a positive penalty needs wilful failure and may not exceed the
unpaid tax. -/
def uipDefaultPenaltyLawful (unpaidTaxRs penaltyRs : Nat) (wilfulFailure : Bool) : Bool :=
  (penaltyRs == 0 || wilfulFailure) && decide (penaltyRs ≤ unpaidTaxRs)

/-- Return on notice under s. 18(2): within thirty days of the date of service. -/
def uipReturnTimely (serviceDay returnDay : Nat) : Bool :=
  withinWindow serviceDay returnDay 30

/-- Return required at any time under s. 19: within thirty days from service, or within such
longer period as the assessing authority, `"in its discretion"`, allows under the proviso
(`some n`: the extended period in days from service; the proviso fixes no maximum and cannot
shorten the thirty days). -/
def uipSec19ReturnTimely (serviceDay returnDay : Nat) (extendedPeriodDays : Option Nat) : Bool :=
  match extendedPeriodDays with
  | none     => withinWindow serviceDay returnDay 30
  | some ext => withinWindow serviceDay returnDay (max 30 ext)

/-- Penalty under rules made by virtue of s. 23(3): the prescribed authority `"may impose a
penalty not exceeding two hundred rupees"`. The power is discretionary, so any amount from nil
to Rs. 200 is within it; it is not modelled as a penal `SentenceBand`. -/
def uipRulePenaltyLawful (penaltyRs : Nat) : Bool :=
  decide (penaltyRs ≤ 200)

/-- **Urban Property Tax procedural clocks (30/60d objection, 14d amendment notice, 30d/60d
appeals, 1yr/suo motu revision, 30d returns with the s. 19 extension), s. 15 wilful-default cap,
and the discretionary Rs. 200 rule penalty.** An over-long extension (61 days) is not lawful and
does not make day 61 timely, yet an objection on day 30 (or day 10) remains timely under the
sub-section itself. -/
theorem uip_clocks_and_penalties (t : Nat) :
    uipDraftObjectionTimely t (t + 30) none = true ∧
    uipDraftObjectionTimely t (t + 31) none = false ∧
    uipDraftObjectionTimely t (t + 60) (some 60) = true ∧
    uipDraftObjectionTimely t (t + 61) (some 61) = false ∧
    uipDraftObjectionTimely t (t + 30) (some 61) = true ∧
    uipDraftObjectionTimely 0 10 (some 61) = true ∧
    uipObjectionExtensionLawful 60 = true ∧
    uipObjectionExtensionLawful 61 = false ∧
    uipAmendmentNoticeValid t (t + 14) false = true ∧
    uipAmendmentNoticeValid t (t + 13) false = false ∧
    uipAmendmentNoticeValid t t true = true ∧
    uipOrderAppealTimely t (t + 30) = true ∧
    uipOrderAppealTimely t (t + 31) = false ∧
    uipListAppealTimely t (t + 60) = true ∧
    uipListAppealTimely t (t + 61) = false ∧
    uipRevisionTimely t (t + 12) false = true ∧
    uipRevisionTimely t (t + 13) false = false ∧
    uipRevisionTimely t (t + 100) true = true ∧
    uipDefaultPenaltyLawful 500 500 true = true ∧
    uipDefaultPenaltyLawful 500 501 true = false ∧
    uipDefaultPenaltyLawful 500 100 false = false ∧
    uipDefaultPenaltyLawful 500 0 false = true ∧
    uipReturnTimely t (t + 30) = true ∧
    uipReturnTimely t (t + 31) = false ∧
    uipSec19ReturnTimely t (t + 30) none = true ∧
    uipSec19ReturnTimely t (t + 31) none = false ∧
    uipSec19ReturnTimely t (t + 45) (some 45) = true ∧
    uipRulePenaltyLawful 0 = true ∧
    uipRulePenaltyLawful 200 = true ∧
    uipRulePenaltyLawful 201 = false := by
  have h30 := withinWindow_boundary t 30
  have h60 := withinWindow_boundary t 60
  have h45 := (withinWindow_boundary t 45).1
  have h14 := (afterElapsed_boundary t 14).1
  have h12 := withinWindow_boundary t 12
  refine ⟨h30.1, h30.2, ?_, ?_, ?_, by decide +kernel, rfl, rfl, ?_, ?_, rfl,
          h30.1, h30.2, h60.1, h60.2, ?_, ?_, rfl, rfl, rfl, rfl, rfl, h30.1, h30.2,
          h30.1, h30.2, ?_, rfl, rfl, rfl⟩
  · change withinWindow t (t + 60) 60 = true
    exact h60.1
  · change (decide (t ≤ t + 61) && decide (t + 61 ≤ t + 30)) = false
    rw [decide_eq_false (Nat.not_le_of_gt (Nat.add_lt_add_left (by decide : 30 < 61) t)),
        z_and_false_right]
  · change withinWindow t (t + 30) 30 = true
    exact h30.1
  · unfold uipAmendmentNoticeValid; rw [h14]; rfl
  · unfold uipAmendmentNoticeValid
    have hlt : t + 13 < t + 14 := Nat.add_lt_add_left (by decide : 13 < 14) t
    exact decide_eq_false (Nat.not_le_of_gt hlt)
  · unfold uipRevisionTimely; rw [h12.1]; rfl
  · unfold uipRevisionTimely; rw [h12.2]; rfl
  · change withinWindow t (t + 45) 45 = true
    exact h45

/-- **Section 15 total recovery ceiling:** lawful default penalty plus unpaid tax never exceeds
twice the unpaid tax (`unpaidTax + penalty ≤ 2 * unpaidTax`), whether or not the failure was
wilful. -/
theorem uip_default_total_at_most_double {unpaid penalty : Nat} (wilful : Bool)
    (h : uipDefaultPenaltyLawful unpaid penalty wilful = true) :
    unpaid + penalty ≤ 2 * unpaid := by
  unfold uipDefaultPenaltyLawful at h
  have hle : penalty ≤ unpaid := of_decide_eq_true (z_and_right h)
  have h2 : 2 * unpaid = unpaid + unpaid := by
    change (1 + 1) * unpaid = unpaid + unpaid
    rw [z_add_mul, Nat.one_mul]
  rw [h2]
  exact Nat.add_le_add_left hle unpaid

/-! ## 11. Soldiers (Litigation) Act, 1925 (IV of 1925) -/

def slSpecialWarConditionsText : StatutoryText :=
  { act := "Soldiers (Litigation) Act, 1925 (IV of 1925)"
    citation := "s. 3(a)-(b)"
    pdfFile := slPdf
    pdfPage := 3
    verbatim := "(a) under special conditions-when he is or has been serving under war conditions, or overseas, or at any place in | Kashmir or the Northern Areas, or with any unit the headquarters of which are situated at any place in Chitral, Waziristan, the North-West Frontier | Baluchistan which is more than fifty miles distant by road from the nearest railway station ; | (b) under war conditions-when he is or has been, at any time during the continuance of any hostilities declared by the Federal Government by notification in the official Gazette to constitute a state of war for the purposes of this Act or at any time during a period of six months thereafter" }

def slPowAndSuspensionText : StatutoryText :=
  { act := "Soldiers (Litigation) Act, 1925 (IV of 1925)"
    citation := "s. 3 Explanation, s. 6(1), and s. 7"
    pdfFile := slPdf
    pdfPage := 4
    verbatim := "For the purposes of this section and with effect from the 3rd day of September, 1939, a soldier who is or has been a prisoner of war shall be deemed to be or to have been serving under war conditions. | the Court shall suspend the proceeding and shall give notice thereof in the prescribed manner to the prescribed authority: Provided that the Court may refrain from suspending the proceeding and issuing the notice | (a) the proceeding is a suit, appeal or application instituted or made by the soldier, alone or conjointly with others with the object of enforcing a right of pre-emption, or (b) the interests of the soldier in the proceeding are, in the opinion of the Court, either identical with those of any other party to the proceeding and adequately represented by such other party or merely of a formal nature." }

/-- Whether a soldier is serving under **war conditions** under s. 3(b) & Explanation:
prisoner of war, notified war-condition service, OR qualifying service during declared
hostilities or within the 6-month post-hostilities tail. -/
def slServingUnderWarConditions (isPrisonerOfWar declaredWarService
    qualifyingHostilitiesActivity inDeclaredHostilities : Bool)
    (hostilitiesEndMonth currMonth : Nat) : Bool :=
  isPrisonerOfWar || declaredWarService ||
    (qualifyingHostilitiesActivity &&
      (inDeclaredHostilities || withinWindow hostilitiesEndMonth currMonth 6))

/-- Whether a soldier is serving under **special conditions** under s. 3(a):
war conditions, overseas, Kashmir or Northern Areas, OR unit HQ in Chitral/Waziristan/NWF/
Balochistan **strictly more than 50 miles** by road from the nearest railway station. -/
def slServingUnderSpecialConditions (underWarConditions overseas kashmirOrNorthernAreas
    inFrontierOrBalochistanUnit : Bool) (roadMilesToNearestRailway : Nat) : Bool :=
  underWarConditions || overseas || kashmirOrNorthernAreas ||
    (inFrontierOrBalochistanUnit && decide (50 < roadMilesToNearestRailway))

/-- Whether suspension & notice under s. 6(1) is strictly mandatory (as opposed to
discretionary under proviso (a) pre-emption by soldier or proviso (b) identical adequately
represented / formal interest). -/
def slSuspensionMandatory (unrepresentedAndUnableToAppear
    preemptionBySoldier identicalAdequateOrFormal : Bool) : Bool :=
  unrepresentedAndUnableToAppear && !preemptionBySoldier && !identicalAdequateOrFormal

/-- **War conditions, > 50-mile frontier threshold, 6-month post-hostilities tail, POW deeming,
and s. 6(1) suspension provisos.** -/
theorem sl_service_conditions_and_suspension (t : Nat) :
    slServingUnderWarConditions true false false false t (t + 100) = true ∧
    slServingUnderWarConditions false false true false t (t + 6) = true ∧
    slServingUnderWarConditions false false true false t (t + 7) = false ∧
    slServingUnderSpecialConditions false false false true 50 = false ∧
    slServingUnderSpecialConditions false false false true 51 = true ∧
    slSuspensionMandatory true false false = true ∧
    slSuspensionMandatory true true false = false ∧
    slSuspensionMandatory true false true = false := by
  have h6 := withinWindow_boundary t 6
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · unfold slServingUnderWarConditions; rw [h6.1]; rfl
  · unfold slServingUnderWarConditions; rw [h6.2]; rfl

/-- **Every soldier under war conditions (including every prisoner of war) is deemed serving
under special conditions (s. 3(a)).** -/
theorem sl_war_implies_special (overseas kashmir frontier : Bool) (miles : Nat) :
    slServingUnderSpecialConditions true overseas kashmir frontier miles = true :=
  rfl

def slClocksAndSetAsideText : StatutoryText :=
  { act := "Soldiers (Litigation) Act, 1925 (IV of 1925)"
    citation := "ss. 8, 9, and 10(2)"
    pdfFile := slPdf
    pdfPage := 5
    verbatim := "within two months or, in any other case, within three months from the date of the issue of the notice that such postponement is necessary, the Court may, if it thinks fit, continue the proceeding. | (a) is on leave of absence for a period not exceeding two months, and is on the expiration of his leave to proceed on service under special conditions, or | (b) is on sick leave for a period not exceeding three months, and is on the expiration of his leave to rejoin his unit with a view to proceeding on service under special conditions, the proceeding in respect of such soldier may, in any case such as is referred to in the proviso to sub-section (1) of section 6 and shall, in any other case, be postponed in the manner provided in section 7. | (2) The period of limitation for an application under sub-section (1) shall be ninety days from the date of the decree or order, or, where the summons or notice was not duly served on the soldier in the proceeding in which the decree or order was passed, from the date on which the applicant had knowledge of the decree or order ; and the provisions of section 5 of the | Limitation Act, 1908 (IX of 1908), shall apply to such applications." }

def slLimitationExclusionText : StatutoryText :=
  { act := "Soldiers (Litigation) Act, 1925 (IV of 1925)"
    citation := "s. 11 and pre-emption proviso"
    pdfFile := slPdf
    pdfPage := 6
    verbatim := "the period during which the solider has been serving under any special conditions, and, if the solider has died while so serving, the period from the date of his death to the date on which official intimation thereof was sent to his next-of-kin by the authorities in Pakistan, shall be excluded: Provided that this section shall not apply in the case of any suit, appeal or application instituted or made with the object of enforcing a right of pre-emption except where the said right accrues in such circumstances, and is in respect of agricultural land and village immoveable property situated in any such area, as the Federal Government may, by notification in the official Gazette, specify in this behalf." }

def slPostponementAndNoCertificateText : StatutoryText :=
  { act := "Soldiers (Litigation) Act, 1925 (IV of 1925)"
    citation := "s. 7 and s. 8 (opening words)"
    pdfFile := slPdf
    pdfPage := 4
    verbatim := "7. Postponement of proceedings. If, on receipt of a notice under section 6, the prescribed authority certifies in the prescribed manner to the Court in which the proceeding is pending that the soldier in respect of whom the notice was given is serving under special conditions, and that a postponement of the proceeding in respect of the soldier is necessary in the interests of justice, the Court shall thereupon postpone the proceeding in respect of the soldier for the prescribed period, or, if no period has been prescribed, for such period as it thinks fit. | 8. Court may proceed when no certificate received. If, after issue of a notice under section 6, the prescribed authority either certifies that the soldier is not serving under special conditions or that such postponement is not necessary, or fails to certify, in the case of a soldier resident in the" }

/-- Response of the prescribed authority to a notice issued under s. 6. -/
inductive SlCertificate where
  | noneReceived
  | notServingUnderSpecialConditions   -- s. 8: Court may continue
  | postponementNotNecessary           -- s. 8: Court may continue
  | postponementNecessary              -- s. 7: special conditions and postponement necessary
  deriving DecidableEq, Repr

/-- Whether the s. 8 period for certifying has run out: the authority `"fails to certify ...
within two months"` (soldier resident in the Court's district) `"or, in any other case, within
three months from the date of the issue of the notice"`. The failure is complete only when the
whole period has elapsed, hence the strict inequality: with whole-month counters (any part of a
month counting as a further month) the second month is still running at `noticeMonth + 2`, and
the Court's power arises from `noticeMonth + 3` (respectively `+ 4`). -/
def slCertWaitExpired (noticeMonth currentMonth : Nat) (residentInCourtDistrict : Bool) : Bool :=
  decide (noticeMonth + (if residentInCourtDistrict then 2 else 3) < currentMonth)

/-- Whether the Court `"may, if it thinks fit, continue the proceeding"` under s. 8. It may do so
at once, without waiting, where the prescribed authority certifies that the soldier is not
serving under special conditions or that postponement is not necessary; and, where no
certificate is received, once the two- or three-month period has run out. A certificate that
postponement is necessary takes the case to s. 7, under which the Court `"shall thereupon
postpone the proceeding"`. -/
def slCourtMayContinue (cert : SlCertificate) (noticeMonth currentMonth : Nat)
    (residentInCourtDistrict : Bool) : Bool :=
  match cert with
  | .notServingUnderSpecialConditions => true
  | .postponementNotNecessary         => true
  | .postponementNecessary            => false
  | .noneReceived => slCertWaitExpired noticeMonth currentMonth residentInCourtDistrict

/-- **Section 8 routes:** a certificate that the soldier is not serving under special conditions,
or that postponement is not necessary, lets the Court continue immediately (even in the month of
the notice); a certificate of necessity bars continuing however long ago the notice issued; and
with no certificate the Court must wait out the full two (or three) months. -/
theorem sl_s8_court_may_continue (t : Nat) (resident : Bool) :
    slCourtMayContinue .notServingUnderSpecialConditions t t resident = true ∧
    slCourtMayContinue .postponementNotNecessary t t resident = true ∧
    slCourtMayContinue .postponementNecessary t (t + 100) resident = false ∧
    slCourtMayContinue .noneReceived t (t + 2) true = false ∧
    slCourtMayContinue .noneReceived t (t + 3) true = true ∧
    slCourtMayContinue .noneReceived t (t + 3) false = false ∧
    slCourtMayContinue .noneReceived t (t + 4) false = true :=
  ⟨rfl, rfl, rfl,
   decide_eq_false (Nat.lt_irrefl (t + 2)), decide_eq_true (Nat.lt_succ_self (t + 2)),
   decide_eq_false (Nat.lt_irrefl (t + 3)), decide_eq_true (Nat.lt_succ_self (t + 3))⟩

/-- Leave postponement qualification under s. 9: ordinary leave ≤ 2 months, or sick leave ≤ 3
months (proceeding to special service upon expiry). -/
def slLeavePostponementQualifies (isSickLeave : Bool) (leaveMonths : Nat) : Bool :=
  decide (0 < leaveMonths) && decide (leaveMonths ≤ (if isSickLeave then 3 else 2))

/-- Base 90-day set-aside application clock under s. 10(2): runs from `decreeDay` if summons/
notice was duly served, else from `knowledgeDay`. (Limitation Act, 1908 s. 5 sufficient-cause
condonation expressly applies in addition to this base clock.) -/
def slSetAsideClockStart (decreeDay knowledgeDay : Nat) (summonsDulyServed : Bool) : Nat :=
  if summonsDulyServed then decreeDay else knowledgeDay

def slSetAsideTimely (decreeDay knowledgeDay appDay : Nat) (summonsDulyServed : Bool) : Bool :=
  withinWindow (slSetAsideClockStart decreeDay knowledgeDay summonsDulyServed) appDay 90

/-- Total days excluded from limitation under s. 11: special-service days PLUS (if soldier died
while so serving) death-to-official-intimation days; zero for pre-emption proceedings unless
within a notified agricultural/village immovable-property area. -/
def slExcludedDays (specialServiceDays deathToIntimationDays : Nat)
    (diedWhileServing isPreemption notifiedAgriPreemptionArea : Bool) : Nat :=
  if isPreemption && !notifiedAgriPreemptionArea then 0
  else specialServiceDays + (if diedWhileServing then deathToIntimationDays else 0)

/-- Timeliness of a suit, appeal, or application after s. 11 exclusion:
`elapsedDays - excludedDays ≤ baseLimitDays`. -/
def slLimitationTimelyWithExclusion (elapsedDays baseLimitDays excludedDays : Nat) : Bool :=
  decide (elapsedDays - excludedDays ≤ baseLimitDays)

/-- **Soldiers' Litigation clocks (2/3 mo certificate wait, 2/3 mo leave, 90d set-aside) and
s. 11 pre-emption exclusion carve-out.** -/
theorem sl_clocks_setaside_and_preemption (t : Nat) :
    slCertWaitExpired t (t + 2) true = false ∧
    slCertWaitExpired t (t + 3) true = true ∧
    slCertWaitExpired t (t + 3) false = false ∧
    slCertWaitExpired t (t + 4) false = true ∧
    slLeavePostponementQualifies false 2 = true ∧
    slLeavePostponementQualifies false 3 = false ∧
    slLeavePostponementQualifies true 3 = true ∧
    slLeavePostponementQualifies true 4 = false ∧
    slSetAsideTimely t (t + 50) (t + 90) true = true ∧
    slSetAsideTimely t (t + 50) (t + 91) true = false ∧
    slSetAsideTimely t (t + 50) (t + 140) false = true ∧
    slSetAsideTimely t (t + 50) (t + 141) false = false ∧
    slExcludedDays 120 30 true true false = 0 ∧
    slExcludedDays 120 30 true true true = 150 ∧
    slExcludedDays 120 30 false false false = 120 := by
  have h90 := withinWindow_boundary t 90
  have hkn := withinWindow_boundary (t + 50) 90
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · exact decide_eq_false (Nat.lt_irrefl (t + 2))
  · exact decide_eq_true (Nat.lt_succ_self (t + 2))
  · exact decide_eq_false (Nat.lt_irrefl (t + 3))
  · exact decide_eq_true (Nat.lt_succ_self (t + 3))
  · unfold slSetAsideTimely slSetAsideClockStart; exact h90.1
  · unfold slSetAsideTimely slSetAsideClockStart; exact h90.2
  · unfold slSetAsideTimely slSetAsideClockStart
    change withinWindow (t + 50) (t + 140) 90 = true
    have heq : t + 140 = (t + 50) + 90 := by rw [Nat.add_assoc]
    rw [heq]; exact hkn.1
  · unfold slSetAsideTimely slSetAsideClockStart
    change withinWindow (t + 50) (t + 141) 90 = false
    have heq : t + 141 = (t + 50) + 90 + 1 := by rw [Nat.add_assoc, Nat.add_assoc]
    rw [heq]; exact hkn.2

/-- **Section 11 limitation-exclusion guarantee:** (1) excluding `excl` days never turns a timely
proceeding untimely; and (2) `baseLimit + excl` elapsed days remains timely after excluding
`excl` days. -/
theorem sl_exclusion_extends_limitation (elapsed baseLimit excl : Nat) :
    (elapsed ≤ baseLimit → slLimitationTimelyWithExclusion elapsed baseLimit excl = true) ∧
    slLimitationTimelyWithExclusion (baseLimit + excl) baseLimit excl = true := by
  refine ⟨?_, ?_⟩
  · intro hle
    unfold slLimitationTimelyWithExclusion
    exact decide_eq_true (Nat.le_trans (z_sub_le elapsed excl) hle)
  · unfold slLimitationTimelyWithExclusion
    rw [z_add_sub_cancel]
    exact decide_eq_true (Nat.le_refl baseLimit)

/-! ## 12. Pakistan Essential Services (Maintenance) Act, 1952 (LIII of 1952) -/

def pesScopeText : StatutoryText :=
  { act := "Pakistan Essential Services (Maintenance) Act, 1952 (LIII of 1952)"
    citation := "ss. 2 and 3(1)-(2)(a)"
    pdfFile := pesPdf
    pdfPage := 2
    verbatim := "“employment” includes employment of any nature whether paid or unpaid, and whether in or out of Pakistan. | 3. Employment to which this Act applies.____ (1) This Act shall apply to every employment under the Federal Government, and, subject to the provisions of subsection (2), to any employment or class of employment which the Federal Government may, by notification in the official Gazette, declare to be an employment or class of employment to which this Act applies. | (2) No declaration under sub-section (1) shall be made in respect of any employment or class of employment unless the Federal Government is of opinion that such employment or class of employment is essential : (a) for securing the defence or the security of Pakistan or any part thereof, or" }

def pesDeclarationCeilingText : StatutoryText :=
  { act := "Pakistan Essential Services (Maintenance) Act, 1952 (LIII of 1952)"
    citation := "s. 3(2)(b) and s. 3(3)"
    pdfFile := pesPdf
    pdfPage := 3
    verbatim := "(b) for the maintenance of such supplies or services as relate to any of the matters with respect to which the Central Legislature has power to make laws and are essential to the life of the community. | (3) A declaration under sub-section (1) shall remain in force for a period of six months which the Federal Government may, by notification in the official Gazette, extend for further periods not exceeding six months at any time." }

/-- Whether a declaration under s. 3(1)-(2) has a valid statutory basis: Federal Govt opinion
that the employment is essential for defence/security OR Central-Legislature essential supplies
and services. -/
def pesDeclarationGroundValid (essentialForDefenceOrSecurity
    essentialForCentralSuppliesOrServices : Bool) : Bool :=
  essentialForDefenceOrSecurity || essentialForCentralSuppliesOrServices

/-- Base declaration validity clock under s. 3(3): 6 months. -/
def pesDeclarationActiveBase (declMonth currMonth : Nat) : Bool :=
  withinWindow declMonth currMonth 6

/-- Lawfulness of a single Gazette extension under s. 3(3): positive duration not exceeding
6 months at any one time. -/
def pesExtensionDurationLawful (extMonths : Nat) : Bool :=
  decide (0 < extMonths) && decide (extMonths ≤ 6)

/-- Maximum total duration (months) of an essential-services declaration after `numExtensions`
lawful extensions under s. 3(3): `6 + 6 * numExtensions`. -/
def pesMaxTotalDurationMonths (numExtensions : Nat) : Nat :=
  6 + 6 * numExtensions

/-- **Essential Services declaration 6-month base ceiling & 6-month extension cap.** -/
theorem pes_declaration_and_extension_clocks (t : Nat) :
    pesDeclarationGroundValid false false = false ∧
    pesDeclarationGroundValid true false = true ∧
    pesDeclarationGroundValid false true = true ∧
    pesDeclarationActiveBase t (t + 6) = true ∧
    pesDeclarationActiveBase t (t + 7) = false ∧
    pesExtensionDurationLawful 0 = false ∧
    pesExtensionDurationLawful 6 = true ∧
    pesExtensionDurationLawful 7 = false ∧
    pesMaxTotalDurationMonths 0 = 6 ∧
    pesMaxTotalDurationMonths 1 = 12 := by
  have h6 := withinWindow_boundary t 6
  exact ⟨rfl, rfl, rfl, h6.1, h6.2, rfl, rfl, rfl, rfl, rfl⟩

/-- **Bounded cumulative duration:** if a declaration is extended by `k` periods each of length
`e ≤ 6`, its total duration `6 + k * e` never exceeds `pesMaxTotalDurationMonths k`. -/
theorem pes_cumulative_extensions_bounded (k : Nat) {e : Nat} (he : e ≤ 6) :
    6 + k * e ≤ pesMaxTotalDurationMonths k := by
  unfold pesMaxTotalDurationMonths
  rw [Nat.mul_comm 6 k]
  exact Nat.add_le_add_left (z_mul_le_mul_left k he) 6

def pesExplanationsAndPenaltyText : StatutoryText :=
  { act := "Pakistan Essential Services (Maintenance) Act, 1952 (LIII of 1952)"
    citation := "s. 5(1) Explanations 1-2, s. 6(1A), and s. 7(1)"
    pdfFile := pesPdf
    pdfPage := 4
    verbatim := "Explanation 1.___The fact that a person apprehends that by continuing in his employment he will be exposed to increased physical danger is not a reasonable excuse within the meaning of clause (b). | Explanation 2. ___A person abandons his employment within the meaning of clause (b) who, notwithstanding that it is an express or implied term of his contract of employment that he may terminate his employment on giving notice to his employer of his intention to do so, so terminates his employment without the previous consent of his employer. | the Federal Government may direct that they shall be deemed to have taken effect on such day, not preceding the day on which such rules were made or direction were given, as the Federal Government may specify. | 7. Penalties and procedure.___ (1) Any person found guilty of an offence under this Act shall be punishable with imprisonment for a term which may extend to one year and shall also be liable to a fine." }

def pesCorporateCognizanceForumText : StatutoryText :=
  { act := "Pakistan Essential Services (Maintenance) Act, 1952 (LIII of 1952)"
    citation := "s. 7(2)-(5)"
    pdfFile := pesPdf
    pdfPage := 5
    verbatim := "(2) Where the person accused of an offence under this Act is a Company or other body corporate, every director, manager, secretary or other officer thereof shall, unless he proves that the offence was committed without his knowledge or that he exercised due diligence to prevent the commission of the offence, be liable to the punishment provided for the offence. | (3) No court shall take cognizance of any offence under this Act except upon complaint in writing made by a servant of any Government in Pakistan authorised in this behalf by the Federal Government. | (4) Notwithstanding anything contained in the Code of Criminal Procedure, 1898 (V of 1898), an offence under this Act shall be cognizable. | (a) no Magistrate other than a Magistrate of the first class the first class shall try an offence under this Act; and | (b) a Magistrate trying an offence under this Act shall have power to try such offence summarily in accordance with the procedure laid down for summary trial in the said Code." }

/-- An excuse put forward for abandoning or absenting from employment under s. 5(1)(b). -/
inductive PesExcuse where
  /-- Apprehension of exposure to increased physical danger by continuing in the employment:
  by Explanation 1 this `"is not a reasonable excuse"`. -/
  | apprehendedIncreasedPhysicalDanger
  /-- Any other excuse, with the Court's finding whether it is reasonable. -/
  | other (foundReasonable : Bool)
  deriving DecidableEq, Repr

/-- Whether a single excuse counts as a reasonable excuse. -/
def PesExcuse.counts : PesExcuse → Bool
  | .apprehendedIncreasedPhysicalDanger => false
  | .other foundReasonable              => foundReasonable

/-- Whether the person has a reasonable excuse within s. 5(1)(b): at least one of the excuses put
forward counts. Explanation 1 only denies that fear of increased physical danger is itself a
reasonable excuse; it does not cancel an independent excuse that is reasonable, so such an
excuse succeeds whether or not fear of danger was also present. -/
def pesReasonableExcuseValid (excuses : List PesExcuse) : Bool :=
  excuses.any PesExcuse.counts

/-- **Fear of danger neither supplies nor destroys a reasonable excuse (s. 5(1) Explanation 1):**
adding it to any set of excuses leaves the outcome unchanged. -/
theorem pes_fear_of_danger_is_neutral (excuses : List PesExcuse) :
    pesReasonableExcuseValid (.apprehendedIncreasedPhysicalDanger :: excuses) =
      pesReasonableExcuseValid excuses :=
  rfl

/-- Under s. 5(1) Explanation 2, terminating employment on contractual notice still constitutes
unlawful abandonment unless the employer gave previous consent. -/
def pesContractualTerminationIsAbandonment (previousEmployerConsent : Bool) : Bool :=
  !previousEmployerConsent

/-- Lawfulness of specified deemed effective date under s. 6(1A): must NOT precede the day on
which the rules were made or directions were given (`madeDay ≤ effectiveDay`). -/
def pesRuleEffectiveDateLawful (madeDay effectiveDay : Nat) : Bool :=
  decide (madeDay ≤ effectiveDay)

/-- Section 7(1) penalty band: imprisonment up to 12 months (1 year) mandatory, AND also liable
to a fine (no express rupee ceiling — PPC s. 63 non-excessiveness applies via General Clauses
Act s. 25). -/
def pesSec7PenaltyBand : SentenceBand :=
  { maxTermMonths := 12, minFineRs := 1, maxFineRs := none,
    mode := .imprisonmentMandatoryFineLiable }

/-- Corporate officer liability under s. 7(2): liable UNLESS proves (a) offence committed
without his knowledge OR (b) he exercised due diligence to prevent its commission. -/
def pesCorporateOfficerLiable (provedWithoutKnowledge provedDueDiligence : Bool) : Bool :=
  !provedWithoutKnowledge && !provedDueDiligence

/-- Mandatory cognizance gate under s. 7(3): complaint must be (1) in writing, (2) made by a
servant of any Government in Pakistan, AND (3) authorised in this behalf by the Federal
Government. -/
def pesCognizancePermitted (complaintInWriting madeByGovtServant
    authorisedByFederalGovt : Bool) : Bool :=
  complaintInWriting && madeByGovtServant && authorisedByFederalGovt

/-- Magistrate class for s. 7(5)(a) forum exclusivity. (Note printer duplication
`"the first class the first class"` on p. 5 of the primary PDF.) -/
inductive MagistrateClass where
  | firstClass
  | secondClass
  | thirdClass
  deriving DecidableEq, Repr

def pesCompetentMagistrate (mc : MagistrateClass) : Bool :=
  mc == .firstClass

/-- **Essential Services explanations, non-retroactivity floor, s. 7(1) 1-year band, corporate
officer defences, s. 7(3) written-complaint cognizance gate, and First-Class Magistrate forum.** -/
theorem pes_offences_penalty_cognizance_and_forum :
    pesReasonableExcuseValid [.apprehendedIncreasedPhysicalDanger] = false ∧
    pesReasonableExcuseValid [.apprehendedIncreasedPhysicalDanger, .other true] = true ∧
    pesReasonableExcuseValid [.other true] = true ∧
    pesReasonableExcuseValid [.other false] = false ∧
    pesReasonableExcuseValid [] = false ∧
    pesContractualTerminationIsAbandonment false = true ∧
    pesContractualTerminationIsAbandonment true = false ∧
    pesRuleEffectiveDateLawful 100 100 = true ∧
    pesRuleEffectiveDateLawful 100 99 = false ∧
    lawfulSentence pesSec7PenaltyBand 12 0 0 = true ∧
    lawfulSentence pesSec7PenaltyBand 12 0 50000 = true ∧
    lawfulSentence pesSec7PenaltyBand 13 0 0 = false ∧
    lawfulSentence pesSec7PenaltyBand 0 0 50000 = false ∧
    pesCorporateOfficerLiable false false = true ∧
    pesCorporateOfficerLiable true false = false ∧
    pesCorporateOfficerLiable false true = false ∧
    pesCognizancePermitted true true true = true ∧
    pesCognizancePermitted false true true = false ∧
    pesCognizancePermitted true false true = false ∧
    pesCognizancePermitted true true false = false ∧
    pesCompetentMagistrate .firstClass = true ∧
    pesCompetentMagistrate .secondClass = false ∧
    pesCompetentMagistrate .thirdClass = false := by
  decide +kernel

/-- **Section 7(3) cognizance gate is strictly conjunctive:** an oral complaint or an
unauthorised complainant never confers cognizance on any Court. -/
theorem pes_cognizance_requires_all_three (w g a : Bool) :
    pesCognizancePermitted w g a = true → w = true ∧ g = true ∧ a = true := by
  intro h
  unfold pesCognizancePermitted at h
  exact ⟨z_and_left (z_and_left h), z_and_right (z_and_left h), z_and_right h⟩

/-- **Section 7(1) mandatory imprisonment and 12-month cap:** a fine-only sentence (no term) or
any term exceeding 12 months, by whole months or by days beyond the twelfth month, is unlawful
under s. 7(1). -/
theorem pes_s7_mandatory_imprisonment_and_cap (fineRs d : Nat) {m : Nat} (hgt : 12 < m) :
    lawfulSentence pesSec7PenaltyBand 0 0 fineRs = false ∧
    lawfulSentence pesSec7PenaltyBand m d fineRs = false ∧
    lawfulSentence pesSec7PenaltyBand 12 1 fineRs = false := by
  refine ⟨rfl, ?_, rfl⟩
  unfold lawfulSentence
  show (termWithinBand pesSec7PenaltyBand m d && _) = false
  rw [(termWithinBand_ceiling pesSec7PenaltyBand m d).1 hgt]
  rfl


end Statutes.ConstitutionalOfficesAndClassicActs
