import Statutes.Source

/-! # Trade, Special Economic Zones, Professional Accounting, Plant Variety, Statistics, Energy Efficiency, and Disaster Management Statutes

Exact, zero-axiom formalization of statutory protection terms, tax-holiday and customs-exemption
windows, safeguard-duty duration caps and re-application cooling-off rules, professional council
governance/quorums/terms, procedural and appeal clocks, and criminal/regulatory penalty bands
across ten major federal statutes, verified directly against the official primary-source PDFs in
`src-data/pdfs/`:

1. **Special Economic Zones Act, 2012 (XX of 2012, updated through Act XLV of 2016 and Act XXXIV
   of 2026)** — Board of Approvals (50% quorum, ≥ 2 meetings/yr, simple majority of present &
   voting, 3-yr provincial-nominee tenure), Approvals Committee (≥ Additional Secretary federal
   reps, 2 co-opted 3-yr members), Federal SEZ Authority (7 federal Secretaries or ≥ BPS-21
   nominees, 2 private & provincial members with ≥ 10 yrs experience), multi-developer gate
   (> 1,000 acres AND ≥ 500 acres per developer), zone approval criteria (≥ 50 acres, ≤ 30%
   amenities/infrastructure/residential/labour colonies, ≤ 50-yr public-land lease unless extended
   by the competent forum, ≤ 6-month
   construction start / developer approvals, ≤ 24-month regular operations, ≥ 6 months of actual
   business operations before land title registration, no real estate), annual review & bi-annual BOA reporting,
   interim administrator cap (≤ 1 month, ≤ 7-day BOA referral, ≤ 15-day BOA decision), 1-yr
   zero-point utilities clock (default, displaceable by the development agreement), 5-yr SEZ /
   1-yr enterprise economic impact assessments, one-time
   customs-duty exemption excluding PCT Chapter 87 (for setting up / installation only), **5-year**
   developer income-tax holiday from
   agreement signing (developer benefits default unless the development agreement provides
   otherwise), **10-year or 30 June 2035 (whichever earlier)** zone-enterprise income-tax
   holiday (new entrants only), and SEZ Appellate Tribunal (3 members, ≥ 20 / ≥ 10 yrs experience,
   3-yr renewable term, retirement caps 68 / 62, **mandatory** ≤ 3-month decision clock, ≤ 60-day
   Supreme Court appeal).
2. **Safeguard Measures Ordinance, 2002 (XXXI of 2002, updated through Act XV of 2015)** —
   15-day interested-party participation clock, investigation schedule (4 + 2 = 6 months final;
   45 + 15 = 60 days provisional determination), **200-day** provisional safeguard duty ceiling,
   Federal Government decision clocks (≤ 15 days provisional, ≤ 15 days withdrawal on negative
   final determination, ≤ 30 days definitive), developing-country Member de minimis rule (≤ 3%
   individual exemption overridden when individual < 3% developing suppliers collectively exceed 9%),
   3-year representative-average quota floor & non-extension of alternative-allocation quotas,
   duration ceilings (**≤ 4 years** initial incl. provisional, **≤ 6 years** extension, **≤ 10 years**
   total developing-country ceiling), progressive liberalisation (> 1 year), mid-term review
   (> 3 years, measured month-exactly, ≤ mid-term, 4 + 2 = 6 months conclusion, ≤ 30-day decision), extension application
   deadline (≥ 4 months before initial expiry), re-application cooling-off (≥ max(2 years,
   earlierDuration / 2) for post-1-Jan-1995 measures; short-measure exception ≤ 180 days after
   ≥ 1 year if applied ≤ 2 times in preceding 5 years), and 2-year removal-of-difficulties sunset.
3. **Plant Breeders' Rights Act, 2016 (L of 2016)** — novelty grace periods (≤ 1 year in Pakistan;
   abroad ≤ 6 years for trees/vines, ≤ 4 years for all other plants), 5-year post-retirement
   cooling-off for public-sector breeders (whole-year and date-exact forms), ≤ 3-month acceptance
   after the Registrar's inquiry, opposition pipeline (4-month
   opposition + 2-month forwarding + 2-month counter-statement from the applicant's receipt;
   8 months assumes immediate receipt; deemed abandonment on default),
   certificate protection terms (**25 years** for trees & vines, **20 years** for all other plants
   from filing date), 12-month Registrar revocation window (with pending-court leave guard),
   60-day denomination-alteration opposition, compulsory licenses (after 3 years from grant,
   ≤ 5-year duration), 3-year infringement suit limitation with notice gate and ≥ loss damages
   floor, 2-year transitional application window with elapsed-years term reduction (earliest of
   registration/release/commercialization convention), ≥ 40%
   research-scientist royalty floor (no positivity requirement), and 60-day High Court appeal.
4. **Seed Act, 1976 (XXIX of 1976, updated through Act VII of 2015 and Act XXXVI of 2024)** —
   National Seed Development and Regulatory Authority (Chairperson ≥ 10 yrs agriculture experience,
   3 + 2 = 5-yr term, meetings at least monthly (≥ 12/yr derived annual lower bound only), quorum =
   Chairperson + simple majority of members),
   Board of Governors (3 + 2 = 5-yr non-ex-officio term, 4 provincial experts incl. ≥ 1 Agriculture
   University VC, 4 progressive farmers, 3 seed associations), ≤ 5-year grower registration,
   ≤ 30-day Inspector stop-disposal order, 3 representative samples (save special cases provided by
   rules), ≥ 2-crop-season multi-location
   & GM biosafety trials (with no-terminator affidavit & NBC certificate), 5-year seed business
   registration & renewal (Rs. 1,000/month late surcharge; deemed cancellation at 6 months past
   expiry, 3 years inactivity, or a finding of violation of the Act), seed dealer licence
   (1-yr provisional without training, ≤ 3-month
   Provincial Govt decision, 3-yr regular/renewal), conjunctive s. 23 criminal penalties (fine
   **Rs. 500,000 to Rs. 2,000,000** AND imprisonment ≥ 3 months first offence / a positive term up
   to 24 months for subsequent offences), 30-day appeals to Authority and to 3-member Seed Tribunal (5-year
   non-renewable term, ≤ 90-day disposal from first hearing).
5. **Chartered Accountants Ordinance, 1961 (X of 1961, updated through Ord. XV of 1983)** —
   1 July–30 June financial year, ≤ Rs. 500 registration fee cap, F.C.A. fellowship eligibility
   (≥ 5 yrs practice OR ≥ 10 yrs associate with exact 2:1 non-practicing conversion), ≥ 21 minimum
   age, ICAP Council (≥ 12 elected of ≥ 5 yrs standing across 2 constituencies × 2 zones with ≥ 1
   per zone + ≤ 4 Federal Govt nominees; 4-yr duration, pre-1983 3-yr proviso; President/VP 1-yr
   term capped at 3 consecutive years, holding over until successors are elected; 3 consecutive
   absences without sufficient excuse, as declared by the Council, vacate a seat; 6-month casual-vacancy
   election bar; quorum delegated to bye-laws), 30-day election dispute reference, 5-year
   restoration arrears cap, Schedule I vs Schedule II disciplinary split (Council capped at
   Rs. 1,000 fine and ≤ 5-yr removal; > 5 yrs / permanent / Schedule II referred to High Court),
   60-day High Court appeal, and criminal penalties (1st conviction fine ≤ Rs. 1,000; subsequent
   ss. 21/22/24 prison ≤ 6 months or fine ≤ Rs. 5,000 or both; s. 23 companies fine-only
   ≤ Rs. 1,000 / ≤ Rs. 5,000 with Management Consultants carve-out).
6. **Cost and Management Accountants Act, 1966 (XIV of 1966, updated through Act LXX of 1976)** —
   3-year transitional foreign exam/training window, F.C.M.A. fellowship (≥ 5 continuous years
   associate incl. immediately prior dissolved-company service), ≥ 21 minimum age, ICMAP Council
   (1st President of dissolved company + ≤ 8 elected fellows + ≤ 4 Federal Govt nominees → ≤ 13
   seats; 3-yr duration; 4 honorary office bearers elected within 1 month else Govt appoints;
   3 consecutive unexcused absences declared by the Council vacate a seat; quorum delegated to
   regulations), 30-day election dispute
   requiring ≥ 5 attending-member supporters, Standing Committees (5-member Executive Committee,
   3-member Disciplinary Committee), 30 November annual audited accounts deadline (independent CA
   auditor), and criminal penalties (ss. 21 & 22: 1st ≤ Rs. 1,000, subseq ≤ 6 months or
   ≤ Rs. 5,000 or both with university carve-out; ss. 23 & 24: fine-only ≤ Rs. 1,000 / ≤ Rs. 5,000).
7. **Trade Organizations Act, 2013 (II of 2013, updated through Act XXVII of 2022 and Acts IV &
   XVIII of 2025)** — Regulator ≥ BPS-20, small business/industry numeric thresholds (< 20
   employees, Rs. 2M–20M annual turnover, ≤ Rs. 1M annual utility bills, non-provincial,
   multi-province), licensing caps (≤ 1 Federation; ≤ 2 all-Pakistan sector associations with
   mandatory small-business slot), 5-year licence validity & renewal (90 days prior to expiry,
   ≤ 30-day extension), cancellation / ≤ 3-year debarment / 2-year below-threshold membership /
   1-year de novo cooling-off (earlier if cancelled solely for late renewal), FPCCI enrolment
   30 + 30 + 30-day pipeline (assuming immediate referral to the Regulator) alongside the
   independent s. 7(1)(b) one-calendar-month cancellation clock, voting waiting periods (2 yrs
   FPCCI / new members; 1 yr for old members re-enrolled after discontinuance for nonpayment of
   subscription dues + dues paid), **2-year** office-bearers tenure (from 1 Jan FPCCI / 1 Oct others;
   Executive Committee rules delegated under s. 11(2)), 30-day election annulment complaint,
   ≤ 6-month supersession & Administrator caps, 5-year conviction office bar, 3-tier appeal ladder
   (14 days Admin→Regulator, 14 days Regulator→Secretary, 30 days Secretary→High Court on question
   of law), ≤ Rs. 100,000 penalty ceiling, and 6-month transitional order window.
8. **General Statistics (Reorganization) Act, 2011 (XIV of 2011)** — Governing Council (≥ 7
   baseline: 3 ex-officio + 4 private, adjustable; 3 + 3 = 6-yr max non-ex-officio tenure;
   quarterly meetings ≥ 4/yr; requisition by Chair or ≥ 2 members; fixed quorum 3; majority of
   members present + presiding casting vote), Chief Statistician (5-yr renewable term, age 65, ≥ 20 yrs exp incl.
   ≥ 5 yrs senior management), 5 Functional Members (4-yr renewable term, age 65, ≥ 15 yrs exp
   incl. ≥ 5 yrs senior management), confidentiality (incl. s. 30(1) contractual joint collectors
   and the s. 28(2) research-findings acknowledgement duty) / defence exclusion / ≥ loss crop-cutting
   compensation floor, criminal penalties (s. 46 individuals ≤ Rs. 50,000 + ≤ Rs. 200/day OR
   ≤ 6 months OR both; s. 47 companies ≤ Rs. 500,000 + ≤ Rs. 25,000/day with due-diligence proviso;
   s. 48 desertion/impersonation/disclosure ≤ 6 months OR ≤ Rs. 25,000 strictly disjunctive,
   non-empty sentence), and
   30-day appeal clock.
9. **National Energy Efficiency and Conservation Act, 2016 (XXX of 2016)** — NEECA Board (23
   enumerated seats incl. 5 private of which 3 full-time paid; 3-yr × 2-term lifetime cap = 6 yrs;
   ≥ 3 meetings/yr; ≥ 1/3 quorum of members present → ≥ 8 of 23; majority of members present and
   voting + casting vote), Managing Director (≥ 10 yrs
   energy-project experience, 3-yr renewable term, age cap 65), Rs. 1 billion initial seed grant,
   appliance prohibition moratorium (6 months base + ≤ 6 months extension = 6–12 months), Energy
   Saving Certificate trading partition (issuance discretionary), energy-audit enforcement (notice
   with reasonable time, then second audit OR prescribed remedial measures) with Board-determined
   fines, Energy Conservation Tribunal (3 members incl. ≥ 1 technical; quorum = Chair + ≥ 1 member;
   Chair tie-break on 1–1 split; both readings of `"including the Chairperson"`; ≤ 30-day appeal to Tribunal, preferably ≤ 90-day disposal, ≤ 30-day
   High Court appeal), non-renewable ≤ 5-year exemption cap, 6-month ENERCON absorption option, and
   1-year removal-of-difficulty sunset.
10. **National Disaster Management Act, 2010 (XXIV of 2010)** — retrospective commencement on
    17 August 2007 (enacted 11 December 2010), NDMC (14 + numProvinces ex-officio seats + PM
    appointees; meetings "as and when necessary", no statutory quorum; emergency Chairperson
    ex-post ratification), District Authority 4-seat ex-officio default, annual review & update of
    National/Provincial/District Plans & annual reports, emergency procurement tender waiver (s. 32),
    Chapter X offences (ss. 33–36, all fines uncapped: ordinary obstruction ≤ 1 yr / fine / both;
    life-endangering obstruction ≤ 2 yrs / fine / both; false claim ≤ 2 yrs / fine / both; false
    warning ≤ 1 yr OR fine strictly disjunctive; officer duty failure ≤ 1 yr OR fine strictly
    disjunctive with written-permission / lawful-excuse defense), and 30-day requisition
    compensation challenge clock.

### Notable Primary-Source Findings & Statutory Anomalies Verified Directly in the PDFs
* **SEZ Act, 2012 (amended through Act XXXIV of 2026):** Developer income-tax holiday is **5 years**
  (reduced from 10 to 5 by Act XLV of 2016), NOT 10 years; zone enterprise income-tax holiday is
  10 years **or until 30 June 2035, whichever is earlier** (subs. Act XXXIV of 2026). The 2026
  amendment also added the > 1,000 / ≥ 500-acre multi-developer rule, Federal SEZ Authority, and
  SEZ Appellate Tribunal with an explicitly mandatory 3-month decision clock.
* **Safeguard Measures Ordinance, 2002:** The PDF header prints `[20th July, 2022]` (printer typo
  for `2002`). Three internal cross-reference slips appear in the enacted text: s. 19(1) & (3)(b)
  cite s. 17 instead of s. 18; s. 30(6) cites s. 34 instead of s. 35; and s. 32 proviso cites s. 36
  instead of s. 35. Pakistan adopts the WTO developing-country **10-year** maximum duration cap.
* **Plant Breeders' Rights Act, 2016:** Section 41 sets **no statutory penalty ceilings** in the
  Act (`"shall be prescribed"`). Section 45(1) proviso cites `"sub-section (4) of section 13"`
  (legal representatives) instead of s. 13(5) (public-sector institutes).
* **Seed Act, 1976 (amended through Act XXXVI of 2024):** The 2024 Act replaced the National Seed
  Council with the National Seed Development and Regulatory Authority and Board of Governors,
  created Seed Tribunals, and enacted a strict **conjunctive** penalty band in s. 23 (fine
  Rs. 500,000–2,000,000 AND imprisonment ≥ 3 months first offence / a positive term up to
  24 months subsequent).
  Lab analysis in s. 22(1) fixes no numeric day-clock (`"as soon as may be"`).
* **ICAP 1961 vs ICMAP 1966:** Unqualified signing under s. 24(2) carries up to 6 months'
  imprisonment on subsequent conviction under ICAP, but **fine only** (≤ Rs. 5,000) under ICMAP.
  ICAP Council serves 4 years (≥ 12 elected); ICMAP Council serves 3 years (≤ 8 elected, ≤ 13 total)
  and requires ≥ 5 attending-member supporters for election disputes. ICMAP has no statutory
  disciplinary ceiling or High Court appeal clock in the Act itself. ICAP PDF prints `"5. Sanction
  to prosecute"` for s. 25.
* **Trade Organizations Act, 2013 (amended through Acts IV & XVIII of 2025):** Office-bearer tenure
  is **2 years** (Act XXVII of 2022); Executive Committee composition, rotation, and women-seat
  quotas are delegated to prescribed rules under s. 11(2). Section 7(5) erroneously cites s. 24
  (fees) instead of s. 25 (penalties).
* **NEECA Act, 2016:** Section 18 fixes **no statutory rupee ceiling** (`"as determined by the
  Board from time to time"`). Tribunal disposal (s. 19(15), 90 days) is explicitly directory
  (`"preferably"`), contrasting with SEZ Appellate Tribunal's mandatory 3-month clock.
* **NDMA Act, 2010:** Section 32 is **emergency procurement**, not a penalty provision; Chapter X
  penalties are ss. 33–36, with **no separate misappropriation offence**, uncapped fines across all
  four offences, and strictly disjunctive `"or with fine"` (without `"or with both"`) in ss. 35–36.
  Section 36's heading mentions `"connivance"` absent from its operative body text.

Every formalized rule is anchored directly beneath its verbatim `StatutoryText` checked against
the official PDF with `--strict-order`. All hand-written public theorems are kernel-checked with
zero axioms (`#print axioms` reports `does not depend on any axioms`). -/

namespace Statutes.TradeProfessionsAndScience

private def sezPdf : String :=
  "pdfs/administrator7e37c324f9824083835cd0079ba3e12a-e8aafdd1eeb8.pdf"

private def safeguardPdf : String :=
  "pdfs/administratorf8c9b08c6acdb6c6b70792952eb16a99-e3d4f6d27e74.pdf"

private def pbrPdf : String :=
  "pdfs/administrator28c37219332550294c7a172a30c3cb7a-028d947ce912.pdf"

private def seedPdf : String :=
  "pdfs/administrator7e29dd4c518f15a058c2110713f9d92c-0f148da0e83d.pdf"

private def caPdf : String :=
  "pdfs/administratorb6470b8aab4926f2943e7870919a09bc-e13cc946ef83.pdf"

private def cmaPdf : String :=
  "pdfs/administratora6831a1472047810612c3e268cf4968a-116cbb1b93cc.pdf"

private def tradeOrgPdf : String :=
  "pdfs/administrator706a192eb2a2f11e994e68c3d3653651-e3a2d9ed65c3.pdf"

private def statsPdf : String :=
  "pdfs/administrator78e972f2acf60186ca87db2af596bc78-b7c7182c8bd9.pdf"

private def neecaPdf : String :=
  "pdfs/administrator72690ea49dc3e3ef43e381e5ee165e0d-56dca0fa0b33.pdf"

private def ndmaPdf : String :=
  "pdfs/administratorff82dc9de8f78899b91a3be45e90b1cb-904b622c318b.pdf"

/-! ## 0. Shared Constructive Zero-Axiom Helpers & Common Types -/

/-- Simple calendar date `(year, month, day)` for statutory cutoffs, sunsets, and fiscal years. -/
structure CalDate where
  year  : Nat
  month : Nat
  day   : Nat
  deriving Repr, DecidableEq

/-- Lexicographic chronological order `d1 ≤ d2` on calendar dates. -/
def CalDate.onOrBefore (d1 d2 : CalDate) : Prop :=
  d1.year < d2.year ∨
  (d1.year = d2.year ∧ d1.month < d2.month) ∨
  (d1.year = d2.year ∧ d1.month = d2.month ∧ d1.day ≤ d2.day)

/-- Strict chronological order `d1 < d2` on calendar dates. -/
def CalDate.strictlyBefore (d1 d2 : CalDate) : Prop :=
  d1.year < d2.year ∨
  (d1.year = d2.year ∧ d1.month < d2.month) ∨
  (d1.year = d2.year ∧ d1.month = d2.month ∧ d1.day < d2.day)

instance instDecidableOnOrBefore (d1 d2 : CalDate) : Decidable (CalDate.onOrBefore d1 d2) := by
  unfold CalDate.onOrBefore
  exact inferInstance

instance instDecidableStrictlyBefore (d1 d2 : CalDate) : Decidable (CalDate.strictlyBefore d1 d2) := by
  unfold CalDate.strictlyBefore
  exact inferInstance

/-- Gregorian leap-year test (divisible by 4, except centuries not divisible by 400). -/
def CalDate.isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- Number of days in month `m` of year `y` (Gregorian calendar; February has 29 days in leap
years). -/
def CalDate.daysInMonth (y m : Nat) : Nat :=
  match m with
  | 2 => if CalDate.isLeapYear y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Shift a calendar date forward by `n` years (corresponding-day anniversary convention).
**Leap-day normalization:** a 29 February start date whose target year is not a leap year is
clamped to 28 February of the target year (e.g. 29 Feb 2024 + 1 yr = 28 Feb 2025), so the result is
always a real calendar date and never overshoots into March. -/
def CalDate.addYears (d : CalDate) (n : Nat) : CalDate :=
  { year := d.year + n, month := d.month,
    day := min d.day (CalDate.daysInMonth (d.year + n) d.month) }

/-- Shift a calendar date forward by `n` calendar months, clamping the day to the last day of the
target month (e.g. 31 Jan 2025 + 1 month = 28 Feb 2025). -/
def CalDate.addMonths (d : CalDate) (n : Nat) : CalDate :=
  let idx := (d.month - 1) + n
  let y := d.year + idx / 12
  let m := idx % 12 + 1
  { year := y, month := m, day := min d.day (CalDate.daysInMonth y m) }

/-- The next calendar day (with month and year roll-over). -/
def CalDate.nextDay (d : CalDate) : CalDate :=
  if d.day < CalDate.daysInMonth d.year d.month then
    { year := d.year, month := d.month, day := d.day + 1 }
  else if d.month < 12 then
    { year := d.year, month := d.month + 1, day := 1 }
  else
    { year := d.year + 1, month := 1, day := 1 }

/-- Shift a calendar date forward by `n` days. -/
def CalDate.addDays (d : CalDate) : Nat → CalDate
  | 0 => d
  | n + 1 => (d.addDays n).nextDay

/-- Leap-day normalization of `CalDate.addYears`: 29 Feb 2024 + 1 yr clamps to 28 Feb 2025, while
+ 4 yrs lands on the real leap day 29 Feb 2028; ordinary dates are shifted unchanged. -/
theorem calDate_addYears_leap_day_clamp :
    CalDate.addYears ⟨2024, 2, 29⟩ 1 = ⟨2025, 2, 28⟩ ∧
    CalDate.addYears ⟨2024, 2, 29⟩ 4 = ⟨2028, 2, 29⟩ ∧
    CalDate.addYears ⟨2025, 7, 1⟩ 10 = ⟨2035, 7, 1⟩ ∧
    CalDate.addYears ⟨2100, 2, 28⟩ 0 = ⟨2100, 2, 28⟩ := by
  decide +kernel

/-- Earlier of two calendar dates under `CalDate.onOrBefore`. -/
def CalDate.earlier (d1 d2 : CalDate) : CalDate :=
  if CalDate.onOrBefore d1 d2 then d1 else d2

/-- Chronological clock: `action` falls on or after `trigger` and within `limit` units of it. -/
def withinClock (limit trigger action : Nat) : Prop :=
  trigger ≤ action ∧ action ≤ trigger + limit

/-- Minimum elapsed cooling-off / waiting period: at least `minGap` units after `trigger`. -/
def elapsedAtLeast (minGap trigger action : Nat) : Prop :=
  trigger + minGap ≤ action

/-- Ceiling of `n / 2`, used for exact 50% fractional quorum thresholds. -/
def ceilHalf (n : Nat) : Nat := (n + 1) / 2

/-- Ceiling of `n / 3`, used for exact one-third fractional quorum thresholds. -/
def ceilThird (n : Nat) : Nat := (n + 2) / 3

/-- Simple majority of members present/voting (`votesFor > present / 2`). -/
def simpleMajority (present votesFor : Nat) : Prop :=
  0 < present ∧ votesFor ≤ present ∧ present < 2 * votesFor

/-- Majority with presiding casting vote on an exact tie (`2 * votesFor = present`). -/
def majorityOrChairTieBreak (present votesFor : Nat) (chairSupports : Bool) : Prop :=
  0 < present ∧ votesFor ≤ present ∧
  (present < 2 * votesFor ∨ (2 * votesFor = present ∧ chairSupports = true))

/-- Constructive zero-axiom helper: left cancellation for `Nat` addition inequalities. -/
theorem z_le_of_add_le_add_left {a b c : Nat} (h : c + a ≤ c + b) : a ≤ b := by
  rw [Nat.add_comm c a, Nat.add_comm c b] at h
  exact Statutes.z_le_of_add_le_add_right h

/-- Constructive zero-axiom helper: positive left multiplication preserves strict inequality. -/
theorem z_mul_lt_mul_left {a b k : Nat} (hk : 0 < k) (h : a < b) : k * a < k * b := by
  have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k h
  rw [Nat.mul_add, Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hk) h1

/-- Constructive zero-axiom helper: cancel positive left multiplier from `≤`. -/
theorem z_le_of_mul_le_mul_left {a b k : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exact absurd h (Nat.not_le_of_gt (z_mul_lt_mul_left hk (Nat.lt_of_not_ge hab)))

/-- Constructive zero-axiom helper: `max a b ≤ c` from `a ≤ c` and `b ≤ c`. -/
theorem z_max_le {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  rw [Nat.max_def]
  by_cases h : a ≤ b
  · rw [if_pos h]; exact hb
  · rw [if_neg h]; exact ha

/-- Constructive zero-axiom helper: `a ≤ b → c ≤ d → a + c ≤ b + d`. -/
theorem z_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (Nat.add_le_add_right h1 c) (Nat.add_le_add_left h2 b)

/-- Constructive zero-axiom helper: `a < b → c < d → a + c < b + d`. -/
theorem z_add_lt_add {a b c d : Nat} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  Nat.lt_trans (Nat.add_lt_add_right h1 c) (Nat.add_lt_add_left h2 b)

/-- Constructive zero-axiom helper: `a + k - k = a`. -/
private theorem z_add_sub_cancel (a k : Nat) : a + k - k = a := by
  induction k with
  | zero => rw [Nat.add_zero, Nat.sub_zero]
  | succ k ih => rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub, ih]

/-- Constructive zero-axiom helper: `Nat.div.go` is independent of its fuel bound. -/
private theorem z_div_go_irrel (k : Nat) (hk : 0 < k) :
    ∀ f1 f2 x (h1 : x < f1) (h2 : x < f2),
      Nat.div.go k hk f1 x h1 = Nat.div.go k hk f2 x h2 := by
  intro f1
  induction f1 with
  | zero => intro f2 x h1; exact absurd h1 (Nat.not_lt_zero x)
  | succ f1 ih =>
    intro f2 x h1 h2
    cases f2 with
    | zero => exact absurd h2 (Nat.not_lt_zero x)
    | succ f2 =>
      change (if h : k ≤ x then Nat.div.go k hk f1 (x - k) _ + 1 else 0) =
             (if h : k ≤ x then Nat.div.go k hk f2 (x - k) _ + 1 else 0)
      by_cases hkx : k ≤ x
      · rw [dif_pos hkx, dif_pos hkx]
        exact congrArg (· + 1) (ih f2 (x - k) _ _)
      · rw [dif_neg hkx, dif_neg hkx]

/-- Constructive zero-axiom helper: `(a + k) / k = a / k + 1` for `0 < k`. -/
private theorem z_add_div_self {k : Nat} (hk : 0 < k) (a : Nat) : (a + k) / k = a / k + 1 := by
  change (a + k).div k = a.div k + 1
  rw [Nat.div.eq_def (a + k) k, Nat.div.eq_def a k, dif_pos hk, dif_pos hk]
  change (if h : k ≤ a + k then Nat.div.go k hk (a + k) (a + k - k) _ + 1 else 0) = _
  have hle : k ≤ a + k := Nat.le_add_left k a
  rw [dif_pos hle]
  apply congrArg (· + 1)
  have hgo : ∀ (b1 b2 : Nat) (heq : b1 = b2) (hb1 : b1 < a + k) (hb2 : b2 < a + 1),
      Nat.div.go k hk (a + k) b1 hb1 = Nat.div.go k hk (a + 1) b2 hb2 := by
    intro b1 b2 heq
    cases heq
    exact z_div_go_irrel k hk (a + k) (a + 1) b1
  exact hgo (a + k - k) a (z_add_sub_cancel a k) _ (Nat.lt_succ_self a)

/-- Constructive zero-axiom helper: `(2 * a) / 2 = a`. -/
private theorem z_two_mul_div_two (a : Nat) : (2 * a) / 2 = a := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    rw [Nat.mul_succ, z_add_div_self (by decide +kernel), ih]

/-- Constructive zero-axiom helper: `(2 * a + 1) / 2 = a`. -/
private theorem z_two_mul_succ_div_two (a : Nat) : (2 * a + 1) / 2 = a := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    have e : 2 * (a + 1) + 1 = (2 * a + 1) + 2 := by
      rw [Nat.mul_succ, Nat.add_right_comm]
    rw [e, z_add_div_self (by decide +kernel), ih]

/-- Constructive zero-axiom helper: every `n : Nat` is `2 * (n / 2)` or `2 * (n / 2) + 1`. -/
private theorem z_div2_decomp (n : Nat) : n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 := by
  induction n with
  | zero => exact Or.inl (by decide +kernel)
  | succ n ih =>
    cases ih with
    | inl h =>
      have e : n + 1 = 2 * (n / 2) + 1 := congrArg Nat.succ h
      have d : (n + 1) / 2 = n / 2 := by
        rw [e]; exact z_two_mul_succ_div_two (n / 2)
      rw [d]
      exact Or.inr e
    | inr h =>
      have e : n + 1 = 2 * (n / 2 + 1) := by
        rw [Nat.mul_succ]
        exact congrArg Nat.succ h
      have d : (n + 1) / 2 = n / 2 + 1 := by
        rw [e]; exact z_two_mul_div_two (n / 2 + 1)
      rw [d]
      exact Or.inl e

/-- Exact equivalence for 50% ceiling quorum: `2 * p ≥ n ↔ p ≥ ceilHalf n`. -/
theorem ceilHalf_iff (n p : Nat) : n ≤ 2 * p ↔ ceilHalf n ≤ p := by
  unfold ceilHalf
  cases z_div2_decomp n with
  | inl h =>
    have hq : (n + 1) / 2 = n / 2 := by
      have e : n + 1 = 2 * (n / 2) + 1 := congrArg Nat.succ h
      rw [e]; exact z_two_mul_succ_div_two (n / 2)
    rw [hq]
    constructor
    · intro hle
      have hle' : 2 * (n / 2) ≤ 2 * p := by rw [← h]; exact hle
      exact z_le_of_mul_le_mul_left (by decide +kernel) hle'
    · intro hle
      have h2 : 2 * (n / 2) ≤ 2 * p := Nat.mul_le_mul_left 2 hle
      rw [← h] at h2
      exact h2
  | inr h =>
    have hq : (n + 1) / 2 = n / 2 + 1 := by
      have e : n + 1 = 2 * (n / 2 + 1) := by
        rw [Nat.mul_succ]
        exact congrArg Nat.succ h
      rw [e]; exact z_two_mul_div_two (n / 2 + 1)
    rw [hq]
    constructor
    · intro hle
      have hle' : 2 * (n / 2) + 1 ≤ 2 * p := by rw [← h]; exact hle
      by_cases hlt : n / 2 < p
      · exact hlt
      · have hpn : p ≤ n / 2 := Nat.le_of_not_lt hlt
        have h2 : 2 * p ≤ 2 * (n / 2) := Nat.mul_le_mul_left 2 hpn
        exact absurd (Nat.le_trans hle' h2) (Nat.not_succ_le_self _)
    · intro hle
      have h2 : 2 * (n / 2 + 1) ≤ 2 * p := Nat.mul_le_mul_left 2 hle
      rw [Nat.mul_succ] at h2
      have h1 : 2 * (n / 2) + 1 ≤ 2 * p := Nat.le_trans (Nat.le_succ _) h2
      rw [← h] at h1
      exact h1

/-- Constructive zero-axiom helper: `withinClock` is monotonic in its limit. -/
theorem withinClock_mono {l1 l2 t a : Nat} (hl : l1 ≤ l2) (h : withinClock l1 t a) :
    withinClock l2 t a :=
  ⟨h.1, Nat.le_trans h.2 (Nat.add_le_add_left hl t)⟩

/-- Constructive zero-axiom helper: sequential clocks add (`withinClock l1 t m` and
`withinClock l2 m a` imply `withinClock (l1 + l2) t a`). -/
theorem withinClock_trans {l1 l2 t m a : Nat}
    (h1 : withinClock l1 t m) (h2 : withinClock l2 m a) :
    withinClock (l1 + l2) t a := by
  refine ⟨Nat.le_trans h1.1 h2.1, ?_⟩
  rw [← Nat.add_assoc]
  exact Nat.le_trans h2.2 (Nat.add_le_add_right h1.2 l2)

/-- Constructive zero-axiom helper: transitivity of `CalDate.onOrBefore`. -/
theorem CalDate.onOrBefore_trans {a b c : CalDate}
    (hab : CalDate.onOrBefore a b) (hbc : CalDate.onOrBefore b c) :
    CalDate.onOrBefore a c := by
  unfold CalDate.onOrBefore at hab hbc ⊢
  cases hab with
  | inl h1 =>
    cases hbc with
    | inl h2 => exact Or.inl (Nat.lt_trans h1 h2)
    | inr h2 =>
      cases h2 with
      | inl h2a => rw [← h2a.1]; exact Or.inl h1
      | inr h2b => rw [← h2b.1]; exact Or.inl h1
  | inr h1 =>
    cases h1 with
    | inl h1a =>
      cases hbc with
      | inl h2 => rw [h1a.1]; exact Or.inl h2
      | inr h2 =>
        cases h2 with
        | inl h2a => exact Or.inr (Or.inl ⟨Eq.trans h1a.1 h2a.1, Nat.lt_trans h1a.2 h2a.2⟩)
        | inr h2b =>
          rw [← h2b.2.1]
          exact Or.inr (Or.inl ⟨Eq.trans h1a.1 h2b.1, h1a.2⟩)
    | inr h1b =>
      cases hbc with
      | inl h2 => rw [h1b.1]; exact Or.inl h2
      | inr h2 =>
        cases h2 with
        | inl h2a =>
          rw [h1b.2.1]
          exact Or.inr (Or.inl ⟨Eq.trans h1b.1 h2a.1, h2a.2⟩)
        | inr h2b =>
          exact Or.inr (Or.inr ⟨Eq.trans h1b.1 h2b.1, Eq.trans h1b.2.1 h2b.2.1,
            Nat.le_trans h1b.2.2 h2b.2.2⟩)

/-! ## 1. Special Economic Zones Act, 2012 (Act No. XX of 2012, updated through Act XXXIV of 2026) -/

def sezBoaCompositionText : StatutoryText :=
  { act := "Special Economic Zones Act, 2012"
    citation := "Section 5(1)(vii), (xiv)"
    pdfFile := sezPdf
    pdfPage := 6
    verbatim := "(vii) two members of Majlis-e-Shoora (Parliament) to be nominated by the Prime Minister (one from each House); | (xiv) executive heads of the Provincial investment boards by whatever names known or if no such board is established a nominee of the Government of such Province, having adequate relevant professional experience, the tenure of such nominees shall be three years;" }

def sezBoaMeetingsQuorumText : StatutoryText :=
  { act := "Special Economic Zones Act, 2012"
    citation := "Section 5(3), (4), (6)"
    pdfFile := sezPdf
    pdfPage := 7
    verbatim := "(3) The BOA shall meet as frequently as required but not less than twice a year. (4) Fifty percent of the members shall constitute quorum of the BOA. | (6) The decisions of the BOA shall be taken by majority of the total membership present and voting." }

/-- Minimum annual meetings of the Board of Approvals (s. 5(3)). -/
def sezBoaMinMeetingsPerYear : Nat := 2

/-- Tenure in years of a Provincial Government nominee to the BOA where no Provincial investment
board exists (s. 5(1)(xiv)). -/
def sezBoaProvincialNomineeYears : Nat := 3

/-- BOA quorum rule: at least 50% of total members, with `total > 0` (s. 5(4)). -/
def sezBoaQuorum (total present : Nat) : Prop :=
  0 < total ∧ present ≤ total ∧ total ≤ 2 * present

/-- BOA decision rule: strict majority of members present and voting (s. 5(6)). -/
def sezBoaDecisionPasses (presentVoting votesFor : Nat) : Prop :=
  simpleMajority presentVoting votesFor

/-- For a valid BOA size, 50% quorum is exact at `ceilHalf total` members. -/
theorem sez_boa_quorum_exact (total present : Nat) (ht : 0 < total) (hp : present ≤ total) :
    sezBoaQuorum total present ↔ ceilHalf total ≤ present := by
  constructor
  · intro h; exact (ceilHalf_iff total present).mp h.2.2
  · intro h; exact ⟨ht, hp, (ceilHalf_iff total present).mpr h⟩

/-- Concrete BOA quorum check: with 25 total members (17 fixed + 4 CMs + 4 provincial investment
heads across 4 Provinces), quorum requires at least 13 members (12 fails). Also s. 5(6) confers
no casting vote, so an exact 50–50 tie fails. -/
theorem sez_boa_quorum_25_and_no_tie_pass (k : Nat) :
    sezBoaQuorum 25 13 ∧ ¬ sezBoaQuorum 25 12 ∧ ¬ sezBoaDecisionPasses (2 * k) k := by
  refine ⟨by unfold sezBoaQuorum; decide +kernel,
          by unfold sezBoaQuorum; decide +kernel, ?_⟩
  intro h
  exact Nat.lt_irrefl (2 * k) h.2.2

def sezApprovalsCommitteeText : StatutoryText :=
  { act := "Special Economic Zones Act, 2012"
    citation := "Section 7(1)(ii)-(iii)"
    pdfFile := sezPdf
    pdfPage := 8
    verbatim := "(ii) representatives of the Ministries of Finance, Commerce, Industries, Production and States and Frontier Regions Division not below the level of an Additional Secretary to the Government; (iii) private sector representatives representing different sectors and regions to be notified and two co-opted members by special invitation with a three-year term extendable at the discretion of the BOA;" }

/-- Number of co-opted members by special invitation on the Approvals Committee and their initial
term in years (s. 7(1)(iii)). -/
def sezApprovalsCommitteeCooptedCount : Nat := 2
def sezApprovalsCommitteeCooptedTermYears : Nat := 3

def sezFederalAuthorityText : StatutoryText :=
  { act := "Special Economic Zones Act, 2012"
    citation := "Section 10(3A)(d), (e), (g) [ins. by Act XXXIV of 2026]"
    pdfFile := sezPdf
    pdfPage := 10
    verbatim := "(d) Federal Secretaries of Industries & Production, Planning Development and Special Initiatives, Commerce, Finance (Main), Inter Provincial Coordination, Power, Energy or their nominee not below BPS-21; (e) Two (2) private members to be appointed by the Federal Government on such terms and conditions as it may determine. The members shall be of known integrity and competence with at least ten year of experience in the field of law, economics, technology or finance, coupled with experience of the industrial section; | (g) Member of each Province appointed by the Chief Minister of the respective province, which member shall be of known integrity and competence with at least ten years of experience in the field of law, economics, technology or finance, coupled with experience of the industrial section." }

/-- Minimum BPS rank for nominees of Federal Secretaries on the Federal SEZ Authority (s. 10(3A)(d)). -/
def sezFederalAuthorityMinNomineeBps : Nat := 21

/-- Minimum years of relevant experience for private and Provincial members of the Federal SEZ
Authority (s. 10(3A)(e), (g)). -/
def sezFederalAuthorityMemberMinExpYears : Nat := 10

/-- Count of seats on the Federal SEZ Authority for a given number of Provinces `numProvinces`:
Chair (1) + Secretary BOI Vice President (1) + CEO (1) + 7 Federal Secretaries + 2 private members
+ President FPCCI (1) + `numProvinces` Provincial members = `13 + numProvinces` (s. 10(3A)). -/
def sezFederalAuthoritySeats (numProvinces : Nat) : Nat :=
  1 + 1 + 1 + 7 + 2 + 1 + numProvinces

/-- With 4 Provinces, the Federal SEZ Authority has 17 statutory seats. -/
theorem sez_federal_authority_seats_four_provinces :
    sezFederalAuthoritySeats 4 = 17 := by
  decide +kernel

def sezMultiDeveloperText : StatutoryText :=
  { act := "Special Economic Zones Act, 2012"
    citation := "Section 13(1) proviso [added by Act XXXIV of 2026]"
    pdfFile := sezPdf
    pdfPage := 11
    verbatim := "Provided that more than one developer may only be selected where the area of the zone is more than one thousand acres and each developer is allotted not less than five hundred acres." }

/-- Validity of selecting developers for an SEZ of `zoneAcres` with individual allotments given by
`allotments` (s. 13(1) proviso): single developer allowed at any approved size; multiple developers
require `zoneAcres > 1000`, each allotment `≥ 500`, and total allotments `≤ zoneAcres`. -/
def sezMultiDeveloperValid (zoneAcres : Nat) (allotments : List Nat) : Prop :=
  allotments.length ≤ 1 ∨
  (1 < allotments.length ∧ 1000 < zoneAcres ∧
    (∀ a ∈ allotments, 500 ≤ a) ∧ allotments.foldr (· + ·) 0 ≤ zoneAcres)

private theorem sum_ge_len_mul_bound (k : Nat) (xs : List Nat) (h : ∀ a ∈ xs, k ≤ a) :
    xs.length * k ≤ xs.foldr (· + ·) 0 := by
  induction xs with
  | nil =>
    change 0 * k ≤ 0
    rw [Nat.zero_mul]
    exact Nat.le_refl 0
  | cons x xs ih =>
    have hx : k ≤ x := h x (List.Mem.head xs)
    have hxs : ∀ a ∈ xs, k ≤ a := fun a ha => h a (List.Mem.tail x ha)
    have htail : xs.length * k ≤ xs.foldr (· + ·) 0 := ih hxs
    change (xs.length + 1) * k ≤ x + xs.foldr (· + ·) 0
    rw [Statutes.z_add_mul, Nat.one_mul, Nat.add_comm (xs.length * k) k]
    exact z_add_le_add hx htail

/-- Under s. 13(1) proviso, selecting multiple developers implies `500 × developers ≤ zoneAcres`
and requires strictly more than 1,000 acres (so even an exact 1,000-acre zone cannot have 2
developers, while a 1,001-acre zone with 500 + 501 acres can). -/
theorem sez_multi_developer_acre_bound {zoneAcres : Nat} {allotments : List Nat}
    (hgt : 1 < allotments.length) (hvalid : sezMultiDeveloperValid zoneAcres allotments) :
    1000 < zoneAcres ∧ allotments.length * 500 ≤ zoneAcres := by
  cases hvalid with
  | inl hle => exact absurd hle (Nat.not_le_of_gt hgt)
  | inr h =>
    exact ⟨h.2.1, Nat.le_trans (sum_ge_len_mul_bound 500 allotments h.2.2.1) h.2.2.2⟩

/-- Boundary witness for s. 13(1) proviso: 1,000 acres fails for 2 developers; 1,001 acres with
(500, 501) passes. -/
theorem sez_multi_developer_boundary :
    ¬ sezMultiDeveloperValid 1000 [500, 500] ∧
    sezMultiDeveloperValid 1001 [500, 501] := by
  constructor
  · intro h
    cases h with
    | inl h1 => exact absurd h1 (by decide +kernel)
    | inr h2 => exact absurd h2.2.1 (by decide +kernel)
  · right
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
    intro a ha
    cases ha with
    | head => decide +kernel
    | tail _ h2 =>
      cases h2 with
      | head => decide +kernel
      | tail _ h3 => cases h3

def sezExistingZonesText : StatutoryText :=
  { act := "Special Economic Zones Act, 2012"
    citation := "Section 15(2) [subs. by Act XLV of 2016]"
    pdfFile := sezPdf
    pdfPage := 12
    verbatim := "(2) From the commencement of the Special Economic Zones (Amendment) Ordinance, 2015 (XVIII of 2015), only new entrants and new industries that are setup after the establishment of the SEZ may avail SEZ enterprise benefits under this Act." }

def sezApprovalCriteriaSizeText : StatutoryText :=
  { act := "Special Economic Zones Act, 2012"
    citation := "Section 16(1)(a)"
    pdfFile := sezPdf
    pdfPage := 12
    verbatim := "(1) unless otherwise decided by the BOA, the following provisions shall form part of the zone approval criteria, namely:- (a) a SEZ shall have a minimum size of at least fifty acres:" }

def sezApprovalCriteriaRestText : StatutoryText :=
  { act := "Special Economic Zones Act, 2012"
    citation := "Section 16(1)(b)-(c), (e)-(h), (2) [amended by Act XXXIV of 2026]"
    pdfFile := sezPdf
    pdfPage := 13
    verbatim := "(b) not more than thirty percent of the entire area of a SEZ shall be used for amenities (including commercial areas), infrastructure and residential or labour colonies; (c) public-owned land, if used for SEZs shall be leased for a period of up to fifty years extendable for further period as laid down by the competent forum; | (e) zone enterprises must begin construction of facilities within six months and assume regular business operations within twenty-four months of their approval as zone enterprises and after receipt of all required licences and permits; (f) within six months the developer is bound to take all necessary approvals to start construction activities failing which that title will be withdrawn and agreement will be terminated and land will be returned; (g) title to land may be registered in the name of zone enterprises only after they have performed business operations in the SEZ concerned for at least six months; (h) there shall be no real estate activities in the zone as this would result in withdrawl of the title of land and termination of the agreement; | (2) In case the SEZ Authority is satisfied with the justification put forward for delay in performance of a responsibility by an enterprise in a SEZ, it may give reasonable relaxation in time frame for performance of the particular responsibility." }

/-- Default SEZ zone approval criteria under s. 16(1) (subject to BOA override `"unless otherwise
decided by the BOA"`): size `≥ 50` acres, amenities/infrastructure/colonies `≤ 30%` of total area,
public-land lease `≤ 50` years **unless extended for a further period as laid down by the competent
forum** (s. 16(1)(c): `"extendable for further period as laid down by the competent forum"`,
modelled by `competentExtensionGranted`), and no real-estate activities. -/
def sezDefaultZoneCriteriaOk (totalAcres amenitiesAcres publicLeaseYears : Nat)
    (competentExtensionGranted hasRealEstate : Bool) : Prop :=
  50 ≤ totalAcres ∧
  10 * amenitiesAcres ≤ 3 * totalAcres ∧
  (publicLeaseYears ≤ 50 ∨ competentExtensionGranted = true) ∧
  hasRealEstate = false

/-- Zone enterprise compliance milestones (in months from approval & receipt of licences/permits,
unless relaxed under s. 16(2)) and land-title registration gate (s. 16(1)(e), (g)). -/
def sezEnterpriseConstructionTimely (readyMonth startMonth : Nat) : Prop :=
  withinClock 6 readyMonth startMonth

def sezEnterpriseOperationsTimely (readyMonth opsStartMonth : Nat) : Prop :=
  withinClock 24 readyMonth opsStartMonth

/-- Land-title registration gate (s. 16(1)(g)): `"only after they have performed business
operations in the SEZ concerned for at least six months"`. The argument is the enterprise's
**actual months of business operations performed** in the SEZ (not merely calendar months elapsed
since operations started or since a first sale — periods of suspended operations do not count). -/
def sezEnterpriseTitleEligible (operationalMonths : Nat) : Prop :=
  6 ≤ operationalMonths

/-- Developer construction-approval milestone: within 6 months (s. 16(1)(f)). -/
def sezDeveloperApprovalsTimely (startMonth approvalMonth : Nat) : Prop :=
  withinClock 6 startMonth approvalMonth

/-- Enterprise timeline & title-registration milestones (s. 16(1)(e), (g)): construction must
start within 6 months, regular operations within 24 months, and land title cannot be registered
until at least 6 months of business operations have actually been performed. -/
theorem sez_enterprise_milestones_and_title_gate (t : Nat) :
    sezEnterpriseConstructionTimely t (t + 6) ∧
    ¬ sezEnterpriseConstructionTimely t (t + 7) ∧
    sezEnterpriseOperationsTimely t (t + 24) ∧
    ¬ sezEnterpriseTitleEligible 5 ∧
    sezEnterpriseTitleEligible 6 := by
  refine ⟨⟨Nat.le_add_right t 6, Nat.le_refl _⟩, ?_,
          ⟨Nat.le_add_right t 24, Nat.le_refl _⟩, ?_, Nat.le_refl _⟩
  · intro h; exact Nat.not_succ_le_self (t + 6) h.2
  · intro h; exact Nat.not_succ_le_self 5 h

/-- At the minimum statutory size of 50 acres, at most 15 acres may go to amenities, infrastructure,
and residential/labour colonies (16 acres breaches the 30% cap). -/
theorem sez_min_zone_amenities_cap :
    sezDefaultZoneCriteriaOk 50 15 50 false false ∧
    ¬ sezDefaultZoneCriteriaOk 50 16 50 false false := by
  unfold sezDefaultZoneCriteriaOk; decide +kernel

/-- Public-land lease term (s. 16(1)(c)): a 60-year lease fails the default 50-year criterion unless
the competent forum has extended it, in which case it is permitted. -/
theorem sez_public_lease_competent_extension :
    ¬ sezDefaultZoneCriteriaOk 100 30 60 false false ∧
    sezDefaultZoneCriteriaOk 100 30 60 true false ∧
    sezDefaultZoneCriteriaOk 100 30 50 false false := by
  unfold sezDefaultZoneCriteriaOk; decide +kernel

/-- Whenever a zone satisfies the default s. 16(1)(b) 30% cap, at least 70% of the zone area
remains available for industrial/economic plots (`7 * totalAcres ≤ 10 * (totalAcres - amenities)`). -/
theorem sez_industrial_area_floor {totalAcres amenitiesAcres : Nat}
    (h : 10 * amenitiesAcres ≤ 3 * totalAcres) :
    7 * totalAcres ≤ 10 * (totalAcres - amenitiesAcres) := by
  have hle : amenitiesAcres ≤ totalAcres := by
    have h1 : 10 * amenitiesAcres ≤ 10 * totalAcres :=
      Nat.le_trans h (Nat.mul_le_mul_right totalAcres (by decide +kernel))
    exact z_le_of_mul_le_mul_left (by decide +kernel) h1
  have hsum : 10 * (totalAcres - amenitiesAcres) + 10 * amenitiesAcres = 10 * totalAcres := by
    rw [← Nat.mul_add, Statutes.z_sub_add_cancel hle]
  have hten : 7 * totalAcres + 3 * totalAcres = 10 * totalAcres := by
    rw [← Statutes.z_add_mul]
  have hcmp : 7 * totalAcres + 10 * amenitiesAcres ≤
      10 * (totalAcres - amenitiesAcres) + 10 * amenitiesAcres := by
    rw [hsum, ← hten]
    exact Nat.add_le_add_left h (7 * totalAcres)
  exact Statutes.z_le_of_add_le_add_right hcmp

def sezAuthorityMonitoringText : StatutoryText :=
  { act := "Special Economic Zones Act, 2012"
    citation := "Section 17(m)-(n)"
    pdfFile := sezPdf
    pdfPage := 14
    verbatim := "(m) review of the activities of the developers and zone enterprises regularly but not less than once a year; and (n) report bi-annually to the BOA with respect to SEZs in the Provinces or territories concerned." }

/-- Minimum annual SEZ Authority reviews (1/yr) and reports to BOA (2/yr, bi-annually) (s. 17(m)-(n)). -/
def sezAuthorityMinReviewsPerYear : Nat := 1
def sezAuthorityMinReportsToBoaPerYear : Nat := 2

def sezInterimAdminText : StatutoryText :=
  { act := "Special Economic Zones Act, 2012"
    citation := "Section 25(5)-(6)"
    pdfFile := sezPdf
    pdfPage := 18
    verbatim := "a period of not more than one month if it is satisfied that it is necessary to do so- | (6) The action taken by the SEZ Authority in accordance with sub-section (5) shall be referred to BOA within seven days for ratification by BOA, The BOA shall decide the matter and issue the guidelines and instructions about operations of zone enterprise within fifteen days." }

/-- Maximum interim administrator duration (months) against a zone enterprise (s. 25(5)). -/
def sezInterimAdminMaxMonths : Nat := 1

/-- Clocks for referring interim action to BOA (≤ 7 days) and BOA ratification/decision (≤ 15 days)
(s. 25(6)). -/
def sezInterimReferralTimely (actionDay referralDay : Nat) : Prop :=
  withinClock 7 actionDay referralDay

def sezInterimBoaDecisionTimely (referralDay decisionDay : Nat) : Prop :=
  withinClock 15 referralDay decisionDay

/-- Combined interim-action ratification pipeline: from Authority action to BOA decision is at most
22 days when both clocks are observed. -/
theorem sez_interim_pipeline_22_days {actDay refDay decDay : Nat}
    (h1 : sezInterimReferralTimely actDay refDay)
    (h2 : sezInterimBoaDecisionTimely refDay decDay) :
    withinClock 22 actDay decDay :=
  withinClock_trans h1 h2

def sezZeroPointUtilitiesText : StatutoryText :=
  { act := "Special Economic Zones Act, 2012"
    citation := "Section 27(1)(i) [subs. by Act XXXIV of 2026]"
    pdfFile := sezPdf
    pdfPage := 18
    verbatim := "27. Public utilities and transportation links.—(1) Unless provided otherwise in a particular development agreement, it shall be the responsibility of— | (i) the Federal and Provincial Governments to ensure, at government expense in the case of SEZs established on Public land or by Public sector entities, the provision of road access, all utilities including electricity, gas, telecommunication services, and other essential facilities up to the designated zero point within one year of the notification of the SEZ." }

/-- Statutory clock (in years) to provide zero-point utilities after SEZ notification (s. 27(1)(i)).
The whole s. 27(1) duty is a **default** rule: it applies `"Unless provided otherwise in a
particular development agreement"`. -/
def sezZeroPointUtilitiesMaxYears : Nat := 1

/-- Zero-point utilities compliance (s. 27(1)(i)), measured in months from SEZ notification: the
statutory 12-month (1-year) clock binds only where the development agreement does not provide
otherwise; where it does, the agreement (not modelled here) governs. -/
def sezZeroPointUtilitiesTimely (agreementProvidesOtherwise : Bool)
    (notifMonth provisionMonth : Nat) : Prop :=
  agreementProvidesOtherwise = true ∨
  withinClock (12 * sezZeroPointUtilitiesMaxYears) notifMonth provisionMonth

/-- The 1-year utilities clock is breached at month 13 under the statutory default, but a
development agreement providing otherwise displaces the statutory clock (s. 27(1)). -/
theorem sez_utilities_clock_agreement_override :
    sezZeroPointUtilitiesTimely false 0 12 ∧
    ¬ sezZeroPointUtilitiesTimely false 0 13 ∧
    sezZeroPointUtilitiesTimely true 0 13 := by
  unfold sezZeroPointUtilitiesTimely sezZeroPointUtilitiesMaxYears withinClock; decide +kernel

def sezImpactAssessmentText : StatutoryText :=
  { act := "Special Economic Zones Act, 2012"
    citation := "Section 34(2)(iii)"
    pdfFile := sezPdf
    pdfPage := 20
    verbatim := "(iii) the BOA shall make the economic impact assessment of a SEZ within five years from the date the agreement is signed and within the first year of the operation of an enterprise." }

/-- Economic impact assessment clocks for SEZs (≤ 5 yrs from signing) and zone enterprises
(≤ 1 yr from commencement of operation) (s. 34(2)(iii)). -/
def sezZoneImpactAssessmentTimely (signYear assessYear : Nat) : Prop :=
  withinClock 5 signYear assessYear

def sezEnterpriseImpactAssessmentTimely (opsYear assessYear : Nat) : Prop :=
  withinClock 1 opsYear assessYear

def sezBenefitsText : StatutoryText :=
  { act := "Special Economic Zones Act, 2012"
    citation := "Sections 35(2), 36, 37 [amended by Act XLV of 2016 and Act XXXIV of 2026]"
    pdfFile := sezPdf
    pdfPage := 21
    verbatim := "(2) These benefits shall not be withdrawn prematurely and any change therein shall be to the advantage of the developer of the SEZ or the enterprise. | 36. Benefits for developers.-Unless otherwise provided in a development agreement, developers shall be entitled to the following benefits, namely:- (a) one time exemption from all custom-duties and taxes on plant and machinery imported into Pakistan except the items listed under Chapter 87 of the Pakistan Customs Tariff, for the setting up of an SEZ subject to verification by the BOI; (b) exemption from all taxes on income accruable in relation to the development and operation of the SEZ for a period of five years, starting from the date of signing of the development agreement. 37. Benefits for zone enterprises.-All zone enterprises shall be entitled to the following benefits, namely:- (a) one time exemption from customs-duties and taxes on import of plant, machinery into SEZ except items listed under Chapter 87 of the Pakistan Customs Tariff, for installation in that zone enterprise subject to verification by the BOI; (b) exemption from all taxes on income for enterprises commencing commercial production for the next ten years or until the thirtieth day of June 2035, whichever is earlier." }

/-- Pakistan Customs Tariff Chapter excluded from SEZ one-time customs-duty exemption on plant and
machinery (ss. 36(a), 37(a)). -/
def sezExcludedCustomsChapter : Nat := 87

/-- Eligibility for one-time customs-duty & tax exemption on imported plant and machinery
(ss. 36(a), 37(a)): must not fall under PCT Chapter 87, must be imported for the statutory
purpose (`"for the setting up of an SEZ"` for developers under s. 36(a); `"for installation in
that zone enterprise"` for zone enterprises under s. 37(a)), and must be verified by BOI. -/
def sezCustomsExemptionEligible (pctChapter : Nat) (forStatutoryPurpose boiVerified : Bool) :
    Prop :=
  pctChapter ≠ sezExcludedCustomsChapter ∧ forStatutoryPurpose = true ∧ boiVerified = true

/-- Developer default customs entitlement (s. 36(a)): s. 36 opens `"Unless otherwise provided in a
development agreement"`, so the statutory default applies only where the agreement does not
provide otherwise (an agreement that does provide otherwise governs instead, not modelled here);
the machinery must be imported for the setting up of the SEZ. -/
def sezDeveloperDefaultCustomsExemption (agreementProvidesOtherwise : Bool) (pctChapter : Nat)
    (forSettingUpSez boiVerified : Bool) : Prop :=
  agreementProvidesOtherwise = false ∧
  sezCustomsExemptionEligible pctChapter forSettingUpSez boiVerified

/-- Developer income-tax holiday duration in years from signing of development agreement (s. 36(b),
reduced from 10 to 5 years by Act XLV of 2016). Like every s. 36 developer benefit, this is a
default entitlement applying `"Unless otherwise provided in a development agreement"`. -/
def sezDeveloperTaxHolidayYears : Nat := 5

/-- Zone enterprise nominal income-tax holiday duration in years (s. 37(b)). -/
def sezEnterpriseTaxHolidayNominalYears : Nat := 10

/-- Hard sunset date for zone enterprise income-tax holiday under s. 37(b) (subs. by Act XXXIV of
2026): 30 June 2035. -/
def sezEnterpriseTaxHolidaySunset : CalDate := ⟨2035, 6, 30⟩

/-- Expiry date of a zone enterprise's income-tax holiday: `min(commenceDate + 10 yrs, 30 June 2035)`
(s. 37(b), as substituted by Act XXXIV of 2026).

**Temporal-scope caveat:** this models the 2026 text prospectively. Section 35(2) provides that
benefits `"shall not be withdrawn prematurely and any change therein shall be to the advantage of
the developer of the SEZ or the enterprise"`; whether the 2035 sunset can shorten the holiday of
an enterprise that already enjoyed the pre-2026 unqualified 10-year holiday is a transitional
question this formalization does not resolve (see `sezEnterpriseTaxHolidayEndUnder`). -/
def sezEnterpriseTaxHolidayEnd (commenceDate : CalDate) : CalDate :=
  CalDate.earlier (commenceDate.addYears sezEnterpriseTaxHolidayNominalYears)
    sezEnterpriseTaxHolidaySunset

/-- Holiday expiry under an explicit scope choice: `sunsetApplies = true` applies the 2026 sunset
(prospective regime); `false` keeps the unqualified 10-year holiday (e.g. if s. 35(2) protects a
benefit already accrued before the 2026 amendment). -/
def sezEnterpriseTaxHolidayEndUnder (sunsetApplies : Bool) (commenceDate : CalDate) : CalDate :=
  if sunsetApplies then sezEnterpriseTaxHolidayEnd commenceDate
  else commenceDate.addYears sezEnterpriseTaxHolidayNominalYears

/-- The 2026 sunset matters only for commencement after 30 June 2025: for commencement on
1 July 2026 the sunset regime ends on 30 June 2035, while the unqualified regime runs to
1 July 2036; for commencement on 1 July 2020 both regimes coincide. -/
theorem sez_enterprise_sunset_scope_divergence :
    sezEnterpriseTaxHolidayEndUnder true ⟨2026, 7, 1⟩ = ⟨2035, 6, 30⟩ ∧
    sezEnterpriseTaxHolidayEndUnder false ⟨2026, 7, 1⟩ = ⟨2036, 7, 1⟩ ∧
    sezEnterpriseTaxHolidayEndUnder true ⟨2020, 7, 1⟩ =
      sezEnterpriseTaxHolidayEndUnder false ⟨2020, 7, 1⟩ := by
  decide +kernel

/-- Whether a new-entrant zone enterprise (s. 15(2)) enjoys income-tax exemption on `taxDate`,
given commercial production commencement on `commenceDate` (ss. 15(2), 37(b)). -/
def sezEnterpriseTaxExemptOn (isNewEntrant : Bool) (commenceDate taxDate : CalDate) : Prop :=
  isNewEntrant = true ∧
  CalDate.onOrBefore commenceDate taxDate ∧
  CalDate.onOrBefore taxDate (sezEnterpriseTaxHolidayEnd commenceDate)

/-- The developer income-tax holiday (5 years) is strictly half the nominal zone-enterprise
income-tax holiday (10 years). -/
theorem sez_developer_half_enterprise_holiday :
    2 * sezDeveloperTaxHolidayYears = sezEnterpriseTaxHolidayNominalYears := by
  decide +kernel

/-- Sunset binding theorem (s. 37(b), Act XXXIV of 2026): an enterprise commencing commercial
production on 1 July 2025 is capped at 30 June 2035 (losing 1 day of its 10th year), whereas an
enterprise commencing on 30 June 2025 enjoys the full 10 years to 30 June 2035, and no enterprise
is exempt on 1 July 2035. -/
theorem sez_enterprise_sunset_2035_boundaries :
    sezEnterpriseTaxHolidayEnd ⟨2025, 6, 30⟩ = ⟨2035, 6, 30⟩ ∧
    sezEnterpriseTaxHolidayEnd ⟨2025, 7, 1⟩ = ⟨2035, 6, 30⟩ ∧
    sezEnterpriseTaxExemptOn true ⟨2025, 7, 1⟩ ⟨2035, 6, 30⟩ ∧
    ¬ sezEnterpriseTaxExemptOn true ⟨2025, 7, 1⟩ ⟨2035, 7, 1⟩ := by
  unfold sezEnterpriseTaxExemptOn sezEnterpriseTaxHolidayEnd CalDate.earlier
    CalDate.addYears sezEnterpriseTaxHolidayNominalYears sezEnterpriseTaxHolidaySunset
  decide +kernel

/-- Pre-existing enterprises (`isNewEntrant = false`) are categorically excluded from SEZ
enterprise income-tax benefits under s. 15(2) on every date. -/
theorem sez_existing_enterprise_excluded (commenceDate taxDate : CalDate) :
    ¬ sezEnterpriseTaxExemptOn false commenceDate taxDate :=
  fun h => Bool.noConfusion h.1

/-- Chapter 87 vehicles are barred from SEZ customs exemption even with BOI verification, while
Chapter 84 industrial machinery qualifies once verified and imported for the statutory
setting-up / installation purpose; a developer's default s. 36(a) entitlement yields to a
development agreement that provides otherwise. -/
theorem sez_customs_chapter_87_exclusion :
    ¬ sezCustomsExemptionEligible 87 true true ∧ sezCustomsExemptionEligible 84 true true ∧
    ¬ sezCustomsExemptionEligible 84 false true ∧
    sezDeveloperDefaultCustomsExemption false 84 true true ∧
    ¬ sezDeveloperDefaultCustomsExemption true 84 true true := by
  unfold sezDeveloperDefaultCustomsExemption sezCustomsExemptionEligible sezExcludedCustomsChapter
  decide +kernel

def sezTribunalText : StatutoryText :=
  { act := "Special Economic Zones Act, 2012"
    citation := "Section 38(4)-(7), (9) [subs. by Act XXXIV of 2026]"
    pdfFile := sezPdf
    pdfPage := 22
    verbatim := "(4) The Tribunal shall consist of a chairman and two other members. | (5) The Chairman of the Tribunal shall be an advocate of known integrity and competence with at least twenty years experience in commercial matters and the members of the tribunal shall be persons of known integrity and having professional experience of at least ten years in the field of law, economics, technology or finance, coupled with experience in the industrial section. (6) The Chairman and members of the Tribunal constituted under sub-section (1) shall hold office for a period of three years and shall be eligible for reappointment for a similar term or terms or until attaining the age of sixty-eight years in the case of the chairman and sixty-two years in the case of a member, whichever is earlier. (7) The Tribunal shall decide a matter expeditiously but not later than three months of its filing before the tribunal. Explanation.- It is clarified that the timeframe for rendering a decision within three months is mandatory and not directory. | (9) Any person aggrieved by an order, judgment or decree of the Tribunal under this section may prefer an appeal to the Supreme Court of Pakistan within sixty days." }

/-- SEZ Appellate Tribunal parameters (s. 38(4)-(7), (9), Act XXXIV of 2026). -/
def sezTribunalSeats : Nat := 3
def sezTribunalChairMinExpYears : Nat := 20
def sezTribunalMemberMinExpYears : Nat := 10
def sezTribunalTermYears : Nat := 3
def sezTribunalChairMaxAge : Nat := 68
def sezTribunalMemberMaxAge : Nat := 62
def sezTribunalDecisionMaxMonths : Nat := 3
def sezTribunalDecisionMandatory : Bool := true
def sezTribunalSupremeCourtAppealDays : Nat := 60

/-- Mandatory SEZ Tribunal decision clock (≤ 3 months) and Supreme Court appeal clock (≤ 60 days). -/
def sezTribunalDecisionTimely (filingMonth decisionMonth : Nat) : Prop :=
  withinClock sezTribunalDecisionMaxMonths filingMonth decisionMonth

def sezSupremeCourtAppealTimely (orderDay appealDay : Nat) : Prop :=
  withinClock sezTribunalSupremeCourtAppealDays orderDay appealDay

/-- SEZ Tribunal qualification & retirement comparison: the Chairman requires double the experience
of a Member (20 vs 10 years) and retires 6 years later (68 vs 62). -/
theorem sez_tribunal_chair_vs_member :
    sezTribunalChairMinExpYears = 2 * sezTribunalMemberMinExpYears ∧
    sezTribunalChairMaxAge = sezTribunalMemberMaxAge + 6 ∧
    sezTribunalDecisionMandatory = true := by
  decide +kernel

/-! ## 2. Safeguard Measures Ordinance, 2002 (Ordinance No. XXXI of 2002, updated through Act XV of 2015) -/

def sgParticipationScheduleText : StatutoryText :=
  { act := "Safeguard Measures Ordinance, 2002"
    citation := "Sections 11(1), 12(1)-(2)"
    pdfFile := safeguardPdf
    pdfPage := 8
    verbatim := "11. Participation of interested parties.−(1) Any interested party desiring to participate in an investigation shall have a period of fifteen days from the date of initiation of the investigation to indicate to the Commission, in writing, of its interest in participating in the investigation: Provided that the Commission may, at its discretion, allow any interests party to indicate its interest in participating in an investigation after the expiry of the fifteen days time period, upon good cause shown. | 12. Schedule for investigation.: ⎯(1) The Commission shall complete a n investigation within four months from the date of its initiation Provided that the Commission may extend such four months period where it deems it necessary for a further period not exceeding two months. (2) Where the application of a provisional measure is to be considered by the Commission, it shall reach its provisional determination no later than forty-five days, from the date of initiation of an investigation: Provided that the Commission may extend such forty-five days period, where it deems it necessary, for a further period not exceeding fifteen days." }

/-- Interested-party notice-of-participation deadline: 15 days from initiation (s. 11(1), extensible
on good cause shown). -/
def sgParticipationTimely (initDay noticeDay : Nat) (goodCauseExtended : Bool) : Prop :=
  initDay ≤ noticeDay ∧ (noticeDay ≤ initDay + 15 ∨ goodCauseExtended = true)

/-- Safeguard investigation completion schedule: 4 months + up to 2 months extension (s. 12(1)). -/
def sgInvestigationTimely (initMonth completeMonth extensionMonths : Nat) : Prop :=
  extensionMonths ≤ 2 ∧ withinClock (4 + extensionMonths) initMonth completeMonth

/-- Provisional safeguard determination schedule: 45 days + up to 15 days extension (s. 12(2)). -/
def sgProvisionalDetTimely (initDay detDay extensionDays : Nat) : Prop :=
  extensionDays ≤ 15 ∧ withinClock (45 + extensionDays) initDay detDay

/-- Maximum investigation duration is 6 months, and maximum provisional determination duration is
60 days. -/
theorem sg_investigation_clocks_max {initM compM extM initD detD extD : Nat}
    (h1 : sgInvestigationTimely initM compM extM)
    (h2 : sgProvisionalDetTimely initD detD extD) :
    withinClock 6 initM compM ∧ withinClock 60 initD detD :=
  ⟨withinClock_mono (Nat.add_le_add_left h1.1 4) h1.2,
   withinClock_mono (Nat.add_le_add_left h2.1 45) h2.2⟩

def sgProvisionalDutyCapText : StatutoryText :=
  { act := "Safeguard Measures Ordinance, 2002"
    citation := "Section 18(3)"
    pdfFile := safeguardPdf
    pdfPage := 11
    verbatim := "(3) A provisional safeguard duty shall be applied for a period not exceeding two hundred days and may be suspended before its date of expiration if so determined by the Federal Government." }

/-- Maximum duration of a provisional safeguard duty: 200 days (s. 18(3)). -/
def sgProvisionalDutyMaxDays : Nat := 200

def sgProvisionalDutyDurationValid (days : Nat) : Prop :=
  days ≤ sgProvisionalDutyMaxDays

def sgProvisionalDecisionText : StatutoryText :=
  { act := "Safeguard Measures Ordinance, 2002"
    citation := "Section 21(1)"
    pdfFile := safeguardPdf
    pdfPage := 12
    verbatim := "(1) Where the report of provisional determination received by the Federal Government pursuant to section 19 contains an affirmative determination of the existence of the factors set forth in clauses (a) and (b) of sub-section (1) of section 18, the Federal Government shall, no later than fifteen days after the receipt of such report from the Commission, take a decision, affirmative or negative, regarding the imposition of provisional safeguard duty on an investigated product" }

def sgFinalDecisionWithdrawalText : StatutoryText :=
  { act := "Safeguard Measures Ordinance, 2002"
    citation := "Sections 24(8), 25"
    pdfFile := safeguardPdf
    pdfPage := 14
    verbatim := "(8) Where the Commission has reached a negative final determination, the Federal Government shall, by notification in the official Gazette, within fifteen days of receipt of the public notice of negative final determination referred to in sub-section (5), withdraw the provisional safeguard duty, if any, imposed on an investigated product. | 25. Decision by the Federal Government to apply definitive safeguard measure. Where the report of final determination received by the Federal Government pursuant to section 24, contains an affirmative determination of serious injury or threat of serious injury, the Federal Government shall, no later than thirty days after the receipt of such report from the Commission, take a decision, affirmative or negative, regarding the imposition of a definitive safeguard measure on an investigated product" }

/-- Federal Government action clocks: 15 days for provisional duty decision (s. 21(1)), 15 days
for withdrawal upon negative final determination (s. 24(8)), 30 days for definitive measure
decision (s. 25). -/
def sgGovtProvisionalDecisionTimely (receiptDay decDay : Nat) : Prop :=
  withinClock 15 receiptDay decDay

def sgGovtNegativeWithdrawalTimely (receiptDay withdrawDay : Nat) : Prop :=
  withinClock 15 receiptDay withdrawDay

def sgGovtDefinitiveDecisionTimely (receiptDay decDay : Nat) : Prop :=
  withinClock 30 receiptDay decDay

/-- Provisional safeguard duty ceiling (200 days) and Federal Government decision clocks
(15 days provisional / withdrawal vs 30 days definitive). -/
theorem sg_provisional_cap_and_govt_clocks (d : Nat) :
    sgProvisionalDutyDurationValid 200 ∧
    ¬ sgProvisionalDutyDurationValid 201 ∧
    sgGovtProvisionalDecisionTimely d (d + 15) ∧
    sgGovtNegativeWithdrawalTimely d (d + 15) ∧
    sgGovtDefinitiveDecisionTimely d (d + 30) := by
  refine ⟨by unfold sgProvisionalDutyDurationValid sgProvisionalDutyMaxDays; decide +kernel,
          by unfold sgProvisionalDutyDurationValid sgProvisionalDutyMaxDays; decide +kernel,
          ⟨Nat.le_add_right d 15, Nat.le_refl _⟩,
          ⟨Nat.le_add_right d 15, Nat.le_refl _⟩,
          ⟨Nat.le_add_right d 30, Nat.le_refl _⟩⟩

def sgDevelopingCountryExemptionText : StatutoryText :=
  { act := "Safeguard Measures Ordinance, 2002"
    citation := "Section 29"
    pdfFile := safeguardPdf
    pdfPage := 16
    verbatim := "29. Non-application of definitive safeguard measure to certain developing countries. Notwithstanding anything contained in this Ordinance a definitive safeguard measure shall not be applied to imports of an investigated product originating from a developing county Member as long as such imports account for no more than three percent of the total imports of the investigated product into Pakistan: Provided that if imports from developing country Members which individually account for less than three per cent of imports of an investigated product into Pakistan, collectively account for more than nine per cent of imports of the investigated product into Pakistan, a definitive safeguard measure may be applied to such imports from those developing country Members." }

/-- Individual developing-country Member de minimis condition (`≤ 3%` of total imports, `total > 0`)
and the proviso's strict `< 3%` individual class whose collective share exceeds `9%` (s. 29). -/
def sgDevCountrySmallEq (countryImports totalImports : Nat) : Prop :=
  0 < totalImports ∧ 100 * countryImports ≤ 3 * totalImports

def sgDevCountryStrictlyUnder3Pct (countryImports totalImports : Nat) : Prop :=
  0 < totalImports ∧ 100 * countryImports < 3 * totalImports

def sgDevCountryCollectiveOverride (collectiveSmallImports totalImports : Nat) : Prop :=
  0 < totalImports ∧ 9 * totalImports < 100 * collectiveSmallImports

/-- Whether imports from a developing-country Member are exempt from a definitive safeguard
measure under s. 29: exempt when individually `≤ 3%` AND not overridden by the proviso (`< 3%`
developing Members collectively exceeding `9%`). Note the literal statutory text uses `"no more
than three percent"` (`≤ 3%`) in the main clause and `"less than three per cent"` (`< 3%`) in
the proviso. -/
def sgDevCountryExempt (countryImports collectiveUnder3Imports totalImports : Nat) : Prop :=
  sgDevCountrySmallEq countryImports totalImports ∧
  ¬ (sgDevCountryStrictlyUnder3Pct countryImports totalImports ∧
     sgDevCountryCollectiveOverride collectiveUnder3Imports totalImports)

/-- **Mathematical pigeonhole consequence of s. 29 proviso:** three developing-country Members each
individually below 3% can NEVER collectively exceed 9% — at least **four** such Members are
mathematically necessary to trigger the collective safeguard override! -/
theorem sg_dev_country_three_cannot_trigger_override {c1 c2 c3 total : Nat}
    (h1 : sgDevCountryStrictlyUnder3Pct c1 total)
    (h2 : sgDevCountryStrictlyUnder3Pct c2 total)
    (h3 : sgDevCountryStrictlyUnder3Pct c3 total) :
    ¬ sgDevCountryCollectiveOverride (c1 + c2 + c3) total := by
  intro hov
  have hsum : 100 * (c1 + c2 + c3) < 9 * total := by
    rw [Nat.mul_add, Nat.mul_add]
    have h12 : 100 * c1 + 100 * c2 < 3 * total + 3 * total := z_add_lt_add h1.2 h2.2
    have h123 : 100 * c1 + 100 * c2 + 100 * c3 < 3 * total + 3 * total + 3 * total :=
      z_add_lt_add h12 h3.2
    have e : 3 * total + 3 * total + 3 * total = 9 * total := by
      rw [← Statutes.z_add_mul, ← Statutes.z_add_mul]
    rw [e] at h123
    exact h123
  exact Nat.not_lt_of_ge (Nat.le_of_lt hsum) hov.2

/-- Witness showing 4 developing-country Members each at 2.5% (25 of 1,000) collectively reach 10%
(`> 9%`) and lose the s. 29 exemption. -/
theorem sg_dev_country_four_trigger_override :
    sgDevCountryStrictlyUnder3Pct 25 1000 ∧
    sgDevCountryCollectiveOverride (25 + 25 + 25 + 25) 1000 ∧
    ¬ sgDevCountryExempt 25 100 1000 := by
  unfold sgDevCountryExempt sgDevCountrySmallEq sgDevCountryStrictlyUnder3Pct
    sgDevCountryCollectiveOverride
  decide +kernel

def sgQuotaBaselineText : StatutoryText :=
  { act := "Safeguard Measures Ordinance, 2002"
    citation := "Section 30(1)-(2)"
    pdfFile := safeguardPdf
    pdfPage := 16
    verbatim := "30. Quota as definitive safeguard measure. ⎯ (1) A definitive safeguard measure in the form of a quota on imports of an investigated product shall not reduce the quantity of those imports below the average level registered in the most recent three representative years for which statistics are available with the Commission. (2) Notwithstanding the provisions of sub-section (1), the Federal Government may, upon clear justification that a different level is necessary to prevent or remedy serious injury or threat of serious injury, apply a quota which reduces the quantity of imports of an investigated product below the average level registered in the most recent three representative years for which statistics are available." }

def sgDurationAndLiberalisationText : StatutoryText :=
  { act := "Safeguard Measures Ordinance, 2002"
    citation := "Sections 30(6), 32, 33"
    pdfFile := safeguardPdf
    pdfPage := 17
    verbatim := "(6) Notwithstanding the provisions of section 34, a definitive safeguard measure in the form of a quota allocated on the alternative basis provided for in sub-section (5) shall not be extended beyond the initial period of its application. | 32. Duration of definitive safeguard measure. A definitive safeguard measure shall be applied for a period of no more than four years, including the period of application of any provisional measure, unless it is extended as provided for in section 35: Provided that the total duration of a definitive safeguard measure, including the period of application of any provisional measure, the period of initial application, and any extension thereof pursuant to section 36, shall not exceed ten years. 33. Progressive liberalisation. A definitive safeguard measure whose period of application exceeds one year shall be progressively liberalised at regular intervals during the period of application in accordance with the schedule published in the public notice of application of a definitive safeguard measure referred to in section 26." }

/-- Quota quantity floor under s. 30(1)-(2): `3 * quota ≥ y1 + y2 + y3` (average of 3 most recent
representative years), unless clear justification is shown under s. 30(2). -/
def sgQuotaFloorOk (y1 y2 y3 quota : Nat) (hasClearJustification : Bool) : Prop :=
  y1 + y2 + y3 ≤ 3 * quota ∨ hasClearJustification = true

/-- Safeguard duration caps in years (ss. 32, 35(8), 30(6)):
- initial duration (including provisional measure): `≤ 4` years;
- extension duration: `0` if allocated under s. 30(5) alternative quota, else `≤ 6` years;
- total duration (provisional + initial + extension): `≤ 10` years.
Note: provisional period `provDays ≤ 200` is counted inside the initial/total window (s. 32). -/
def sgInitialMaxYears : Nat := 4
def sgExtensionMaxYears : Nat := 6
def sgTotalMaxYears : Nat := 10

def sgDurationValid (initialInclProvYears extensionYears : Nat)
    (isAltQuotaAlloc : Bool) : Prop :=
  initialInclProvYears ≤ sgInitialMaxYears ∧
  (isAltQuotaAlloc = true → extensionYears = 0) ∧
  extensionYears ≤ sgExtensionMaxYears ∧
  initialInclProvYears + extensionYears ≤ sgTotalMaxYears

/-- Progressive liberalisation is mandatory whenever duration exceeds 1 year (s. 33). -/
def sgProgressiveLiberalisationRequired (durationYears : Nat) : Prop :=
  1 < durationYears

def sgMidTermReviewAndExtAppText : StatutoryText :=
  { act := "Safeguard Measures Ordinance, 2002"
    citation := "Sections 34(1), (4), (6), 35(1)"
    pdfFile := safeguardPdf
    pdfPage := 18
    verbatim := "34. Review.⎯(1) If the duration of a definitive safeguard measure, including the period of application of any provisional safeguard duty, exceeds three years, not later than the mid-term of the period of application of such measure, the Commission shall examine the situation | (4) The Federal Government shall, no later than thirty days of the receipt of a report under sub-section (3), notify its decision whether to maintain or withdraw a definitive safeguard measure under review or to increase the pace of its liberalisation | (6) Any review initiated pursuant to sub-section (1) shall be concluded by the Commission within a period not exceeding four months from the date of initiation, of such review: Provided that the Commission may where it deems necessary extend four months period by a further period not exceeding two months. | 35. Extension of definitive safeguard measure.⎯(1) If domestic industry considers that there is a continuing need to apply a definitive safeguard measure beyond its initial period of application, it may, submit a written application to the Commission requesting extension of the measure, not later than four months before the end of the initial period of application of such measure." }

def sgExtensionCapAndReapp1Text : StatutoryText :=
  { act := "Safeguard Measures Ordinance, 2002"
    citation := "Sections 35(8), 36(1)"
    pdfFile := safeguardPdf
    pdfPage := 19
    verbatim := "(8) Subject to the provisions of sub-section (6) of section 30, a definitive safeguard measure may be extended for a period of not more than six years. | 36. Reapplication of a safeguard measure.⎯(1) No new safeguard measure shall be applied for a period of at least two years to imports of a product which was the subject of a definitive safeguard measure first applied after the 1st day of January, 1995." }

/-- Mid-term review is mandatory whenever total duration (including provisional duty) exceeds
3 years, and must occur not later than the mid-term (`2 * reviewMonth ≤ totalMonths`) (s. 34(1)).
**Whole-year granularity caveat:** `sgMidTermReviewRequired` counts whole years only, so a
3-year-1-month measure (`3` whole years) does NOT register as exceeding 3 years even though it
does; use the month-exact `sgMidTermReviewRequiredMonths` (`> 36` months) for such durations. -/
def sgMidTermReviewRequired (totalDurationYears : Nat) : Prop :=
  3 < totalDurationYears

/-- Month-exact s. 34(1) trigger: total duration (incl. provisional duty) exceeds 36 months. -/
def sgMidTermReviewRequiredMonths (totalDurationMonths : Nat) : Prop :=
  36 < totalDurationMonths

/-- Granularity caveat witnessed: a 37-month (3 yrs 1 month) measure triggers the s. 34(1) review
although its whole-year count `3` does not; exactly 36 months does not trigger it; and every
whole-year trigger is also a month-exact trigger. -/
theorem sg_midterm_whole_year_granularity :
    ¬ sgMidTermReviewRequired 3 ∧
    sgMidTermReviewRequiredMonths 37 ∧
    ¬ sgMidTermReviewRequiredMonths 36 ∧
    (∀ y, sgMidTermReviewRequired y → sgMidTermReviewRequiredMonths (12 * y)) := by
  refine ⟨by unfold sgMidTermReviewRequired; decide +kernel,
          by unfold sgMidTermReviewRequiredMonths; decide +kernel,
          by unfold sgMidTermReviewRequiredMonths; decide +kernel, ?_⟩
  intro y h
  exact Nat.lt_of_lt_of_le (by decide +kernel : 36 < 12 * 4) (Nat.mul_le_mul_left 12 h)

def sgMidTermReviewTimely (totalDurationMonths reviewMonth : Nat) : Prop :=
  2 * reviewMonth ≤ totalDurationMonths

/-- Review conclusion clock: 4 months + up to 2 months extension (s. 34(6)); Federal Government
decision on review report: ≤ 30 days (s. 34(4)). -/
def sgReviewConclusionTimely (initMonth endMonth extMonths : Nat) : Prop :=
  extMonths ≤ 2 ∧ withinClock (4 + extMonths) initMonth endMonth

def sgReviewDecisionTimely (reportReceiptDay decDay : Nat) : Prop :=
  withinClock 30 reportReceiptDay decDay

/-- Extension application deadline: at least 4 months before the end of the initial period
(s. 35(1)). -/
def sgExtensionAppTimely (startMonth appMonth initialEndMonth : Nat) : Prop :=
  startMonth ≤ appMonth ∧ appMonth + 4 ≤ initialEndMonth

/-- **Structural consistency of ss. 32 & 35(8):** any initial duration `≤ 4` years and extension
`≤ 6` years automatically satisfies the 10-year developing-country maximum ceiling, whereas an
alternative-allocation quota (s. 30(6)) is strictly capped at 4 years total. -/
theorem sg_duration_caps_consistent (initY extY : Nat)
    (hi : initY ≤ 4) (he : extY ≤ 6) :
    sgDurationValid initY extY false ∧
    (sgDurationValid initY extY true → initY + extY ≤ 4) := by
  refine ⟨⟨hi, fun h => Bool.noConfusion h, he, z_add_le_add hi he⟩, ?_⟩
  intro h
  rw [h.2.1 rfl, Nat.add_zero]
  exact h.1

/-- **Hierarchy of oversight triggers:** every safeguard measure triggering a mandatory mid-term
review (`> 3` years, s. 34(1)) also triggers mandatory progressive liberalisation (`> 1` year,
s. 33). -/
theorem sg_midterm_implies_liberalisation {durYears : Nat}
    (h : sgMidTermReviewRequired durYears) :
    sgProgressiveLiberalisationRequired durYears :=
  Nat.lt_trans (by decide +kernel) h

/-- For a 48-month (4-year) safeguard measure, mid-term review at month 24 is timely while month 25
is late, an extension application must be filed by month 44 (`44 + 4 ≤ 48`), and the 3-year quota
average floor requires `3 * quota ≥ y1 + y2 + y3` absent clear justification. -/
theorem sg_midterm_and_extension_48mo_boundaries :
    sgMidTermReviewTimely 48 24 ∧
    ¬ sgMidTermReviewTimely 48 25 ∧
    sgExtensionAppTimely 0 44 48 ∧
    ¬ sgExtensionAppTimely 0 45 48 ∧
    sgQuotaFloorOk 100 100 100 100 false ∧
    ¬ sgQuotaFloorOk 100 100 100 99 false ∧
    sgQuotaFloorOk 100 100 100 99 true := by
  unfold sgMidTermReviewTimely sgExtensionAppTimely sgQuotaFloorOk; decide +kernel

def sgReapplicationText : StatutoryText :=
  { act := "Safeguard Measures Ordinance, 2002"
    citation := "Section 36(2)-(3)"
    pdfFile := safeguardPdf
    pdfPage := 20
    verbatim := "(2) No safeguard measure shall be applied again to the imports of a product which has been subject to such a measure, taken after the 1st day of January, 1995 unless a period equal to one-half of the duration of the earlier definitive safeguard measure on that product has elapsed and the period of non-application of a safeguard measure on such product is at least two years. (3) Notwithstanding the provisions or sub-sections (1) and (2), a safeguard measure with a duration of one hundred and eighty days or less may be applied to the imports of a product which was the subject of an earlier safeguard measure if⎯ (a) at least one year has elapsed since the date of imposition of the earlier safeguard measure on the imports of that product; and (b) a safeguard measure has not been applied on imports of the product more than twice in the five years period immediately preceding the date on which the new safeguard measure is to take effect." }

/-- WTO Uruguay Round cutoff date for s. 36 re-application cooling-off rules: 1 January 1995. -/
def sgReappCutoffDate : CalDate := ⟨1995, 1, 1⟩

/-- General re-application cooling-off rule (s. 36(1)-(2), in years): non-application gap must be
at least 2 years AND at least half the duration of the earlier definitive safeguard measure
(`2 ≤ gapYears ∧ earlierDurationYears ≤ 2 * gapYears`). -/
def sgReappGeneralAllowed (earlierDurationYears gapYears : Nat) : Prop :=
  2 ≤ gapYears ∧ earlierDurationYears ≤ 2 * gapYears

/-- Short-measure re-application exception (s. 36(3)): a new measure of `≤ 180` days may be
applied if at least 1 year has elapsed since imposition of the earlier measure AND a safeguard
measure was applied at most twice (`≤ 2`) in the immediately preceding 5 years. -/
def sgReappShortExceptionAllowed (newDurationDays yearsSinceEarlierImposition
    priorCountIn5Years : Nat) : Prop :=
  newDurationDays ≤ 180 ∧ 1 ≤ yearsSinceEarlierImposition ∧ priorCountIn5Years ≤ 2

/-- **Exact cooling-off threshold theorem (s. 36(1)-(2)):**
- For any earlier measure of `≤ 4` years, the 2-year floor alone is sufficient (`gap ≥ 2` suffices).
- For an earlier measure at the 10-year maximum, at least 5 full years of non-application are
  required (4 years fails, 5 years succeeds). -/
theorem sg_reapp_cooling_off_thresholds :
    (∀ d g : Nat, d ≤ 4 → 2 ≤ g → sgReappGeneralAllowed d g) ∧
    ¬ sgReappGeneralAllowed 10 4 ∧
    sgReappGeneralAllowed 10 5 := by
  refine ⟨fun d g hd hg => ⟨hg, Nat.le_trans hd (Nat.mul_le_mul_left 2 hg)⟩, ?_, ?_⟩
  · unfold sgReappGeneralAllowed; decide +kernel
  · unfold sgReappGeneralAllowed; decide +kernel

/-- Exact boundary of the s. 36(3) short-measure exception: 180 days with 2 prior measures in 5
years passes, while 181 days or 3 prior measures fails. -/
theorem sg_reapp_short_exception_boundaries :
    sgReappShortExceptionAllowed 180 1 2 ∧
    ¬ sgReappShortExceptionAllowed 181 1 2 ∧
    ¬ sgReappShortExceptionAllowed 180 1 3 := by
  unfold sgReappShortExceptionAllowed; decide +kernel

def sgRemovalOfDifficultiesText : StatutoryText :=
  { act := "Safeguard Measures Ordinance, 2002"
    citation := "Section 45 proviso"
    pdfFile := safeguardPdf
    pdfPage := 21
    verbatim := "Provided that no such power shall be exercised after the expiry of two years from the commencement of this Ordinance." }

/-- Removal-of-difficulties sunset in years from commencement (s. 45 proviso). -/
def sgRemovalOfDifficultiesYears : Nat := 2

/-! ## 3. Plant Breeders' Rights Act, 2016 (Act No. L of 2016) -/

/-- Plant categories governing novelty grace periods (s. 12(2)(a)(ii)) and certificate terms
(s. 24). -/
inductive PbrPlantKind where
  | treeOrVine
  | otherPlant
  deriving Repr, DecidableEq

def pbrNoveltyDomesticText : StatutoryText :=
  { act := "Plant Breeders' Rights Act, 2016"
    citation := "Section 12(2)(a)(i)"
    pdfFile := pbrPdf
    pdfPage := 9
    verbatim := "(2) For the purposes of this Act a new plant variety shall be deemed to be,- (a) novel, provided that that- (i) it has not been sold or marketed by or with the agreement of the applicant, for more than one year in Pakistan before filing of the application for a certificate under this Act;" }

def pbrNoveltyForeignText : StatutoryText :=
  { act := "Plant Breeders' Rights Act, 2016"
    citation := "Section 12(2)(a)(ii)"
    pdfFile := pbrPdf
    pdfPage := 10
    verbatim := "(ii) it has not been sold or marketed by or with the agreement of the applicant, for more than six years in the case of trees or vines and for more than four years in the case of all other plants in a foreign country before filing of the application for a certificate under this Act;" }

/-- Domestic novelty grace period in Pakistan (years before filing): 1 year for all plants
(s. 12(2)(a)(i)). -/
def pbrDomesticNoveltyGraceYears : Nat := 1

/-- Foreign novelty grace period (years before filing): 6 years for trees/vines, 4 years for all
other plants (s. 12(2)(a)(ii)). -/
def pbrForeignNoveltyGraceYears : PbrPlantKind → Nat
  | .treeOrVine => 6
  | .otherPlant => 4

/-- Novelty eligibility predicate: neither domestic commercial exploitation exceeds 1 year nor
foreign exploitation exceeds the kind-specific grace ceiling (s. 12(2)(a)). -/
def pbrIsNovel (kind : PbrPlantKind) (domesticSaleYears foreignSaleYears : Nat) : Prop :=
  domesticSaleYears ≤ pbrDomesticNoveltyGraceYears ∧
  foreignSaleYears ≤ pbrForeignNoveltyGraceYears kind

/-- Foreign novelty grace strictly exceeds domestic grace for every plant kind, and trees/vines
receive 2 more years abroad than other plants. -/
theorem pbr_novelty_grace_ordering (k : PbrPlantKind) :
    pbrDomesticNoveltyGraceYears < pbrForeignNoveltyGraceYears k ∧
    pbrForeignNoveltyGraceYears .treeOrVine = pbrForeignNoveltyGraceYears .otherPlant + 2 := by
  cases k <;> decide +kernel

def pbrPublicBreederCoolingText : StatutoryText :=
  { act := "Plant Breeders' Rights Act, 2016"
    citation := "Section 13(6)"
    pdfFile := pbrPdf
    pdfPage := 11
    verbatim := "(6) The breeders working in the public sector will be eligible to register a variety under their own name at least five years after retirement or leaving government service." }

/-- Post-retirement / post-service cooling-off period for public-sector breeders to register a
variety in their own name: at least 5 years (s. 13(6)).
**Whole-year granularity caveat:** this year-number predicate treats leaving service on
31 Dec 2020 and applying on 1 Jan 2025 as a 5-year gap (`2020 + 5 ≤ 2025`), although only 4 years
and 1 day have elapsed; use the date-exact `pbrPublicBreederSelfRegEligibleOn`. -/
def pbrPublicBreederSelfRegEligible (exitYear applyYear : Nat) : Prop :=
  elapsedAtLeast 5 exitYear applyYear

/-- Date-exact s. 13(6) cooling-off: application on or after the 5th anniversary of leaving
government service (anniversary per `CalDate.addYears`). -/
def pbrPublicBreederSelfRegEligibleOn (exitDate applyDate : CalDate) : Prop :=
  CalDate.onOrBefore (exitDate.addYears 5) applyDate

/-- Granularity caveat witnessed: 31 Dec 2020 → 1 Jan 2025 passes the whole-year test but is only
4 years and 1 day, so it fails the date-exact test; 31 Dec 2025 is the first eligible date. -/
theorem pbr_public_breeder_whole_year_caveat :
    pbrPublicBreederSelfRegEligible 2020 2025 ∧
    ¬ pbrPublicBreederSelfRegEligibleOn ⟨2020, 12, 31⟩ ⟨2025, 1, 1⟩ ∧
    ¬ pbrPublicBreederSelfRegEligibleOn ⟨2020, 12, 31⟩ ⟨2025, 12, 30⟩ ∧
    pbrPublicBreederSelfRegEligibleOn ⟨2020, 12, 31⟩ ⟨2025, 12, 31⟩ := by
  unfold pbrPublicBreederSelfRegEligible pbrPublicBreederSelfRegEligibleOn elapsedAtLeast
  decide +kernel

def pbrGmTerminatorText : StatutoryText :=
  { act := "Plant Breeders' Rights Act, 2016"
    citation := "Section 15(c)-(d)"
    pdfFile := pbrPdf
    pdfPage := 11
    verbatim := "(c) be accompanied by an affidavit sworn by the applicant declaring that such variety does not contain any gene or gene sequence involving terminator technology;" }

def pbrGmBiosafetyText : StatutoryText :=
  { act := "Plant Breeders' Rights Act, 2016"
    citation := "Section 15(d)"
    pdfFile := pbrPdf
    pdfPage := 12
    verbatim := "(d) in case of genetically modified plant variety, provide a certificate from the National Bio-safety Committee constituted by the Federal Government to this effect that the genetically modified plant variety shall have no adverse effect on the environment, human, animal or plant life and health;" }

/-- Bio-safety & anti-terminator filing gate for plant variety applications (s. 15(c)-(d)). -/
def pbrApplicationBioGateOk (hasNoTerminatorAffidavit isGm hasNbcCertificate : Bool) : Prop :=
  hasNoTerminatorAffidavit = true ∧ (isGm = true → hasNbcCertificate = true)

def pbrAcceptanceAndOppositionText : StatutoryText :=
  { act := "Plant Breeders' Rights Act, 2016"
    citation := "Sections 17(1), 19(1)-(2)"
    pdfFile := pbrPdf
    pdfPage := 13
    verbatim := "17. Amending the application. - (1) On receipt of an application, the Registrar may, within three months after making any such inquiry, as he thinks fit with respect to the particulars contained in such application, accept the application or make the acceptance subject to such conditions or limitations as he may deem fit. | 19. Opposition to protection. - (1) At any time, within four months from the date of advertisement of an application under section 18, any person may give notice in writing and with documentary evidence to the Registrar of opposition to the grant of rights | (2) Where a notice is given under sub-section (1), the Registrar shall give a notice of the opposition to the applicant, along with a copy of such notice of opposition, within two months from the receipt of the notice of opposition and the applicant shall send within two months of the receipt of" }

def pbrCounterStatementDefaultText : StatutoryText :=
  { act := "Plant Breeders' Rights Act, 2016"
    citation := "Section 19(2) (contd.)"
    pdfFile := pbrPdf
    pdfPage := 14
    verbatim := "this notice of opposition to the Registrar a counter statement of the grounds on which he relies for his application, and if he does not do so, he shall be deemed to have abandoned his application." }

/-- Acceptance clock (s. 17(1)): the Registrar may accept `"within three months after making any
such inquiry, as he thinks fit"` — the 3 months run from the **completion of the Registrar's
inquiry**, not from receipt of the application (the inquiry itself has no fixed statutory clock).

Three-stage opposition pipeline (s. 19(1)-(2)): ≤ 4 months from advertisement for opposition,
≤ 2 months from receipt of the opposition for the Registrar to give notice to the applicant, and
≤ 2 months **from the applicant's receipt of that notice** for the counter-statement. -/
def pbrAcceptanceInquiryTimely (inquiryMonth acceptMonth : Nat) : Prop :=
  withinClock 3 inquiryMonth acceptMonth

def pbrOppositionNoticeTimely (advertMonth oppMonth : Nat) : Prop :=
  withinClock 4 advertMonth oppMonth

def pbrOppositionForwardTimely (oppMonth fwdMonth : Nat) : Prop :=
  withinClock 2 oppMonth fwdMonth

/-- Counter-statement clock (s. 19(2)): `"within two months of the receipt of this notice of
opposition"` — measured from the applicant's **receipt**, not from the Registrar's forwarding. -/
def pbrCounterStatementTimely (applicantReceiptMonth counterMonth : Nat) : Prop :=
  withinClock 2 applicantReceiptMonth counterMonth

/-- General opposition pipeline bound with a delivery lag: if the applicant receives the
Registrar's notice within `lag` months of forwarding, the counter-statement falls within
`4 + 2 + lag + 2` months of advertisement. -/
theorem pbr_opposition_pipeline_with_receipt_lag {adv opp fwd rcpt ctr lag : Nat}
    (h1 : pbrOppositionNoticeTimely adv opp)
    (h2 : pbrOppositionForwardTimely opp fwd)
    (hr : withinClock lag fwd rcpt)
    (h3 : pbrCounterStatementTimely rcpt ctr) :
    withinClock (4 + 2 + lag + 2) adv ctr :=
  withinClock_trans (withinClock_trans (withinClock_trans h1 h2) hr) h3

/-- Combined opposition pipeline bound: from advertisement to applicant's counter-statement takes
at most `4 + 2 + 2 = 8` months when all three statutory clocks are observed **and the applicant
receives the Registrar's notice on the day it is forwarded** (`rcpt = fwd`, an explicit
immediate-receipt assumption; with delivery delay see `pbr_opposition_pipeline_with_receipt_lag`). -/
theorem pbr_opposition_pipeline_8_months {adv opp fwd rcpt ctr : Nat}
    (h1 : pbrOppositionNoticeTimely adv opp)
    (h2 : pbrOppositionForwardTimely opp fwd)
    (hImmediate : rcpt = fwd)
    (h3 : pbrCounterStatementTimely rcpt ctr) :
    withinClock 8 adv ctr := by
  rw [hImmediate] at h3
  exact withinClock_trans (withinClock_trans h1 h2) h3

def pbrTermAndRevocationText : StatutoryText :=
  { act := "Plant Breeders' Rights Act, 2016"
    citation := "Sections 24, 27"
    pdfFile := pbrPdf
    pdfPage := 16
    verbatim := "24. Term of the certificate. Subject to section 29, the term of the certificate shall be twentyfive years in the case of trees and vines and twenty years in the case of all other plants from the date of filing of the application. | 27. Revocation of certificate by the Registrar.- At any time within twelve months after the grant of a certificate, any person interested who did not oppose the grant of the certificate may make an application to the Registrar for an order revoking the certificate on any one or more of the grounds upon which the grant of the certificate could have been opposed: Provided that when an action for infringement or proceedings for the revocation, of a certificate is pending in any court, an application to the Registrar under this section shall not be made except with the leave of the court." }

/-- Certificate protection term in years from filing date: 25 years for trees and vines, 20 years
for all other plants (s. 24, subject to annual fee payment under s. 29). -/
def pbrCertificateTermYears : PbrPlantKind → Nat
  | .treeOrVine => 25
  | .otherPlant => 20

/-- Trees and vines enjoy exactly 5 additional years of plant breeders' right protection compared
to all other plants. -/
theorem pbr_term_trees_exceeds_other_by_5 :
    pbrCertificateTermYears .treeOrVine = pbrCertificateTermYears .otherPlant + 5 := by
  decide +kernel

/-- Revocation application before Registrar (s. 27): within 12 months of grant, by a non-opposing
interested person, with court leave required if court infringement/revocation proceedings are
pending. -/
def pbrRegistrarRevocationAllowed (grantMonth appMonth : Nat)
    (didOppose courtPending hasCourtLeave : Bool) : Prop :=
  withinClock 12 grantMonth appMonth ∧
  didOppose = false ∧
  (courtPending = true → hasCourtLeave = true)

def pbrDenominationOppText : StatutoryText :=
  { act := "Plant Breeders' Rights Act, 2016"
    citation := "Section 31(2)"
    pdfFile := pbrPdf
    pdfPage := 17
    verbatim := "if within sixty days from the date of the advertisement any person gives notice to the Registrar in the prescribed manner of opposition to the application, the Registrar shall, after hearing the parties if so required, decide the matter." }

/-- Opposition clock for alteration of denomination of a protected variety: ≤ 60 days from
advertisement (s. 31(2)). -/
def pbrDenominationOppTimely (advertDay oppDay : Nat) : Prop :=
  withinClock 60 advertDay oppDay

def pbrCompulsoryLicenseText : StatutoryText :=
  { act := "Plant Breeders' Rights Act, 2016"
    citation := "Sections 33(1)(e), 34"
    pdfFile := pbrPdf
    pdfPage := 19
    verbatim := "(e) the Registrar may after the expiry of three years from the date of grant of a certificate and after seeking advice of the Committee, even without the consent of the owner of the certificate decide that a Government agency, or a third person who makes an application to the Registrar in the prescribed manner in this behalf, may exploit the rights under the certificate. | 34. Duration of compulsory license.- The Registrar shall determine the duration of the compulsory licenses granted under this Act and such duration may vary from case to case keeping in view the gestation periods of the plant variety and other relevant facts but in any case the term of compulsory license shall not exceed five years from the date of grant." }

/-- Maximum duration of a compulsory licence: 5 years from its grant (s. 34). -/
def pbrCompulsoryLicenseMaxYears : Nat := 5

/-- Compulsory license timing & duration bounds (ss. 33(1)(e), 34): grant only after expiry of 3
years from certificate grant (`grantYear + 3 ≤ clGrantYear`), and duration `≤ 5` years. -/
def pbrCompulsoryLicenseValid (certGrantYear clGrantYear clDurationYears : Nat) : Prop :=
  elapsedAtLeast 3 certGrantYear clGrantYear ∧ clDurationYears ≤ pbrCompulsoryLicenseMaxYears

def pbrInfringementLimitationText : StatutoryText :=
  { act := "Plant Breeders' Rights Act, 2016"
    citation := "Sections 39(3), 40(1)-(2)"
    pdfFile := pbrPdf
    pdfPage := 20
    verbatim := "(3) A court of competent jurisdiction, having ruled in favour of the owner of the certificate, shall decree an appropriate remedy. In every case, the court may award damages to the owner of the right at least equal in amount to the losses suffered by the owner or any other relief which the court may deem appropriate. 40. Time limitation on an infringement suit, notice of infringement.-(1) No suit for infringement of a certificate shall be brought after three years following any alleged occurrence of infringement. (2) Damages will not be assessed against a defendant for infringement committed before actual or constructive notice is given to the defendant that the concerned variety is a protected plant variety." }

/-- Infringement suit limitation (≤ 3 years from alleged infringement, s. 40(1)), damages notice
gate (no damages before actual or constructive notice, s. 40(2)), and damages floor (`≥ losses`,
s. 39(3)). -/
def pbrInfringementSuitTimely (infringeYear suitYear : Nat) : Prop :=
  withinClock 3 infringeYear suitYear

def pbrInfringementDamagesValid (hadNotice : Bool) (ownerLoss damagesAwarded : Nat) : Prop :=
  (hadNotice = false → damagesAwarded = 0) ∧
  (hadNotice = true → ownerLoss ≤ damagesAwarded)

def pbrPenaltiesTransitionalRoyaltyAppealText : StatutoryText :=
  { act := "Plant Breeders' Rights Act, 2016"
    citation := "Sections 41, 42, 45(1) proviso, 46"
    pdfFile := pbrPdf
    pdfPage := 21
    verbatim := "41. Offences and Penalties.- Penalties for contravention of this Act or rules framed thereunder, shall be prescribed. | 42. Transitional provision.- The plant varieties already registered and released or commercialized which do not conform to the criteria of novelty may apply for a certificate within two years of the commencement of this Act. If the certificate is granted, the term of certificate will be reduced by the number of years between the time the variety was released, registered or commercialized and the time the application for a certificate was submitted. | Provided that in case of an applicant under sub-section (4) of section 13, the scientist, breeder or a group of scientists or breeders and their team involved in the development of a new plant variety shall be entitled to a minimum of forty percent of the royalty or the profits gained by the institute through any commercial deal: | 46. Appeal.- Any person aggrieved by the decision of the Registrar or the Court of District Judge may, within sixty days of the decision, prefer an appeal to High Court having jurisdiction." }

/-- Notable statutory finding: s. 41 of the Plant Breeders' Rights Act fixes no statutory criminal
or monetary penalty ceiling in the Act itself — penalties are wholly delegated to rules. -/
def pbrHasStatutoryPenaltyCeiling : Bool := false

/-- Transitional application window (≤ 2 years from commencement) and reduced certificate term
(full term minus years elapsed between the variety's reference event and application, saturating
at 0) (s. 42).

**Event-selection convention:** s. 42 reduces the term by the years `"between the time the
variety was released, registered or commercialized and the time the application for a
certificate was submitted"` without saying which event controls when they fall in different
years. `pbrTransitionalTermYears` takes the chosen reference year directly; the convention adopted
by `pbrTransitionalEventYear` is the **earliest** of the registration, release, and
commercialization years (yielding the largest reduction). -/
def pbrTransitionalAppTimely (commenceYear appYear : Nat) : Prop :=
  withinClock 2 commenceYear appYear

def pbrTransitionalTermYears (kind : PbrPlantKind) (eventYear appYear : Nat) : Nat :=
  pbrCertificateTermYears kind - (appYear - eventYear)

/-- Reference event year under the earliest-event convention: the earliest of the registration,
release, and commercialization years (s. 42). -/
def pbrTransitionalEventYear (registeredYear releasedYear commercializedYear : Nat) : Nat :=
  min registeredYear (min releasedYear commercializedYear)

def pbrTransitionalTermYearsFromEvents (kind : PbrPlantKind)
    (registeredYear releasedYear commercializedYear appYear : Nat) : Nat :=
  pbrTransitionalTermYears kind
    (pbrTransitionalEventYear registeredYear releasedYear commercializedYear) appYear

/-- Research scientist / breeder team royalty floor: at least 40% (`2 * total ≤ 5 * share`) of
the royalty or profits gained by the institute (s. 45(1) proviso). The statute imposes no
positivity requirement on the royalty itself: where the institute gains nothing (`total = 0`),
the floor is met by a zero share. Note the statute's drafting slip citing `s. 13(4)` (legal
representatives) instead of `s. 13(5)` (public-sector research institutes). -/
def pbrScientistRoyaltyFloorOk (totalRoyalty scientistShare : Nat) : Prop :=
  scientistShare ≤ totalRoyalty ∧ 2 * totalRoyalty ≤ 5 * scientistShare

/-- High Court appeal clock against decisions of the Registrar or District Judge: ≤ 60 days
(s. 46). -/
def pbrHighCourtAppealDays : Nat := 60

def pbrHighCourtAppealTimely (decisionDay appealDay : Nat) : Prop :=
  withinClock pbrHighCourtAppealDays decisionDay appealDay

/-- Transitional term reduction is bounded by the full statutory term, and an older variety
commercialized for at least 20 years (other plants) or 25 years (trees/vines) receives 0
remaining years of protection under s. 42. -/
theorem pbr_transitional_term_bounds (k : PbrPlantKind) (rel app : Nat) :
    pbrTransitionalTermYears k rel app ≤ pbrCertificateTermYears k ∧
    pbrTransitionalTermYears .otherPlant 1997 2017 = 0 ∧
    pbrTransitionalTermYears .treeOrVine 1997 2017 = 5 := by
  refine ⟨Nat.sub_le _ _, by decide +kernel, by decide +kernel⟩

/-- Event-selection convention witnessed (s. 42): a variety registered in 2010, released in 2012,
and commercialized in 2008, applying in 2017, is measured from 2008 (earliest event), leaving
11 of 20 years; measuring from registration alone would have left 13. -/
theorem pbr_transitional_event_convention :
    pbrTransitionalEventYear 2010 2012 2008 = 2008 ∧
    pbrTransitionalTermYearsFromEvents .otherPlant 2010 2012 2008 2017 = 11 ∧
    pbrTransitionalTermYears .otherPlant 2010 2017 = 13 := by
  decide +kernel

/-- The 40% royalty floor carries no positivity requirement: a zero share of a zero royalty
satisfies it, while any positive share of a zero royalty exceeds the total. -/
theorem pbr_scientist_royalty_zero_total :
    pbrScientistRoyaltyFloorOk 0 0 ∧ ¬ pbrScientistRoyaltyFloorOk 0 1 := by
  unfold pbrScientistRoyaltyFloorOk; decide +kernel

/-- Scientist royalty floor boundary check: Rs. 400,000 of Rs. 1,000,000 satisfies the 40% floor;
Rs. 399,999 fails. -/
theorem pbr_scientist_royalty_40_boundary :
    pbrScientistRoyaltyFloorOk 1000000 400000 ∧
    ¬ pbrScientistRoyaltyFloorOk 1000000 399999 := by
  unfold pbrScientistRoyaltyFloorOk; decide +kernel

/-- PBR procedural gates: public-sector breeder self-registration requires ≥ 5 years after leaving
service (whole-year test; see `pbr_public_breeder_whole_year_caveat`); Registrar revocation fails if
court action is pending without leave; compulsory licence requires ≥ 3 years from grant and lasts
≤ 5 years; infringement damages are zero without notice. -/
theorem pbr_procedural_and_remedy_gates :
    ¬ pbrPublicBreederSelfRegEligible 2020 2024 ∧
    pbrPublicBreederSelfRegEligible 2020 2025 ∧
    ¬ pbrApplicationBioGateOk true true false ∧
    pbrApplicationBioGateOk true false false ∧
    ¬ pbrRegistrarRevocationAllowed 10 15 false true false ∧
    pbrRegistrarRevocationAllowed 10 15 false true true ∧
    ¬ pbrCompulsoryLicenseValid 2020 2022 5 ∧
    pbrCompulsoryLicenseValid 2020 2023 5 ∧
    ¬ pbrInfringementDamagesValid false 50000 1 ∧
    pbrInfringementDamagesValid false 50000 0 ∧
    pbrInfringementDamagesValid true 50000 50000 := by
  unfold pbrPublicBreederSelfRegEligible pbrApplicationBioGateOk
    pbrRegistrarRevocationAllowed pbrCompulsoryLicenseValid pbrCompulsoryLicenseMaxYears
    pbrInfringementDamagesValid withinClock elapsedAtLeast
  decide +kernel

/-! ## 4. Seed Act, 1976 (Act No. XXIX of 1976, updated through Act VII of 2015 and Act XXXVI of 2024) -/

def seedAuthorityGovernanceText : StatutoryText :=
  { act := "Seed Act, 1976"
    citation := "Sections 3A(2)-(4), 3B(1), (3) [subs. by Act XXXVI of 2024]"
    pdfFile := seedPdf
    pdfPage := 7
    verbatim := "(2) The Chairperson of the Authority shall be an eminent professional of known integrity and having minimum experience of ten years in the field of agriculture. (3) The term of the office of the Chairperson and Members shall be three years, extendable for a further period of two years. (4) Any person ceasing to be the Chairperson or member by reason of the expiry of the term of his office, or by resignation, shall be eligible for re-appointment. | 3B. Meeting of the Authority.-(1) The Authority shall meet at least once each month on such date, time and place as may be fixed by the Chairperson. | (3) The quorum for a meeting of the Authority shall be the Chairperson and simple majority of the members." }

/-- National Seed Development and Regulatory Authority governance parameters (ss. 3A, 3B,
substituted by Act XXXVI of 2024). `seedAuthorityMinMeetingsPerYear = 12` is only a **derived
annual lower bound** of s. 3B(1) (`"at least once each month"`): 12 meetings per year is
necessary but NOT sufficient, since 12 meetings bunched into a single month satisfy the count but
breach the monthly rule (see `seedAuthorityMonthlyMeetingsOk`). -/
def seedAuthorityChairMinExpYears : Nat := 10
def seedAuthorityInitialTermYears : Nat := 3
def seedAuthorityMaxExtensionYears : Nat := 2
def seedAuthorityMinMeetingsPerYear : Nat := 12

/-- Exact s. 3B(1) monthly-meeting rule over a 12-month year: `meetingsByMonth` lists the number of
Authority meetings held in each of the 12 months, and every month must have at least one. -/
def seedAuthorityMonthlyMeetingsOk (meetingsByMonth : List Nat) : Prop :=
  meetingsByMonth.length = 12 ∧ ∀ k ∈ meetingsByMonth, 1 ≤ k

/-- The annual count of 12 is not equivalent to the monthly rule: one meeting per month complies,
while 12 meetings all held in the first month reach the annual count of 12 yet breach s. 3B(1). -/
theorem seed_monthly_meetings_vs_annual_count :
    seedAuthorityMonthlyMeetingsOk [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
    ¬ seedAuthorityMonthlyMeetingsOk [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] ∧
    List.foldl (· + ·) 0 [12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = seedAuthorityMinMeetingsPerYear := by
  unfold seedAuthorityMonthlyMeetingsOk seedAuthorityMinMeetingsPerYear
  decide +kernel

/-- Quorum of the National Seed Development and Regulatory Authority: the Chairperson AND a strict
simple majority of the members (`totalMembers > 0 ∧ 2 * membersPresent > totalMembers`) (s. 3B(3)). -/
def seedAuthorityQuorum (chairPresent : Bool) (totalMembers membersPresent : Nat) : Prop :=
  chairPresent = true ∧ simpleMajority totalMembers membersPresent

/-- Maximum single-appointment duration (initial + extension) for Authority Chairperson/Members is
5 years, and quorum fails if the Chairperson is absent even when all members attend. -/
theorem seed_authority_term_and_chair_quorum (totalMembers : Nat) :
    seedAuthorityInitialTermYears + seedAuthorityMaxExtensionYears = 5 ∧
    ¬ seedAuthorityQuorum false totalMembers totalMembers := by
  refine ⟨by decide +kernel, ?_⟩
  intro h
  exact Bool.noConfusion h.1

def seedBoardOfGovernorsText : StatutoryText :=
  { act := "Seed Act, 1976"
    citation := "Section 3D(2)(g)-(i), (4) [subs. by Act XXXVI of 2024]"
    pdfFile := seedPdf
    pdfPage := 8
    verbatim := "(g) one representative each to be nominated by the Seed Association of Pakistan, Croplife Pakistan Association, and Pakistan Hi-Tech Hybrid Seed Association | (h) Four experts one from each province, at least one of whom to be Vice-Chancellor of an Agriculture University, having relevant experience in the field of seed, to be nominated by the President, on recommendation of the Chairperson of the Authority from time to time. | (i) Four progressive farmers, one from each province, to be nominated by the President, on recommendation of the Chairperson of the Authority from time to time. | (4) The term of office of the members of the Board, other than ex-officio members, shall be three years, which may be extended for a further period of two years." }

/-- Board of Governors non-ex-officio tenure (3 yrs extendable by 2 yrs = 5 yrs) and designated
sectoral/provincial quotas (3 associations, 4 provincial experts incl. ≥ 1 Agriculture University
VC, 4 progressive farmers) (s. 3D(2), (4)). -/
def seedBoardInitialTermYears : Nat := 3
def seedBoardMaxExtensionYears : Nat := 2
def seedBoardAssociationSeats : Nat := 3
def seedBoardProvincialExpertSeats : Nat := 4
def seedBoardProgressiveFarmerSeats : Nat := 4

def seedGrowerRegValidityText : StatutoryText :=
  { act := "Seed Act, 1976"
    citation := "Section 14(1)"
    pdfFile := seedPdf
    pdfPage := 13
    verbatim := "14. Period for which registration and certification shall be effective.-(1) The registration of a grower for producing seeds shall be effective for such period, not exceeding five years, as may be prescribed." }

/-- Maximum prescribed validity of a registered grower's registration: 5 years (s. 14(1)). -/
def seedGrowerRegMaxYears : Nat := 5

def seedInspectorStopSaleAndAppealText : StatutoryText :=
  { act := "Seed Act, 1976"
    citation := "Sections 16(1), 20(2)(a) [amended by Act VII of 2015 and Act XXXVI of 2024]"
    pdfFile := seedPdf
    pdfPage := 14
    verbatim := "16. Appeal.-(1) Any person aggrieved by a decision of the Federal Seed Certification and Registration Department under section 15 to cancel a certificate may, within thirty days from the date on which the decision to cancel the certificate is communicated to him and on payment of such fee as may be prescribed, prefer an appeal before the Authority. | order in writing the person in possession of any seed in respect of which the offence has been or is being committed not to dispose of any stock of such seed for a specified period not exceeding thirty days" }

def seedSampleCountText : StatutoryText :=
  { act := "Seed Act, 1976"
    citation := "Section 21(1)(b), (2)"
    pdfFile := seedPdf
    pdfPage := 15
    verbatim := "(b) except in special cases provided by rules, take three representative samples in the prescribed manner and mark and seal or fasten up each sample in such manner as its nature permits. (2) When samples of any seed of any notified variety or species are taken under sub-section (1), the Seed Inspector shall- (a) deliver one sample to the person from whom it has been taken; (b) send, in the prescribed manner, another sample for analysis to the Seed Testing Laboratory of the area within which such sample has been taken; and (c) retain the remaining sample in the prescribed manner for production in case any legal proceedings are taken." }

def seedLabAndTrialsText : StatutoryText :=
  { act := "Seed Act, 1976"
    citation := "Sections 22(1), 22A(3) [ins. by Act VII of 2015]"
    pdfFile := seedPdf
    pdfPage := 16
    verbatim := "22. Report of Seed Testing Laboratory.-(1) The Seed Testing laboratory shall, as soon as may be after the receipt of the sample under section 21, analyse the sample and deliver, in such form as may be prescribed, one copy of the report of the result of the analysis to the Seed Inspector and another copy thereof to the person from whom the sample has been taken. | (3) The plant varieties or hybrids imported for general cultivation would be registered or enlisted by Federal Seed Certification and Registration Department on the basis of the results of multi-location trials for at least two crop season within Pakistan as may be prescribed." }

/-- Inspector stop-disposal order cap (≤ 30 days, s. 20(2)(a)), default 3-part sampling
(1 holder + 1 laboratory + 1 retained = 3, s. 21(1)-(2)) — expressly `"except in special cases
provided by rules"` (s. 21(1)(b)), absence of a fixed statutory lab analysis day-clock (`"as soon
as may be"`, s. 22(1)), and ≥ 2 crop seasons multi-location trial floor for imported varieties
(s. 22A(3)). -/
def seedStopDisposalMaxDays : Nat := 30
def seedRepresentativeSampleCount : Nat := 3
def seedLabHasFixedDayClock : Bool := false
def seedImportedMinTrialSeasons : Nat := 2

/-- Sampling compliance under s. 21(1)(b): three representative samples are required, except in
special cases provided by rules (where the rules, not modelled here, govern the sampling). -/
def seedSamplingCompliant (specialCaseProvidedByRules : Bool) (samplesTaken : Nat) : Prop :=
  specialCaseProvidedByRules = true ∨ samplesTaken = seedRepresentativeSampleCount

/-- Two samples breach the default three-sample rule, but not in a special case provided by rules. -/
theorem seed_sampling_special_case_exception :
    seedSamplingCompliant false 3 ∧ ¬ seedSamplingCompliant false 2 ∧
    seedSamplingCompliant true 2 := by
  unfold seedSamplingCompliant seedRepresentativeSampleCount; decide +kernel

def seedCertCancelAppealTimely (commDay appealDay : Nat) : Prop :=
  withinClock 30 commDay appealDay

def seedBusinessAndDealerText : StatutoryText :=
  { act := "Seed Act, 1976"
    citation := "Sections 22B(4), (6)-(8), 22C(2), (4)-(5) [ins. by Act VII of 2015, amended by Act XXXVI of 2024]"
    pdfFile := seedPdf
    pdfPage := 17
    verbatim := "(4) Every registration granted under this Act shall remain valid for five years from the date of issue of the registration unless earlier suspended or cancelled. | (6) On receipt of application under sub-section (5) and a renewal prescribed, the Director General, Federal Seed Certification and Registration Department, may renew the registration for another period of five years. (7) In case the application under sub-section (5) is made after the expiry of the registration, the registration may be renewed on payment of an additional fee of one thousand rupees for each month or part thereof, in addition to the fee for renewal of registration. (8) The registration shall be deemed cancelled, if- (a) the registration is not renewed within six months after the date of expiry of theregistration; or (b) the holder of the registration fails to do business for at least three years; or (c) the holder of the registration is found to be in violation of any provision of this Act. | (2) Provisional dealership license will be granted for one year without pre-condition of prescribedtraining. | (4) The Provincial Government shall, after making such inquiry as may be necessary, grant registration to the applicant or otherwise decide the application within three months after its filing. (5) Every licence issued under this Act shall unless earlier suspended or cancelled earlier, remain valid for three years from the date of its issue." }

def seedDealerRenewalText : StatutoryText :=
  { act := "Seed Act, 1976"
    citation := "Section 22C(7) [ins. by Act VII of 2015]"
    pdfFile := seedPdf
    pdfPage := 18
    verbatim := "(7) On receipt of application and fee under sub-section (6), the Provincial Government, on the recommendation of the Regional Director, Federal Seed Certification and Registration Department, may renew the licence for another three years." }

/-- Seed business registration parameters (s. 22B): 5-year validity & renewal, Rs. 1,000/month
late surcharge, deemed cancellation if unrenewed beyond 6 months after expiry or inactive for
≥ 3 years. -/
def seedBusinessValidityYears : Nat := 5
def seedBusinessLateFeePerMonthRs : Nat := 1000
def seedBusinessRenewalGraceMonths : Nat := 6
def seedBusinessInactivityCancelYears : Nat := 3

/-- Additional late renewal surcharge in rupees for `lateMonthsOrPart` months after expiry
(s. 22B(7)). -/
def seedBusinessLateSurchargeRs (lateMonthsOrPart : Nat) : Nat :=
  lateMonthsOrPart * seedBusinessLateFeePerMonthRs

/-- Whether a seed business registration is still eligible for late renewal, i.e. not deemed
cancelled on any of the three s. 22B(8) grounds: (a) not renewed within 6 months after expiry,
(b) no business for at least 3 years, or (c) holder found in violation of any provision of the
Act. -/
def seedBusinessLateRenewalAllowed (lateMonthsOrPart inactiveYears : Nat)
    (inViolation : Bool) : Prop :=
  lateMonthsOrPart ≤ seedBusinessRenewalGraceMonths ∧
  inactiveYears < seedBusinessInactivityCancelYears ∧
  inViolation = false

/-- Deemed-cancellation sources under s. 22B(8): (a) unrenewed beyond 6 months after expiry,
(b) at least 3 years without business, or (c) a finding that the holder violated any provision of
the Act. -/
def seedBusinessDeemedCancelled (monthsUnrenewedAfterExpiry inactiveYears : Nat)
    (foundInViolation : Bool) : Prop :=
  seedBusinessRenewalGraceMonths < monthsUnrenewedAfterExpiry ∨
  seedBusinessInactivityCancelYears ≤ inactiveYears ∨
  foundInViolation = true

/-- A registration still eligible for late renewal is never deemed cancelled on any s. 22B(8)
ground, and a s. 22B(8)(c) violation finding alone suffices for deemed cancellation. -/
theorem seed_business_late_renewal_excludes_cancellation {l i : Nat} {v : Bool}
    (h : seedBusinessLateRenewalAllowed l i v) :
    ¬ seedBusinessDeemedCancelled l i v ∧ seedBusinessDeemedCancelled 0 0 true := by
  refine ⟨?_, Or.inr (Or.inr rfl)⟩
  intro hc
  cases hc with
  | inl h1 => exact Nat.not_le_of_gt h1 h.1
  | inr h2 =>
    cases h2 with
    | inl h2a => exact Nat.not_le_of_gt h.2.1 h2a
    | inr h2b =>
      rw [h.2.2] at h2b
      exact Bool.noConfusion h2b

/-- Seed dealer licence parameters (s. 22C): 1-year provisional licence without training,
≤ 3-month Provincial Government decision clock, 3-year regular validity & renewal. -/
def seedDealerProvisionalYears : Nat := 1
def seedDealerDecisionMaxMonths : Nat := 3
def seedDealerRegularValidityYears : Nat := 3

def seedDealerDecisionTimely (filingMonth decMonth : Nat) : Prop :=
  withinClock seedDealerDecisionMaxMonths filingMonth decMonth

/-- Because a seed business registration is deemed cancelled if not renewed within 6 months of
expiry (s. 22B(8)(a)), any lawful late-renewal surcharge under s. 22B(7) is capped at Rs. 6,000! -/
theorem seed_business_late_surcharge_cap {lateMonths inactiveYears : Nat} {viol : Bool}
    (h : seedBusinessLateRenewalAllowed lateMonths inactiveYears viol) :
    seedBusinessLateSurchargeRs lateMonths ≤ 6000 :=
  Nat.mul_le_mul_right 1000 h.1

def seedGmRegistrationText : StatutoryText :=
  { act := "Seed Act, 1976"
    citation := "Section 22G [ins. by Act VII of 2015]"
    pdfFile := seedPdf
    pdfPage := 19
    verbatim := "22G. Registration of genetically modified plant varieties. Notwithstanding anything contained in this Act, no registration of genetically modified plant variety or hybrid shall be made, ifthe application for registration does not accompany (a) an affidavit from the applicant declaring that such variety does not contain any gene or gene sequence involving terminator technology; (b) a certificate from the National Biosafety Committee established by the Federal Government to the effect that the traits of genetically modified variety or hybrid shall have no adverse effect on the environment, human, animal or plant life and health; and (c) field data of two crop season trial in respect of Biosafety and performance as prescribed." }

/-- GM plant variety registration prerequisites under s. 22G: no-terminator affidavit, NBC
certificate, and ≥ 2 crop-season trial field data. -/
def seedGmRegistrationEligible (hasNoTermAff hasNbcCert : Bool) (trialSeasons : Nat) : Prop :=
  hasNoTermAff = true ∧ hasNbcCert = true ∧ 2 ≤ trialSeasons

def seedOffencesAndTribunalText : StatutoryText :=
  { act := "Seed Act, 1976"
    citation := "Sections 23, 24A, 24B(2), (4) [subs./ins. by Act XXXVI of 2024]"
    pdfFile := seedPdf
    pdfPage := 20
    verbatim := "shall be punishable,- (i) with a minimum fine of five hundred thousand rupees, which may extend to two million rupees; and (ii) imprisonment for a minimum term of three months for the first offence and up to a maximum of twenty four months for subsequent offences. | 24A. Appeal to the Authority.-Any person aggrieved of an order passed by any department, committee or body constituted under this Act, other than the Authority, may within thirty days of the communication of the said order file an appeal before the Authority: | 24B. Seed Tribunals.- | (2) A Tribunal shall comprise the following:- (a) a Chairperson, from amongst such persons who is or has been a Judge of a High Court, to be appointed by the Federal Government; (b) an advocate who is qualified to become a Judge of a High Court, to be appointed by the Federal Government; and (c) a member having at least a master’s degree in agriculture sciences and possessing extensive experience in the seed sector, to be appointed by the Federal Government. | (4) The Chairperson and the members shall be appointed for a term of five years, who shall not be eligible for re-appointment." }

def seedTribunalAppealClockText : StatutoryText :=
  { act := "Seed Act, 1976"
    citation := "Section 24C(3)-(4) proviso [ins. by Act XXXVI of 2024]"
    pdfFile := seedPdf
    pdfPage := 21
    verbatim := "(3) Any person aggrieved of an order passed by the Authority, under section 24A or otherwise, within thirty days of the communication of the said order, may file an appeal before the Tribunal, in such manner and on payment of such fee, as may be prescribed. (4) The Tribunal may, on appeal, after giving a reasonable opportunity of hearing to all parties concerned, confirm, set-aside, vary or modify the order appealed against: Provided that the Tribunal shall decide such appeals, as expeditiously as possible, but not later than ninety days from the first date of hearing." }

/-- Section 23 criminal penalty band (subs. by Act XXXVI of 2024): **conjunctive** (`"and"`) fine
of Rs. 500,000–2,000,000 AND imprisonment (at least 3 months for a first offence; up to 24 months
for subsequent offences). Because imprisonment is conjunctive (`"and (ii) imprisonment"`), a
subsequent-offence sentence must include a **positive** term of imprisonment
(`0 < prisonMonths ≤ 24`); 0 months is not a lawful sentence. Note: s. 23(ii) states a 3-month
floor for first offences without a separate explicit first-offence ceiling, and a 24-month
ceiling (with no explicit floor beyond positivity) for subsequent offences. -/
def seedPenaltyMinFineRs : Nat := 500000
def seedPenaltyMaxFineRs : Nat := 2000000
def seedPenaltyFirstOffenceMinMonths : Nat := 3
def seedPenaltySubsequentMaxMonths : Nat := 24

def seedOffenceSentenceValid (isSubsequent : Bool) (fineRs prisonMonths : Nat) : Prop :=
  seedPenaltyMinFineRs ≤ fineRs ∧ fineRs ≤ seedPenaltyMaxFineRs ∧
  (isSubsequent = false → seedPenaltyFirstOffenceMinMonths ≤ prisonMonths) ∧
  (isSubsequent = true → 0 < prisonMonths ∧ prisonMonths ≤ seedPenaltySubsequentMaxMonths)

/-- Seed Tribunal parameters and two-tier 30-day appeal / 90-day disposal clocks (ss. 24A–24C). -/
def seedTribunalSeats : Nat := 3
def seedTribunalTermYears : Nat := 5
def seedTribunalReappointable : Bool := false
def seedAppealDays : Nat := 30

def seedAppealToAuthorityTimely (commDay appealDay : Nat) : Prop :=
  withinClock seedAppealDays commDay appealDay

def seedAppealToTribunalTimely (commDay appealDay : Nat) : Prop :=
  withinClock seedAppealDays commDay appealDay

def seedTribunalDisposalTimely (firstHearingDay decisionDay : Nat) : Prop :=
  withinClock 90 firstHearingDay decisionDay

/-- Under the 2024 Seed Act penalty regime, a fine-only sentence (0 months' prison) is illegal for
both a first AND a subsequent offence (imprisonment is conjunctive), a fine below Rs. 500,000 or
above Rs. 2,000,000 is illegal for any offence, and the statutory fine ceiling is exactly 4 times
the statutory fine floor. -/
theorem seed_penalty_2024_structure :
    seedPenaltyMaxFineRs = 4 * seedPenaltyMinFineRs ∧
    ¬ seedOffenceSentenceValid false 500000 0 ∧
    seedOffenceSentenceValid false 500000 3 ∧
    ¬ seedOffenceSentenceValid true 500000 0 ∧
    seedOffenceSentenceValid true 500000 1 ∧
    ¬ seedOffenceSentenceValid true 2000001 12 ∧
    ¬ seedOffenceSentenceValid true 1000000 25 ∧
    seedOffenceSentenceValid true 2000000 24 := by
  unfold seedOffenceSentenceValid seedPenaltyMinFineRs seedPenaltyMaxFineRs
    seedPenaltyFirstOffenceMinMonths seedPenaltySubsequentMaxMonths
  decide +kernel

/-- Seed Act governance, registration, GM trial, and appeal boundaries (updated through 2024). -/
theorem seed_registration_gm_and_quorum_boundaries :
    seedAuthorityQuorum true 6 4 ∧
    ¬ seedAuthorityQuorum true 6 3 ∧
    seedBoardInitialTermYears + seedBoardMaxExtensionYears = 5 ∧
    ¬ seedBusinessLateRenewalAllowed 0 3 false ∧
    ¬ seedBusinessLateRenewalAllowed 7 0 false ∧
    seedBusinessLateRenewalAllowed 6 2 false ∧
    ¬ seedGmRegistrationEligible true true 1 ∧
    seedGmRegistrationEligible true true 2 ∧
    seedDealerDecisionTimely 10 13 ∧
    seedAppealToAuthorityTimely 10 40 ∧
    seedAppealToTribunalTimely 10 40 ∧
    seedTribunalDisposalTimely 10 100 := by
  unfold seedAuthorityQuorum simpleMajority seedBoardInitialTermYears seedBoardMaxExtensionYears
    seedBusinessLateRenewalAllowed seedBusinessRenewalGraceMonths seedBusinessInactivityCancelYears
    seedGmRegistrationEligible seedDealerDecisionTimely seedDealerDecisionMaxMonths
    seedAppealToAuthorityTimely seedAppealToTribunalTimely seedAppealDays seedTribunalDisposalTimely withinClock
  decide +kernel

/-! ## 5. Chartered Accountants Ordinance, 1961 (Ordinance No. X of 1961, updated through Ord. XV of 1983) -/

def caFinancialYearText : StatutoryText :=
  { act := "Chartered Accountants Ordinance, 1961"
    citation := "Section 2(1)(h)"
    pdfFile := caPdf
    pdfPage := 4
    verbatim := "(h) “year” means the period commencing on the first day of July of any year and ending on the thirtieth day of June of the succeeding year." }

def caEntryFeeCapText : StatutoryText :=
  { act := "Chartered Accountants Ordinance, 1961"
    citation := "Section 4(3)"
    pdfFile := caPdf
    pdfPage := 6
    verbatim := "(3) Every person belonging to any of the classes mentioned in clauses (ii), (iii), and (iv) of sub-section (1) shall have his name entered in the Register on application being made and granted in the prescribed manner and on payment of the prescribed fee, which shall not exceed rupees five hundred in any case." }

/-- Financial year boundaries for ICAP: 1 July of `y` to 30 June of `y + 1` (s. 2(1)(h)), and
maximum entry fee ceiling Rs. 500 (s. 4(3)). -/
def caFiscalYearStart (y : Nat) : CalDate := ⟨y, 7, 1⟩
def caFiscalYearEnd (y : Nat) : CalDate := ⟨y + 1, 6, 30⟩
def caMaxEntryFeeRs : Nat := 500

def caFellowshipAndAgeText : StatutoryText :=
  { act := "Chartered Accountants Ordinance, 1961"
    citation := "Sections 5(3), 8(i) [amended by Ord. XV of 1983]"
    pdfFile := caPdf
    pdfPage := 7
    verbatim := "(3) An associate member who has been in practice for at least five years or an associate member of the Institute for a period of not less than ten years shall, on payment of the prescribed fee, have his name transferred to the Register of Fellows of the Institute and on having his name transferred to the Register of Fellows, he shall be entitled to use the letters F.C.A after his name to indicate that he is a fellow member of the Institute. Explanation.-For the purpose of this sub-section, two years as a non-practicing associate shall be counted as one year of practice of such associate. | 8. Disabilities.-Notwithstanding anything contained in section 4, a person shall not be entitled to have his name entered in or borne on the Register if he- (i) has not attained the age of twenty-one years at the time of his application for the entry of his name in the Register;" }

/-- Minimum age to be entered on the ICAP Register: 21 years (s. 8(i)). -/
def caMinRegistrationAge : Nat := 21

/-- Eligibility for transfer to the Register of Fellows (F.C.A.) under s. 5(3) & Explanation:
given `pracYears` in practice and `nonPracYears` as a non-practicing associate, the Explanation
counts 2 non-practicing years as 1 year of practice (`pracYears + nonPracYears / 2 ≥ 5`), and
direct routes also qualify if `pracYears ≥ 5` or `pracYears + nonPracYears ≥ 10`. -/
def caFellowEligibleByConversion (pracYears nonPracYears : Nat) : Prop :=
  5 ≤ pracYears + nonPracYears / 2

def caFellowEligibleExactHalfYears (pracYears nonPracYears : Nat) : Prop :=
  10 ≤ 2 * pracYears + nonPracYears

/-- **Exact zero-axiom equivalence of the 2:1 non-practicing fellowship conversion (s. 5(3)):**
because the threshold `5` practice-years corresponds to the even integer `10` half-years,
integer-year conversion `p + n / 2 ≥ 5` agrees with exact fractional conversion `2 * p + n ≥ 10`
for ALL natural numbers `p` and `n` — with zero rounding discrepancy — and automatically subsumes
both `p ≥ 5` and `p + n ≥ 10`! -/
theorem ca_fellowship_conversion_equiv (p n : Nat) :
    (caFellowEligibleByConversion p n ↔ caFellowEligibleExactHalfYears p n) ∧
    (5 ≤ p ∨ 10 ≤ p + n → caFellowEligibleExactHalfYears p n) := by
  unfold caFellowEligibleByConversion caFellowEligibleExactHalfYears
  constructor
  · constructor
    · intro h
      have hmul : 10 ≤ 2 * (p + n / 2) := Nat.mul_le_mul_left 2 h
      rw [Nat.mul_add] at hmul
      have hdiv : 2 * (n / 2) ≤ n := by
        cases z_div2_decomp n with
        | inl heq => rw [← heq]; exact Nat.le_refl n
        | inr heq =>
          have h1 : 2 * (n / 2) ≤ 2 * (n / 2) + 1 := Nat.le_succ _
          rw [← heq] at h1
          exact h1
      exact Nat.le_trans hmul (Nat.add_le_add_left hdiv (2 * p))
    · intro h
      cases z_div2_decomp n with
      | inl heq =>
        have h' : 2 * 5 ≤ 2 * (p + n / 2) := by
          rw [Nat.mul_add, ← heq]; exact h
        exact z_le_of_mul_le_mul_left (k := 2) (by decide +kernel) h'
      | inr heq =>
        have h' : 10 ≤ 2 * p + (2 * (n / 2) + 1) := by rw [← heq]; exact h
        rw [← Nat.add_assoc, ← Nat.mul_add] at h'
        by_cases hlt : 5 ≤ p + n / 2
        · exact hlt
        · have hle4 : p + n / 2 ≤ 4 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)
          have h2 : 2 * (p + n / 2) + 1 ≤ 9 :=
            Nat.add_le_add_right (Nat.mul_le_mul_left 2 hle4) 1
          exact absurd (Nat.le_trans h' h2) (by decide +kernel)
  · intro hor
    cases hor with
    | inl hp =>
      exact Nat.le_trans (Nat.mul_le_mul_left 2 hp) (Nat.le_add_right (2 * p) n)
    | inr hsum =>
      have h2p : p ≤ 2 * p := by
        have e : 2 * p = p + p := by rw [Nat.two_mul]
        rw [e]; exact Nat.le_add_right p p
      exact Nat.le_trans hsum (Nat.add_le_add_right h2p n)

def caCouncilCompositionText : StatutoryText :=
  { act := "Chartered Accountants Ordinance, 1961"
    citation := "Section 9(2) [subs. by Ord. XV of 1983]"
    pdfFile := caPdf
    pdfPage := 8
    verbatim := "(2) The Council shall be composed of the following persons, namely:- (a) the prescribed number of persons, not being less than twelve, elected from the two prescribed regional constituencies by the members of the Institute belonging to such constituencies from among such members of at least five years’ standing, the number of members to be elected from each such constituency being such as may be prescribed: Provided that each such regional constituency shall consist of two zones, to be known as Zone “A” and Zone “B”, having the prescribed limits: Provided further that at least one member shall be elected from each of the aforesaid Zones; and (b) not more than four persons nominated by the Federal Government." }

def caElectionDisputeAndOfficersText : StatutoryText :=
  { act := "Chartered Accountants Ordinance, 1961"
    citation := "Sections 10(2) 2nd proviso, 12(3) [amended by Ord. XV of 1983]"
    pdfFile := caPdf
    pdfPage := 9
    verbatim := "Provided further that no such reference shall be made except on an application made to the Council by an aggrieved party, within thirty days from the date of the declaration of the result of the Election. | (3) The President and the Vice-President or Vice-Presidents shall hold office for a period of one year from the date on which they are chosen but so as not to extend beyond their term of office as members of the Council, and, subject to their being members of the Council at the relevant time, they shall be eligible for re-election for a total period not exceeding three consecutive years: Provided that, notwithstanding the expiry of the term of their office, the President and the Vice-President or Vice-Presidents of the Council, shall continue to hold office till such time as their successors are elected." }

def caAbsenceVacancyDurationText : StatutoryText :=
  { act := "Chartered Accountants Ordinance, 1961"
    citation := "Sections 13(2)-(3) proviso, 14(1) [amended by Ord. XV of 1983]"
    pdfFile := caPdf
    pdfPage := 10
    verbatim := "(2) A member of the Council shall be deemed to have vacated his seat if he is declared by the Council to have been absent without sufficient excuse from three consecutive meetings of the Council | Provided that no election shall be held to fill a casual vacancy occurring within six months prior to the date of the expiry of the duration of the Council but such a vacancy may be filled by nomination by the Council. | 14. Duration and dissolution of Council.__ (1) The duration of the Council constituted under this Ordinance shall be four years from the date of the first meeting of the Council on the expiry of which it shall stand dissolved and a new Council constituted in accordance with the provisions of this Ordinance:4 Provided that the duration of the Council existing immediately before the commencement of the Chartered Accountants (Amendment) Ordinance, 1983, shall be three years." }

def caQuorumDelegatedText : StatutoryText :=
  { act := "Chartered Accountants Ordinance, 1961"
    citation := "Section 27(2)(o)"
    pdfFile := caPdf
    pdfPage := 19
    verbatim := "(o) the summoning and holding of meetings of the Council, the times and places of such meetings, the conduct of business thereat and the number of members necessary to form a quorum;" }

/-- ICAP Council governance parameters (ss. 9(2), 10(2), 12(3), 13(2)-(3), 14(1), 27(2)(o)). -/
def caCouncilMinElected : Nat := 12
def caCouncilMaxNominated : Nat := 4
def caCouncilCandidateMinStandingYears : Nat := 5
def caCouncilRegionalConstituencies : Nat := 2
def caCouncilZonesPerConstituency : Nat := 2
def caCouncilDurationYears : Nat := 4
def caCouncilPre1983DurationYears : Nat := 3
def caOfficerTermYears : Nat := 1
def caOfficerMaxConsecutiveYears : Nat := 3
def caCouncilAbsenceVacateThreshold : Nat := 3
def caCasualVacancyNoElectionMonths : Nat := 6
def caCouncilQuorumInAct : Bool := false

/-- Validity of an ICAP Council composition: 4 zone counts (`c1a, c1b, c2a, c2b`, each `≥ 1`)
summing to at least 12 elected members, plus `≤ 4` Federal Government nominees (s. 9(2)). -/
def caCouncilCompositionValid (c1a c1b c2a c2b nominated : Nat) : Prop :=
  1 ≤ c1a ∧ 1 ≤ c1b ∧ 1 ≤ c2a ∧ 1 ≤ c2b ∧
  caCouncilMinElected ≤ c1a + c1b + c2a + c2b ∧
  nominated ≤ caCouncilMaxNominated

/-- Election dispute reference clock: within 30 days of declaration of election result
(s. 10(2) 2nd proviso). -/
def caElectionDisputeTimely (declareDay appDay : Nat) : Prop :=
  withinClock 30 declareDay appDay

/-- Seat vacation for absence (ICAP s. 13(2)): three consecutive absences vacate the seat ONLY if
they were `"without sufficient excuse"` AND the member `"is declared by the Council"` to have been
so absent — the vacancy is neither automatic nor triggered by excused absences. -/
def caCouncilSeatVacatedByAbsence (consecutiveAbsences : Nat)
    (sufficientExcuse declaredByCouncil : Bool) : Prop :=
  caCouncilAbsenceVacateThreshold ≤ consecutiveAbsences ∧
  sufficientExcuse = false ∧ declaredByCouncil = true

/-- Officer holdover (ICAP s. 12(3) proviso, added by Ord. XV of 1983): notwithstanding expiry of
their 1-year term, the President and Vice-President(s) continue to hold office until their
successors are elected. -/
def caOfficerContinuesInOffice (termExpired successorElected : Bool) : Prop :=
  termExpired = false ∨ successorElected = false

/-- Absence vacancy requires an unexcused absence AND a Council declaration; an officer whose term
has expired holds over until a successor is elected. -/
theorem ca_absence_vacancy_and_officer_holdover :
    caCouncilSeatVacatedByAbsence 3 false true ∧
    ¬ caCouncilSeatVacatedByAbsence 3 true true ∧
    ¬ caCouncilSeatVacatedByAbsence 3 false false ∧
    ¬ caCouncilSeatVacatedByAbsence 2 false true ∧
    caOfficerContinuesInOffice true false ∧
    ¬ caOfficerContinuesInOffice true true := by
  unfold caCouncilSeatVacatedByAbsence caCouncilAbsenceVacateThreshold caOfficerContinuesInOffice
  decide +kernel

/-- Any valid ICAP Council has at least 12 total seats (and at least 4 elected across the 4 zones). -/
theorem ca_council_min_total_seats {c1a c1b c2a c2b nom : Nat}
    (h : caCouncilCompositionValid c1a c1b c2a c2b nom) :
    12 ≤ c1a + c1b + c2a + c2b + nom :=
  Nat.le_trans h.2.2.2.2.1 (Nat.le_add_right _ nom)

def caRestorationCapText : StatutoryText :=
  { act := "Chartered Accountants Ordinance, 1961"
    citation := "Section 19(2) proviso [added by Ord. XV of 1983]"
    pdfFile := caPdf
    pdfPage := 13
    verbatim := "Provided that he shall have paid before such restoration the admission fee for the year during which his name is restored, and, if his name has been removed under clause (b) or clause (c) of sub-section (1), all arrears on account of annual membership fee subject to maximum of five years of annual membership fee according to the scale applicable to him." }

/-- Maximum years of annual membership fee arrears payable upon restoration to the Register
under s. 19(2) proviso: `min arrearsYears 5`. -/
def caRestorationPayableArrearsYears (arrearsYears : Nat) : Nat :=
  min arrearsYears 5

theorem ca_restoration_arrears_capped (y : Nat) :
    caRestorationPayableArrearsYears y ≤ 5 ∧
    caRestorationPayableArrearsYears y ≤ y :=
  ⟨Statutes.z_min_le_right y 5, Statutes.z_min_le_left y 5⟩

def caDisciplinarySplitText : StatutoryText :=
  { act := "Chartered Accountants Ordinance, 1961"
    citation := "Section 20D(1)-(2) [ins. by Ord. XV of 1983]"
    pdfFile := caPdf
    pdfPage := 14
    verbatim := "20D. Orders by the Council if member found guilty.-(1) If, on receipt of the report under section 20B, the Council is of opinion that the member of the Institute has been guilty of any professional misconduct specified in Schedule I, it may, after affording such member an opportunity of being heard, either personally or through counsel or another member of the Institute, make any of the following orders, namely:- (a) reprimand or warn such member; (b) impose such penalty as it may deem necessary not exceeding one thousand rupees; and (c) remove the name of such member from the Register for a period not exceeding five years: Provided that, where it appears to the Council that the case is one in which the name of such member ought to be removed from the Register for a period exceeding five years or permanently, shall not make any order but shall refer the case to the High Court with its recommendations thereon. (2) If the Council is of opinion that the member of the Institute is guilty of a professional misconduct specified in Schedule II, it shall refer the case to the High Court with its recommendations thereon." }

def caHighCourtAppealText : StatutoryText :=
  { act := "Chartered Accountants Ordinance, 1961"
    citation := "Section 20K(1) [ins. by Ord. XV of 1983]"
    pdfFile := caPdf
    pdfPage := 15
    verbatim := "20K. Appeal and revision.-(1) Any member of the Institute aggrieved by an order of the council imposing on him any of the penalties referred to in section 20D may, within sixty days of the date of communication of such order to him, prefer an appeal to the High Court." }

/-- Misconduct schedule classification under Chapter VA of the Chartered Accountants Ordinance. -/
inductive CaMisconductSchedule where
  | scheduleI
  | scheduleII
  deriving Repr, DecidableEq

/-- Proposed disciplinary removal period (`none` = permanent removal; `some y` = removal for `y`
years). -/
def caCouncilCanOrderDirectly (sched : CaMisconductSchedule) (fineRs : Nat)
    (removalYears : Option Nat) : Prop :=
  sched = .scheduleI ∧
  fineRs ≤ 1000 ∧
  match removalYears with
  | none => False
  | some y => y ≤ 5

/-- Appeal to the High Court against a Council disciplinary order under s. 20D: within 60 days of
communication (s. 20K(1)). -/
def caHighCourtAppealDays : Nat := 60

def caDisciplinaryAppealTimely (commDay appealDay : Nat) : Prop :=
  withinClock caHighCourtAppealDays commDay appealDay

/-- Schedule II misconduct and any permanent removal or removal exceeding 5 years are outside
direct Council order power and require mandatory High Court reference (s. 20D). -/
theorem ca_disciplinary_hc_reference_gates :
    (∀ f r, ¬ caCouncilCanOrderDirectly .scheduleII f r) ∧
    (∀ f, ¬ caCouncilCanOrderDirectly .scheduleI f none) ∧
    (∀ f y, 5 < y → ¬ caCouncilCanOrderDirectly .scheduleI f (some y)) ∧
    caCouncilCanOrderDirectly .scheduleI 1000 (some 5) := by
  refine ⟨fun _ _ h => CaMisconductSchedule.noConfusion h.1,
          fun _ h => h.2.2,
          fun _ y hy h => Nat.not_le_of_gt hy h.2.2,
          by unfold caCouncilCanOrderDirectly; decide +kernel⟩

def caPenaltyFalseClaimText : StatutoryText :=
  { act := "Chartered Accountants Ordinance, 1961"
    citation := "Section 21"
    pdfFile := caPdf
    pdfPage := 16
    verbatim := "shall be punishable on first conviction with fine which may extend to one thousand rupees, and on any subsequent conviction with imprisonment which may extend to six months or with fine which may extend to five thousand rupees, or with both." }

def caPenaltyOtherOffencesText : StatutoryText :=
  { act := "Chartered Accountants Ordinance, 1961"
    citation := "Sections 22(2), 23(1)-(2), 24(1)-(2), 25 [amended by Ord. XV of 1983]"
    pdfFile := caPdf
    pdfPage := 17
    verbatim := "(2) Any person contravening the provisions of sub-section (1) shall, without prejudice to any other proceedings which may be taken against him, be punishable with fine which may extend on first conviction to one thousand rupees, and on any subsequent conviction with imprisonment which may extend to six months, or with fine which may extend to five thousand rupees, or with both. 23. Companies not to engage in accountancy.-(1) No company, limiting the liability of its members, whether incorporated in Pakistan or elsewhere shall practice as chartered accountants:1 Provided that the members of the Institute shall be permitted to form into a limited company solely for practicing as “Management Consultants”. (2) If any company contravenes the provisions of sub-section (1) then, without prejudice to any other proceedings which may be taken against the company, every director, manager, secretary and any other officer thereof, who is knowingly a party to such contravention, shall be punishable with fine which may extend on first conviction to one thousand rupees and on any subsequent conviction to five thousand rupees. 24. Unqualified persons not to sign documents.- (1) No person other than a member of the Institute shall sign any document on behalf of a chartered accountant in practice or a firm of such chartered accountants in his or its professional capacity. (2) Any person contravening the provisions of sub-section (1) shall, without prejudice to any other proceedings which may be taken against him, be punishable with fine which may extend on first conviction to one thousand rupees, and on any subsequent conviction with imprisonment which may extend to six moths, or with fine which may extend to five thousand rupees, or with both. 5. Sanction to prosecute.-No person shall be prosecuted under this Ordinance except on a complaint made by or under the order of the Council or of the Federal Government." }

/-- Offence kinds in Chapter VI of the Chartered Accountants Ordinance, 1961 (ss. 21–24). -/
inductive CaOffenceKind where
  | falseMembershipOrPractice   -- s. 21
  | misuseNameOrAwardDegree     -- s. 22
  | companyPracticingCA         -- s. 23 (proviso exempts Management Consultants)
  | unqualifiedSigning          -- s. 24
  deriving Repr, DecidableEq

/-- Maximum fine (Rs.) and maximum imprisonment (months) under ss. 21–24 of the Chartered
Accountants Ordinance, 1961, by offence and first vs. subsequent conviction. -/
def caMaxFineRs (_ : CaOffenceKind) (isSubsequent : Bool) : Nat :=
  if isSubsequent then 5000 else 1000

def caMaxPrisonMonths (k : CaOffenceKind) (isSubsequent : Bool) : Nat :=
  match k, isSubsequent with
  | _, false => 0
  | .companyPracticingCA, true => 0
  | _, true => 6

/-- Concrete F.C.A. fellowship boundary witnesses (s. 5(3) & Explanation): 4 yrs practice +
2 yrs non-practicing qualifies, 4 yrs practice + 1 yr non-practicing fails, and 10 yrs
non-practicing qualifies while 9 yrs fails. -/
theorem ca_fellowship_boundary_witnesses :
    caFellowEligibleByConversion 5 0 ∧
    caFellowEligibleByConversion 4 2 ∧
    ¬ caFellowEligibleByConversion 4 1 ∧
    caFellowEligibleByConversion 0 10 ∧
    ¬ caFellowEligibleByConversion 0 9 := by
  unfold caFellowEligibleByConversion; decide +kernel

/-- ICAP President/VP 3-consecutive-year cap strictly fits inside the 4-year post-1983 Council
term, and the High Court disciplinary appeal window (60 days) is double the election dispute
window (30 days). -/
theorem ca_terms_and_clocks_relations :
    caOfficerMaxConsecutiveYears < caCouncilDurationYears ∧
    caOfficerMaxConsecutiveYears = caCouncilPre1983DurationYears ∧
    caRestorationPayableArrearsYears 12 = 5 ∧
    caElectionDisputeTimely 10 40 ∧
    caDisciplinaryAppealTimely 10 70 := by
  unfold caOfficerMaxConsecutiveYears caCouncilDurationYears caCouncilPre1983DurationYears
    caRestorationPayableArrearsYears caElectionDisputeTimely caDisciplinaryAppealTimely withinClock
  decide +kernel

/-- Every ICAP Chapter VI offence is fine-only (≤ Rs. 1,000) on first conviction; on subsequent
conviction the fine ceiling increases five-fold to Rs. 5,000, and imprisonment (≤ 6 months)
applies to ss. 21, 22, and 24 — including unqualified signing — but NOT to s. 23 corporate
officers. -/
theorem ca_penalty_matrix (k : CaOffenceKind) :
    caMaxFineRs k false = 1000 ∧
    caMaxFineRs k true = 5000 ∧
    caMaxPrisonMonths k false = 0 ∧
    (k = .companyPracticingCA → caMaxPrisonMonths k true = 0) ∧
    (k ≠ .companyPracticingCA → caMaxPrisonMonths k true = 6) := by
  cases k <;> decide +kernel

/-! ## 6. Cost and Management Accountants Act, 1966 (Act No. XIV of 1966, updated through Act LXX of 1976) -/

def cmaTransitionalForeignText : StatutoryText :=
  { act := "Cost and Management Accountants Act, 1966"
    citation := "Section 4(1)(d)(i)"
    pdfFile := cmaPdf
    pdfPage := 5
    verbatim := "(i) studying for any foreign examination and also undergoing training and passes such examination and completes such training within three years of such commencement" }

/-- Transitional foreign-examination completion window: 3 years from commencement (s. 4(1)(d)). -/
def cmaTransitionalForeignMaxYears : Nat := 3

def cmaFellowshipText : StatutoryText :=
  { act := "Cost and Management Accountants Act, 1966"
    citation := "Section 5(4)-(5)"
    pdfFile := cmaPdf
    pdfPage := 6
    verbatim := "(4) A person who has been an associate for a continuous period of not less than five years and who possesses such qualifications as the Council may prescribe, may apply to the Council for admission as fellow; and if the Council grants his application his name shall be entered in the Register as a fellow. Explanation.__ In computing the continuous period during which a person has been an associate of the Institute there shall be included any continuous period during which he has been an associate of the dissolved company immediately before he became an associate of the Institute. (5) The decision of the Council on an application under sub-session (4) shall be final." }

def cmaMinAgeText : StatutoryText :=
  { act := "Cost and Management Accountants Act, 1966"
    citation := "Section 8(i)"
    pdfFile := cmaPdf
    pdfPage := 7
    verbatim := "(i) has not attained the age of twenty-one years at the time of his application for the entry of his name in the Register;" }

/-- Minimum registration age (21 years, s. 8(i)) and F.C.M.A. fellowship eligibility (continuous
associate standing ≥ 5 years combining immediately prior dissolved-company PIIA associate service
and Institute associate service, plus prescribed qualifications, s. 5(4)). -/
def cmaMinRegistrationAge : Nat := 21

def cmaFellowEligible (priorDissolvedContYears instituteContYears : Nat)
    (hasPrescribedQuals : Bool) : Prop :=
  5 ≤ priorDissolvedContYears + instituteContYears ∧ hasPrescribedQuals = true

def cmaCouncilElectionOfficersText : StatutoryText :=
  { act := "Cost and Management Accountants Act, 1966"
    citation := "Sections 9(2)(a)-(c), 10(2) proviso, 11(1)-(2)"
    pdfFile := cmaPdf
    pdfPage := 8
    verbatim := "(a) the first President of the dissolved company; (b) not more than eight persons elected by members of the Institute from amongst the fellows of the Institute; and (c) not more than four persons nominated by the Federal Government. | Provided that no such reference shall be made except on an application made to the Council by an aggrieved party supported by at least five members of the Institute who had attended the election, within thirty days from the date of the declaration of the result of the election. | 11. President, Vice-President, Secretary and Treasurer..__ (1) The Council shall, at its first meeting elect from amongst its members the following honorary office bearers, namely:__ (a) a President; (b) a Vice­President; (c) a Secretary; and (d) a Treasurer. (2) If the Council fails to elect any of the honorary office bearers within one month of the election of its members mentioned in clause (b) of sub-section (2) of section 9, the Federal Government may appoint, from amongst the members of the Council, any person duly qualified for the purpose to fill the vacancy" }

def cmaAbsenceAndDurationText : StatutoryText :=
  { act := "Cost and Management Accountants Act, 1966"
    citation := "Sections 12(2), 13(1)"
    pdfFile := cmaPdf
    pdfPage := 9
    verbatim := "(2) A member of the Council shall be deemed to have vacated his seat if he is declared by the Council to have been absent without sufficient excuse from three consecutive meetings of the Council, or if his name is, for any cause, remove from the Register under the provisions of section 20. | 13. Duration and dissolution of Council.__ (1)The duration of a Council shall be three years from the date of its first meeting on the expiry of which a new Council shall be constituted in accordance with the provisions of this Act." }

def cmaQuorumAndDisciplineDelegatedText : StatutoryText :=
  { act := "Cost and Management Accountants Act, 1966"
    citation := "Section 34(2)(o), (v)"
    pdfFile := cmaPdf
    pdfPage := 18
    verbatim := "(o) the summoning and holding of meetings of the Council and committees thereof, the times and places of such meetings, the procedure to be followed thereat and the number of members necessary to form a quorum; | (v) rules of professional and other conduct and the exercise of disciplinary powers in relation thereto;" }

/-- ICMAP Council governance parameters (ss. 9(2), 10(2), 11(1)-(2), 12(2), 13(1), 34(2)). -/
def cmaCouncilMaxElected : Nat := 8
def cmaCouncilMaxNominated : Nat := 4
def cmaCouncilMaxTotalSeats : Nat := 1 + cmaCouncilMaxElected + cmaCouncilMaxNominated
def cmaCouncilDurationYears : Nat := 3
def cmaHonoraryOfficeBearersCount : Nat := 4
def cmaOfficeBearerElectionWindowMonths : Nat := 1
def cmaCouncilAbsenceVacateThreshold : Nat := 3
def cmaCouncilQuorumInAct : Bool := false
def cmaHasStatutoryDisciplinaryHcAppeal : Bool := false

/-- Validity of ICMAP Council composition (post-First Council, s. 9(2)): 1 first President of
dissolved company + `≤ 8` elected fellows + `≤ 4` Federal Government nominees. -/
def cmaCouncilCompositionValid (electedFellows nominated : Nat) : Prop :=
  electedFellows ≤ cmaCouncilMaxElected ∧ nominated ≤ cmaCouncilMaxNominated

/-- Every valid post-First ICMAP Council has at most 13 seats (`1 + 8 + 4`). -/
theorem cma_council_max_13_seats {elected nominated : Nat}
    (h : cmaCouncilCompositionValid elected nominated) :
    1 + elected + nominated ≤ 13 :=
  z_add_le_add (Nat.add_le_add_left h.1 1) h.2

/-- Seat vacation for absence (ICMAP s. 12(2)): three consecutive absences vacate the seat ONLY if
`"without sufficient excuse"` AND as `"declared by the Council"` (mirroring ICAP s. 13(2)). -/
def cmaCouncilSeatVacatedByAbsence (consecutiveAbsences : Nat)
    (sufficientExcuse declaredByCouncil : Bool) : Prop :=
  cmaCouncilAbsenceVacateThreshold ≤ consecutiveAbsences ∧
  sufficientExcuse = false ∧ declaredByCouncil = true

/-- ICMAP absence vacancy is neither automatic nor triggered by excused absences. -/
theorem cma_absence_vacancy_requires_declaration :
    cmaCouncilSeatVacatedByAbsence 3 false true ∧
    ¬ cmaCouncilSeatVacatedByAbsence 3 true true ∧
    ¬ cmaCouncilSeatVacatedByAbsence 5 false false := by
  unfold cmaCouncilSeatVacatedByAbsence cmaCouncilAbsenceVacateThreshold; decide +kernel

/-- ICMAP election dispute reference requires BOTH timely application within 30 days AND support
of at least 5 Institute members who attended the election (s. 10(2) proviso). -/
def cmaElectionDisputeValid (declareDay appDay supportingAttendees : Nat) : Prop :=
  withinClock 30 declareDay appDay ∧ 5 ≤ supportingAttendees

def cmaStandingCommitteesText : StatutoryText :=
  { act := "Cost and Management Accountants Act, 1966"
    citation := "Section 16(3), (6)"
    pdfFile := cmaPdf
    pdfPage := 11
    verbatim := "(3) The executive Committee shall consist of the President, the Vice-President and three other members nominated by the Council from amongst its members. | (6) The Disciplinary Committee shall consist of the President and two other members of the Council, one of whom shall be nominated by the Federal Government and the other by the Council." }

/-- ICMAP Standing Committee sizes fixed by statute: Executive Committee = 5 seats (President +
VP + 3 Council members), Disciplinary Committee = 3 seats (President + 1 Fed Govt nominee + 1
Council nominee) (s. 16(3), (6)). -/
def cmaExecutiveCommitteeSeats : Nat := 5
def cmaDisciplinaryCommitteeSeats : Nat := 3

def cmaAccountsDeadlineText : StatutoryText :=
  { act := "Cost and Management Accountants Act, 1966"
    citation := "Section 18(4)-(5)"
    pdfFile := cmaPdf
    pdfPage := 12
    verbatim := "(4) The annual accounts of the Institute shall be subject to audit by chartered accountant within the meaning of the Chartered Accountants Ordinance, 1961 (X of 1961): Provided that no member of the Council or person who is in partnership with such member shall be eligible for appointment as an auditor under this sub-section. (5) As soon as may be practicable after the close of each year, but not later than the thirtieth day of November next following, the Council shall cause to be published a copy of the audited accounts and the Report of the Council for that year" }

/-- Statutory deadline to publish audited ICMAP annual accounts and Council Report for financial
year ending in `y`: 30 November of `y` (s. 18(5)), audited by an independent Chartered Accountant
(s. 18(4)). -/
def cmaAuditedAccountsDeadline (y : Nat) : CalDate := ⟨y, 11, 30⟩

def cmaAuditorEligible (isCharteredAccountant isCouncilMember isPartnerOfCouncilMember : Bool) :
    Prop :=
  isCharteredAccountant = true ∧ isCouncilMember = false ∧ isPartnerOfCouncilMember = false

def cmaPenalty21Text : StatutoryText :=
  { act := "Cost and Management Accountants Act, 1966"
    citation := "Section 21"
    pdfFile := cmaPdf
    pdfPage := 13
    verbatim := "A person shall, without prejudice to his liability to any disciplinary measure prescribed under section 34, be punishable, on first conviction, with fine which may extend to one thousand rupees, and, on any subsequent conviction, with imprisonment which may extend to six months, or with fine which may extend to five thousand rupees, or with both" }

def cmaPenalty22To24Text : StatutoryText :=
  { act := "Cost and Management Accountants Act, 1966"
    citation := "Sections 22(2)-(3), 23(2), 24(2)"
    pdfFile := cmaPdf
    pdfPage := 14
    verbatim := "(2) Any person contravening the provisions of sub-section (1) shall, without prejudice to any other proceedings which may be taken against him, be punishable, on first conviction, with fine which may extend to one thousand rupees, and, on any subsequent conviction, with imprisonment which may extend to six months or with fine which may extend to five thousand rupees or with both. (3) Nothing contained in this section shall apply to any University established by law or to any institution affiliated thereto. | (2) If any company contravenes the provisions of sub-section (1) then, without prejudice to any other proceedings which may be taken against the company, every director, manager, secretary and other officer of such company, who is knowingly a party to such contravention, shall be punishable with fine which may extend, on first conviction, to one thousand rupees and, on any subsequent conviction, to five thousand rupees. | (2) Any person contravening the provisions of sub-section (1) shall be punishable with fine which may extend, on first conviction, to one thousand rupees and, on any subsequent conviction to five thousand rupees." }

def cmaSanctionText : StatutoryText :=
  { act := "Cost and Management Accountants Act, 1966"
    citation := "Section 26"
    pdfFile := cmaPdf
    pdfPage := 15
    verbatim := "26. Sanction to prosecute. No person shall be prosecuted under this Act except on a complaint made by or under the order of the Council or of the Federal Government." }

/-- Offence kinds in Chapter V of the Cost and Management Accountants Act, 1966 (ss. 21–24). -/
inductive CmaOffenceKind where
  | falseMembershipOrPractice  -- s. 21
  | misuseNameOrAwardDegree    -- s. 22 (exempts Universities under s. 22(3))
  | companyPracticingCMA       -- s. 23
  | unqualifiedSigning         -- s. 24 (FINE ONLY even on subsequent conviction!)
  deriving Repr, DecidableEq

/-- Maximum fine (Rs.) and maximum imprisonment (months) under ss. 21–24 of the Cost and
Management Accountants Act, 1966. -/
def cmaMaxFineRs (_ : CmaOffenceKind) (isSubsequent : Bool) : Nat :=
  if isSubsequent then 5000 else 1000

def cmaMaxPrisonMonths (k : CmaOffenceKind) (isSubsequent : Bool) : Nat :=
  match k, isSubsequent with
  | _, false => 0
  | .falseMembershipOrPractice, true => 6
  | .misuseNameOrAwardDegree, true => 6
  | .companyPracticingCMA, true => 0
  | .unqualifiedSigning, true => 0

/-- ICMAP fellowship continuity, 5-supporter election dispute gate, standing committees, and
auditor independence (ss. 5(4), 10(2), 16, 18). -/
theorem cma_governance_and_auditor_gates :
    cmaFellowEligible 2 3 true ∧
    ¬ cmaFellowEligible 2 2 true ∧
    ¬ cmaElectionDisputeValid 10 20 4 ∧
    cmaElectionDisputeValid 10 40 5 ∧
    ¬ cmaElectionDisputeValid 10 41 5 ∧
    cmaDisciplinaryCommitteeSeats < cmaExecutiveCommitteeSeats ∧
    cmaAuditorEligible true false false ∧
    ¬ cmaAuditorEligible true true false ∧
    ¬ cmaAuditorEligible true false true ∧
    CalDate.strictlyBefore (caFiscalYearEnd 2025) (cmaAuditedAccountsDeadline 2026) := by
  unfold cmaFellowEligible cmaElectionDisputeValid withinClock cmaDisciplinaryCommitteeSeats
    cmaExecutiveCommitteeSeats cmaAuditorEligible caFiscalYearEnd cmaAuditedAccountsDeadline
  decide +kernel

/-- Complete ICMAP Chapter V penalty verification: ss. 23 AND 24 carry NO imprisonment even on
subsequent conviction (fine-only up to Rs. 5,000), whereas ss. 21 and 22 carry up to 6 months'
imprisonment on subsequent conviction. -/
theorem cma_penalty_matrix (k : CmaOffenceKind) :
    cmaMaxFineRs k false = 1000 ∧
    cmaMaxFineRs k true = 5000 ∧
    cmaMaxPrisonMonths k false = 0 ∧
    (k = .companyPracticingCMA ∨ k = .unqualifiedSigning → cmaMaxPrisonMonths k true = 0) ∧
    (k = .falseMembershipOrPractice ∨ k = .misuseNameOrAwardDegree →
      cmaMaxPrisonMonths k true = 6) := by
  cases k <;> decide +kernel

/-! ## 7. Trade Organizations Act, 2013 (Act No. II of 2013, updated through Act XXVII of 2022 and Acts IV & XVIII of 2025) -/

def toRegulatorAndSmallBizP4Text : StatutoryText :=
  { act := "Trade Organizations Act, 2013"
    citation := "Section 2(p) [subs. by Act IV of 2025]"
    pdfFile := tradeOrgPdf
    pdfPage := 4
    verbatim := "(p) “Regulator” means the Director General or any other officer not below basic pay scale 20 appointed by the division concerned to perform functions under this Act;" }

def toSmallBizAndFedCapText : StatutoryText :=
  { act := "Trade Organizations Act, 2013"
    citation := "Sections 2(s)-(t), 3(2)(a) proviso"
    pdfFile := tradeOrgPdf
    pdfPage := 5
    verbatim := "whose number of employees is less than twenty, annual business turnover ranges between two million rupees to twenty million rupees, all utility bills do not exceed one million rupees per annum and neither such small trader or small business is owned or controlled by a Provincial Government nor it carries on trade or business confined to only one Province; and (t) “small industry” means a member of trade organization which is a manufacturing concern having an industry less than twenty employees, whose annual turnover ranges between two million rupees to twenty million rupees, utility bills do not exceed one million rupees per annum and is neither owned or controlled by a Provincial Government nor carries on trade or business confined to only one Province. | Provided that a licence for registration as a Federation of Chambers of Commerce and Industry shall not be granted to more than one trade organisation;" }

def toSectorAssociationCapText : StatutoryText :=
  { act := "Trade Organizations Act, 2013"
    citation := "Section 3(2)(d) proviso"
    pdfFile := tradeOrgPdf
    pdfPage := 6
    verbatim := "Provided that a licence for registration as an all Pakistan association shall not be granted to more than two trade organisations in the same sector, one of which must be an organization representing small business, small traders or small industry:" }

/-- Minimum BPS rank for the Regulator of Trade Organisations (s. 2(p), Act IV of 2025). -/
def toRegulatorMinBps : Nat := 20

/-- Quantitative criteria for `"small traders and small business"` / `"small industry"` under
s. 2(s)-(t): `< 20` employees, annual turnover `Rs. 2,000,000` to `Rs. 20,000,000`, annual utility
bills `≤ Rs. 1,000,000`, neither Provincially owned/controlled nor confined to one Province. -/
def toIsSmallBusinessOrIndustry (employees turnoverRs utilitiesRs : Nat)
    (provOwnedOrControlled confinedToOneProvince : Bool) : Prop :=
  employees < 20 ∧
  2000000 ≤ turnoverRs ∧ turnoverRs ≤ 20000000 ∧
  utilitiesRs ≤ 1000000 ∧
  provOwnedOrControlled = false ∧
  confinedToOneProvince = false

/-- National licensing caps under s. 3(2)(a) and (d): at most 1 Federation of Chambers on an
all-Pakistan basis, and at most 2 all-Pakistan sector-specific associations in any single sector
(if 2 exist, at least 1 must represent small business/traders/industry). -/
def toMaxFederations : Nat := 1
def toMaxSectorAssociations : Nat := 2

def toSectorLicencesValid (generalCount smallBizCount : Nat) : Prop :=
  generalCount + smallBizCount ≤ toMaxSectorAssociations ∧
  (generalCount + smallBizCount = 2 → 1 ≤ smallBizCount)

/-- In any single sector, at most ONE general (non-small-business) all-Pakistan association may
be licensed because the second slot is statutorily reserved for small business/traders/industry! -/
theorem to_sector_at_most_one_general {gen small : Nat}
    (h : toSectorLicencesValid gen small) :
    gen ≤ 1 := by
  by_cases hgt : 1 < gen
  · have hsum2 : 2 ≤ gen + small := Nat.le_trans hgt (Nat.le_add_right gen small)
    have heq2 : gen + small = 2 := Nat.le_antisymm h.1 hsum2
    have hsm1 : 1 ≤ small := h.2 heq2
    have h3 : 3 ≤ gen + small := z_add_le_add hgt hsm1
    rw [heq2] at h3
    exact absurd h3 (by decide +kernel)
  · exact Nat.le_of_not_lt hgt

def toLicenceValidityText : StatutoryText :=
  { act := "Trade Organizations Act, 2013"
    citation := "Section 3(7)"
    pdfFile := tradeOrgPdf
    pdfPage := 7
    verbatim := "(7) Licence shall be granted to a trade organisation for a period of five years." }

def toRenewalWindowText : StatutoryText :=
  { act := "Trade Organizations Act, 2013"
    citation := "Sections 6(1)-(2), 7(1)(b)"
    pdfFile := tradeOrgPdf
    pdfPage := 8
    verbatim := "6. Renewal of licence. ⸻(1) A licensed trade organisation shall require renewal of its licence every five years. (2) Application for renewal of licence shall be made to the Regulator ninety days prior to the expiry of licence: Provided that the Regulator, on sufficient cause being shown by an order in writing, may extend the period not exceeding thirty days. | (b) a trade organisation fails to apply for membership of the Federation of Pakistan Chambers of Commerce and Industry within one month of grant of licence;" }

def toCancellationDebarmentText : StatutoryText :=
  { act := "Trade Organizations Act, 2013"
    citation := "Section 7(1)(l), (4)-(5)"
    pdfFile := tradeOrgPdf
    pdfPage := 9
    verbatim := "(l) the trade organisation has lost its representative character or its membership remains below the prescribed threshold over a period of two years; | (4) Where the licence is cancelled on any ground mentioned in clause (d), (e), (f), (g), (h), (i), (k), (l) and (m) of sub-section (1) members of the trade organisation concerned found responsible by the Regulator for the grounds of cancellation shall be debarred from sponsoring the proposal for grant of licence or de novo licence to a trade organisation or becoming member of or holding any office of any trade organisation for a period not exceeding three years. (5) Where the licence of a trade organisation has been cancelled under sub-section (1) and a member or member of executive committee or employee of such trade organisation continues to impersonate as member, member of executive committee or employee of the trade organisation, such person shall be liable to penalties under section 24." }

/-- Licence duration (5 years, ss. 3(7), 6(1)), renewal application lead time (90 days prior to
expiry, extendable by ≤ 30 days, meaning at least `90 - extDays` days prior to expiry, s. 6(2)),
below-threshold cancellation window (2 years, s. 7(1)(l)), and maximum debarment (3 years,
s. 7(4)). Note s. 7(5) erratum: cites s. 24 (fees) instead of s. 25 (penalties). -/
def toLicenceValidityYears : Nat := 5
def toRenewalLeadDays : Nat := 90
def toRenewalMaxExtensionDays : Nat := 30
def toBelowThresholdCancelYears : Nat := 2
def toResponsibleDebarmentMaxYears : Nat := 3

def toRenewalFilingTimely (daysBeforeExpiry extensionDays : Nat) : Prop :=
  extensionDays ≤ toRenewalMaxExtensionDays ∧
  toRenewalLeadDays ≤ daysBeforeExpiry + extensionDays

/-- Even with the maximum 30-day extension from the Regulator, a renewal application must still be
filed at least 60 days before licence expiry. -/
theorem to_renewal_at_least_60_days_prior {daysBefore ext : Nat}
    (h : toRenewalFilingTimely daysBefore ext) :
    60 ≤ daysBefore := by
  have h1 : 90 ≤ daysBefore + 30 := Nat.le_trans h.2 (Nat.add_le_add_left h.1 daysBefore)
  have h2 : 60 + 30 ≤ daysBefore + 30 := h1
  exact Statutes.z_le_of_add_le_add_right h2

def toDeNovoAndFpcciText : StatutoryText :=
  { act := "Trade Organizations Act, 2013"
    citation := "Sections 9(1), 10(1)-(3)"
    pdfFile := tradeOrgPdf
    pdfPage := 10
    verbatim := "9. Grant of licence de novo. ⸻ (1) Where licence of a trade organisation is cancelled under section 7, the Regulator may consider grant of licence de novo after a period of one year from the date of cancellation or licence: Provided that where the licence of a trade organisation was cancelled under clause (a) of sub-section (1) of section 7, the Regulator may consider the grant of licence de novo at an earlier date. | 10. Membership of trade organisations.⸻ (1) Chambers and sector specific associations on all Pakistan basis, granted licence under this Act, shall apply for membership of the Federation of Pakistan Chambers of Commerce and Industry within thirty days of grant of licence under this Act. (2) Upon an application by a trade organisation under sub-section (1), the Federation of Pakistan Chambers of Commerce and Industry shall enroll such trade organisation as its member within thirty days and where such an enrolment is not decided within thirty days, the matter shall be referred to the Regulator alongwith the reasons for not allowing enrolment and the Regulator shall decide the matter within thirty days. (3) A chamber or an association which is a member of the Federation of Chambers of Commerce and Industry shall be eligible to vote in the election of office-bearers and committees of the Federation on completion of two years of grant of licence: Provided that the existing trade organisations, on grant of licence under this Act, shall be deemed to be members of the Federation and shall be entitled to vote." }

def toVotingAndTenureText : StatutoryText :=
  { act := "Trade Organizations Act, 2013"
    citation := "Sections 10(7), 11(1)-(2) [amended by Act XXVII of 2022 and Act XVIII of 2025]"
    pdfFile := tradeOrgPdf
    pdfPage := 11
    verbatim := "(7) New members of the chambers and associations shall be eligible to vote on completion of two years of their enrolment and payment of all dues: Provided that old members of the chambers and associations at the time of renewal of membership which has been discontinued due to non payment of subscription dues shall be eligible to vote on completion of one year of their re-enrolment and payment of all dues. | 11. Organisation and tenure of office-bearers and executive committee of trade organisations.⸻ (1) Notwithstanding anything in any other law for the time being in force and memorandum and articles of association of any existing trade organisation the tenure of office-bearers of all trade organisations shall be two years,- (a) in the case of the Federation of Pakistan Chambers of Commerce and Industry from the 1st day of January | (b) in the case of all other trade organisations, from the 1st day of October | (2) The organisational structure of trade organisations including composition and tenure of Executive Committees and the manner of their elections shall be such as prescribed." }

/-- De novo licence cooling-off rule (s. 9(1)): at least 1 year after cancellation, except when
cancelled under s. 7(1)(a) (late renewal application). -/
def toDeNovoLicenceEligible (cancelYear applyYear : Nat) (cancelledOnlyForLateRenewal : Bool) :
    Prop :=
  cancelYear ≤ applyYear ∧
  (elapsedAtLeast 1 cancelYear applyYear ∨ cancelledOnlyForLateRenewal = true)

/-- Three-stage FPCCI enrolment pipeline (30 days apply + 30 days FPCCI decision + 30 days
Regulator decision on referral = 90 days max total, s. 10(1)-(2)). The 90-day total assumes the
matter is **referred to the Regulator immediately** when the FPCCI decides against enrolment or
its 30 days lapse (s. 10(2) fixes no separate referral clock); see
`to_fpcci_enrolment_pipeline_with_referral_lag` for a delayed referral.

**Independent s. 7(1)(b) cancellation clock:** besides the 30-day s. 10(1) duty, s. 7(1)(b) makes
failure to apply `"within one month of grant of licence"` a licence-cancellation ground. One
calendar month and 30 days diverge (e.g. after a 31 January grant in a non-leap year, 1 March is
within 30 days but past one month), so a safe application must satisfy both clocks (see
`toFpcciAppAvoidsCancellation`). -/
def toFpcciApplyTimely (grantDay appDay : Nat) : Prop := withinClock 30 grantDay appDay
def toFpcciEnrollTimely (appDay decDay : Nat) : Prop := withinClock 30 appDay decDay
def toFpcciRegulatorDecideTimely (refDay decDay : Nat) : Prop := withinClock 30 refDay decDay

/-- 90-day pipeline under the immediate-referral assumption (the FPCCI decision/timeout day `r` is
also the day of referral to the Regulator). -/
theorem to_fpcci_enrolment_pipeline_90_days {g a r d : Nat}
    (h1 : toFpcciApplyTimely g a) (h2 : toFpcciEnrollTimely a r)
    (h3 : toFpcciRegulatorDecideTimely r d) :
    withinClock 90 g d :=
  withinClock_trans (withinClock_trans h1 h2) h3

/-- Pipeline with a referral lag: if the referral to the Regulator follows the FPCCI
decision/timeout by up to `lag` days, the total is bounded by `30 + 30 + lag + 30` days. -/
theorem to_fpcci_enrolment_pipeline_with_referral_lag {g a r ref d lag : Nat}
    (h1 : toFpcciApplyTimely g a) (h2 : toFpcciEnrollTimely a r)
    (hlag : withinClock lag r ref) (h3 : toFpcciRegulatorDecideTimely ref d) :
    withinClock (30 + 30 + lag + 30) g d :=
  withinClock_trans (withinClock_trans (withinClock_trans h1 h2) hlag) h3

/-- Calendar-date form of the s. 10(1) 30-day application clock. -/
def toFpcciAppWithin30DaysOn (grant app : CalDate) : Prop :=
  CalDate.onOrBefore grant app ∧ CalDate.onOrBefore app (grant.addDays 30)

/-- Calendar-date form of the s. 7(1)(b) one-month application clock (corresponding day of the next
month, clamped to month-end per `CalDate.addMonths`). -/
def toFpcciAppWithinOneMonthOn (grant app : CalDate) : Prop :=
  CalDate.onOrBefore grant app ∧ CalDate.onOrBefore app (grant.addMonths 1)

/-- An FPCCI membership application that satisfies both the s. 10(1) 30-day duty and the
s. 7(1)(b) one-month cancellation clock. -/
def toFpcciAppAvoidsCancellation (grant app : CalDate) : Prop :=
  toFpcciAppWithin30DaysOn grant app ∧ toFpcciAppWithinOneMonthOn grant app

/-- **s. 7(1)(b) vs s. 10(1) divergence:** for a licence granted on 31 January 2025 (non-leap), the
one-month clock ends 28 February while the 30-day clock ends 2 March, so an application on
1 March is within 30 days yet exposes the licence to cancellation; conversely, for a 1 January
grant the 30-day clock (31 January) is the binding one and 1 February is within one month but
late under s. 10(1). -/
theorem to_fpcci_one_month_vs_30_days :
    CalDate.addMonths ⟨2025, 1, 31⟩ 1 = ⟨2025, 2, 28⟩ ∧
    CalDate.addDays ⟨2025, 1, 31⟩ 30 = ⟨2025, 3, 2⟩ ∧
    toFpcciAppWithin30DaysOn ⟨2025, 1, 31⟩ ⟨2025, 3, 1⟩ ∧
    ¬ toFpcciAppWithinOneMonthOn ⟨2025, 1, 31⟩ ⟨2025, 3, 1⟩ ∧
    ¬ toFpcciAppAvoidsCancellation ⟨2025, 1, 31⟩ ⟨2025, 3, 1⟩ ∧
    toFpcciAppAvoidsCancellation ⟨2025, 1, 31⟩ ⟨2025, 2, 28⟩ ∧
    toFpcciAppWithinOneMonthOn ⟨2025, 1, 1⟩ ⟨2025, 2, 1⟩ ∧
    ¬ toFpcciAppWithin30DaysOn ⟨2025, 1, 1⟩ ⟨2025, 2, 1⟩ := by
  unfold toFpcciAppAvoidsCancellation toFpcciAppWithin30DaysOn toFpcciAppWithinOneMonthOn
  decide +kernel

/-- Individual member voting eligibility in chambers/associations (s. 10(7)): 2 years from
enrolment and payment of all dues for new members; the 1-year proviso applies ONLY to old members
re-enrolled at renewal of a membership that `"has been discontinued due to non payment of
subscription dues"` (an old member whose membership ended for any other reason waits the
general 2 years). -/
def toMemberVotingWaitYears (isReenrolledOldMember discontinuedForNonpaymentOfDues : Bool) : Nat :=
  if isReenrolledOldMember && discontinuedForNonpaymentOfDues then 1 else 2

def toMemberEligibleToVote (isReenrolledOldMember discontinuedForNonpaymentOfDues allDuesPaid : Bool)
    (enrolYear voteYear : Nat) : Prop :=
  allDuesPaid = true ∧
  elapsedAtLeast (toMemberVotingWaitYears isReenrolledOldMember discontinuedForNonpaymentOfDues)
    enrolYear voteYear

/-- Office-bearers tenure under s. 11(1) (subs. by Act XXVII of 2022): **2 years** (starting
1 January for FPCCI and 1 October for all other trade organisations). Executive Committee
composition, tenure, rotation, and women-seat quotas are delegated to prescribed rules under
s. 11(2). -/
def toOfficeBearerTenureYears : Nat := 2
def toExecCommitteeQuotasInAct : Bool := false

def toElectionAnnulmentText : StatutoryText :=
  { act := "Trade Organizations Act, 2013"
    citation := "Section 14(3)(f)(iii)"
    pdfFile := tradeOrgPdf
    pdfPage := 13
    verbatim := "(iii) upon a complaint filed by an aggrieved person in this behalf within thirty days of the announcement of the results of such election, that the irregularities in the conduct of such election justify such annulment" }

def toSupersessionText : StatutoryText :=
  { act := "Trade Organizations Act, 2013"
    citation := "Section 16(1)-(2) [amended by Act IV of 2025]"
    pdfFile := tradeOrgPdf
    pdfPage := 14
    verbatim := "suspend or supersede the Executive Committee of such trade organisation for such period, not exceeding six months. as may be specified in the order: | the secretary of the division to which business of this Act stands allocated may appoint, for such period, not exceeding six months, an Administrator to take over functions of such Committee and to manage and conduct affairs of the trade organisation:" }

/-- Election annulment complaint clock (≤ 30 days from announcement, s. 14(3)(f)(iii)) and
Executive Committee supersession / Administrator appointment ceilings (≤ 6 months each, s. 16). -/
def toElectionAnnulmentTimely (announceDay complaintDay : Nat) : Prop :=
  withinClock 30 announceDay complaintDay

def toSupersessionMaxMonths : Nat := 6
def toAdministratorMaxMonths : Nat := 6

def toDisqualificationAndAppealsText : StatutoryText :=
  { act := "Trade Organizations Act, 2013"
    citation := "Sections 20(2), 21(1)-(2), (4) [amended by Act IV of 2025]"
    pdfFile := tradeOrgPdf
    pdfPage := 16
    verbatim := "(2) A person convicted for any offence under this Act shall not hold, or be eligible for holding, any office in a registered trade organisation unless a period of five years has elapsed. 21. Appeal.⸻ (1) Any person or trade organisation aggrieved by any decision or order of the Administrator may, within fourteen days of communication of such decision or order, prefer appeal to the Regulator. (2) Any person or trade organisation aggrieved by any decision or order of the Regulator may, within fourteen days of communication of such decision or order, prefer appeal to the secretary of the division to which business of this Act stands allocated whose decision, subject to sub-section (4), shall be final. | (4) Any person aggrieved by the final order or decision of the secretary of the division to which business of this Act stands allocated, involving a question of law, may, within thirty days of such order or decision, prefer appeal to the High Court." }

def toPenaltyText : StatutoryText :=
  { act := "Trade Organizations Act, 2013"
    citation := "Section 25"
    pdfFile := tradeOrgPdf
    pdfPage := 17
    verbatim := "25. Penalty.⸻ Where a person contravenes any provision of this Act or any rule or order made or any direction or instruction given thereunder or obstructs any officer or person acting under or in pursuance of any such provision, rule, order, direction or instruction, shall be liable to penalty which may extend to one hundred thousand rupees." }

def toTransitionalText : StatutoryText :=
  { act := "Trade Organizations Act, 2013"
    citation := "Section 34(2) [amended by Act IV of 2025]"
    pdfFile := tradeOrgPdf
    pdfPage := 18
    verbatim := "the division to which business of this Act stands allocated may, within six months of the commencement of this Act, pass any orders deemed appropriate for this purpose." }

/-- Conviction disqualification period (5 years, s. 20(2)), three-tier appeal clocks (14 days
Administrator→Regulator, 14 days Regulator→Secretary, 30 days Secretary→High Court on a question
of law, s. 21), monetary penalty ceiling (Rs. 100,000, s. 25), and transitional order window
(6 months, s. 34(2)). -/
def toConvictionOfficeBarYears : Nat := 5
def toAppealAdminToRegulatorDays : Nat := 14
def toAppealRegulatorToSecretaryDays : Nat := 14
def toAppealSecretaryToHcDays : Nat := 30
def toMaxPenaltyRs : Nat := 100000
def toTransitionalOrderMaxMonths : Nat := 6

def toConvictedEligibleForOffice (convictionYear candidateYear : Nat) : Prop :=
  elapsedAtLeast toConvictionOfficeBarYears convictionYear candidateYear

def toHighCourtAppealValid (orderDay appealDay : Nat) (involvesQuestionOfLaw : Bool) : Prop :=
  withinClock toAppealSecretaryToHcDays orderDay appealDay ∧ involvesQuestionOfLaw = true

/-- Old members re-enrolled after a dues-nonpayment discontinuance wait strictly half as long to
vote as new members (1 yr vs 2 yrs), a re-enrolled old member discontinued for any other reason
waits the full 2 years, and High Court appeals under s. 21(4) are barred on pure questions of
fact even if filed on day 0. -/
theorem to_voting_wait_and_hc_law_gate (d : Nat) :
    2 * toMemberVotingWaitYears true true = toMemberVotingWaitYears false false ∧
    toMemberVotingWaitYears true false = 2 ∧
    ¬ toHighCourtAppealValid d d false ∧
    toHighCourtAppealValid d (d + 30) true := by
  refine ⟨by decide +kernel, by decide +kernel, fun h => Bool.noConfusion h.2, ?_⟩
  exact ⟨⟨Nat.le_add_right d 30, Nat.le_refl (d + 30)⟩, rfl⟩

/-- Trade Organizations small-business quantitative thresholds (s. 2(s)-(t)), de novo cooling-off
exception (s. 9(1)), and disqualification/suspension windows (ss. 7, 16, 20). -/
theorem to_small_business_and_disqualification_boundaries :
    toIsSmallBusinessOrIndustry 19 2000000 1000000 false false ∧
    ¬ toIsSmallBusinessOrIndustry 20 2000000 1000000 false false ∧
    ¬ toIsSmallBusinessOrIndustry 19 1999999 1000000 false false ∧
    ¬ toIsSmallBusinessOrIndustry 19 20000001 1000000 false false ∧
    ¬ toIsSmallBusinessOrIndustry 19 5000000 1000001 false false ∧
    ¬ toDeNovoLicenceEligible 2024 2024 false ∧
    toDeNovoLicenceEligible 2024 2024 true ∧
    toDeNovoLicenceEligible 2024 2025 false ∧
    toBelowThresholdCancelYears < toResponsibleDebarmentMaxYears ∧
    toResponsibleDebarmentMaxYears < toConvictionOfficeBarYears ∧
    toSupersessionMaxMonths = toAdministratorMaxMonths := by
  unfold toIsSmallBusinessOrIndustry toDeNovoLicenceEligible elapsedAtLeast
    toBelowThresholdCancelYears toResponsibleDebarmentMaxYears toConvictionOfficeBarYears
    toSupersessionMaxMonths toAdministratorMaxMonths
  decide +kernel

/-! ## 8. General Statistics (Reorganization) Act, 2011 (Act No. XIV of 2011) -/

def statsCouncilCompTenureText : StatutoryText :=
  { act := "General Statistics (Reorganization) Act, 2011"
    citation := "Sections 6(1)-(3), 7"
    pdfFile := statsPdf
    pdfPage := 8
    verbatim := "6. Composition of the Governing Council.⎯(1) The Federal Government shall constitute the Governing Council consisting of at least seven members. (2) The Federal Government may also increase or decrease the number of members of the Governing Council and prescribe the qualifications and mode of appointment of such members in such manner as Government may prescribe. | four members shall be appointed by the Federal Government from private sector who shall be eminent professionals of known integrity and competence. | 7. Tenure of office.⎯ A member, other than an ex-officio member, shall hold office during the pleasure of the Federal Government for a term of three years and if not earlier resigned or removed, shall be eligible for reappointment for one additional term not exceeding three years." }

def statsCouncilMeetingsQuorumText : StatutoryText :=
  { act := "General Statistics (Reorganization) Act, 2011"
    citation := "Section 9(1)-(2), (4)-(5)"
    pdfFile := statsPdf
    pdfPage := 9
    verbatim := "9. Meetings of the Governing Council. ⎯(1) The Governing Council shall meet as often as may be necessary for the performance of its functions and shall meet atleast quarterly. (2) The meetings of the Governing Council may be convened by the Chairman or on request of any two members. | (4) Three members shall constitute a quorum for a meeting of the Governing Council. (5) The decision of the Governing Council shall be taken by the majority of its members present and in case of equality of votes, the person presiding the meeting shall have a casting vote." }

/-- Governing Council governance parameters (ss. 6, 7, 9): at least 7 baseline seats (3 ex-officio
+ 4 private, adjustable under s. 6(2)), 3-yr initial term + 1 additional term ≤ 3 yrs (max 6 yrs),
at least quarterly meetings (≥ 4/yr), requisition by Chair or ≥ 2 members, fixed quorum 3,
majority of present + presiding casting vote on tie. -/
def statsCouncilMinSeats : Nat := 7
def statsCouncilExOfficioSeats : Nat := 3
def statsCouncilPrivateSeats : Nat := 4
def statsCouncilInitialTermYears : Nat := 3
def statsCouncilMaxAddlTermYears : Nat := 3
def statsCouncilMinMeetingsPerYear : Nat := 4
def statsCouncilRequisitionMembers : Nat := 2
def statsCouncilQuorumCount : Nat := 3

def statsCouncilQuorum (present : Nat) : Prop :=
  statsCouncilQuorumCount ≤ present

/-- Governing Council decision rule (s. 9(5)): `"taken by the majority of its members present"`,
with the presiding person's casting vote `"in case of equality of votes"`. The majority is of
**members present** (abstentions count in the denominator), unlike NEECA s. 3(8)'s majority of
members *present and voting*. On an equality (`votesFor = votesAgainst`) a yes casting vote adds
one effective vote in favour. -/
def statsCouncilDecisionPasses (present votesFor votesAgainst : Nat) (chairCastsYes : Bool) :
    Prop :=
  statsCouncilQuorum present ∧ votesFor + votesAgainst ≤ present ∧
  present < 2 * (votesFor + (if votesFor = votesAgainst ∧ chairCastsYes = true then 1 else 0))

/-- Governing Council non-ex-officio tenure ceiling is 6 years across at most 2 terms; on a
4-member meeting a 2–2 tie passes if and only if the presiding member casts the tie-breaking vote;
with 5 present, a 2–2 tie plus 1 abstention passes on a yes casting vote (3 of 5 present), while a
2–1 vote with 2 abstentions fails (2 of 5 present is no majority of members present). -/
theorem stats_council_tenure_and_tiebreak :
    statsCouncilExOfficioSeats + statsCouncilPrivateSeats = statsCouncilMinSeats ∧
    statsCouncilInitialTermYears + statsCouncilMaxAddlTermYears = 6 ∧
    statsCouncilDecisionPasses 4 2 2 true ∧
    ¬ statsCouncilDecisionPasses 4 2 2 false ∧
    statsCouncilDecisionPasses 5 2 2 true ∧
    ¬ statsCouncilDecisionPasses 5 2 2 false ∧
    ¬ statsCouncilDecisionPasses 5 2 1 false := by
  unfold statsCouncilDecisionPasses statsCouncilQuorum
    statsCouncilQuorumCount statsCouncilExOfficioSeats statsCouncilPrivateSeats
    statsCouncilMinSeats statsCouncilInitialTermYears statsCouncilMaxAddlTermYears
  decide +kernel

def statsChiefStatisticianText : StatutoryText :=
  { act := "General Statistics (Reorganization) Act, 2011"
    citation := "Sections 14(3), 15"
    pdfFile := statsPdf
    pdfPage := 11
    verbatim := "(3) The Chief Statistician, unless he resigns or is removed from office earlier, shall hold office for a period of five years and shall be eligible for reappointment for such term or terms as the Federal Government may determine, provided that the Chief Statistician shall cease to hold office on attaining the age of sixty-five years or expiry of the tenure whichever is earlier. 15. Qualifications of the Chief Statistician. ⎯The Chief Statistician shall be a professional with demonstrated technical knowledge of statistics and management skills. He shall have advanced university degree in a relevant subject such as statistics and economics from a university recognized by the Higher Education Commission of Pakistan or preferably from leading international university having minimum twenty years experience with atleast five years in senior management position within an organization of significant size and importance." }

def statsFunctionalMemberCountText : StatutoryText :=
  { act := "General Statistics (Reorganization) Act, 2011"
    citation := "Section 18(1)"
    pdfFile := statsPdf
    pdfPage := 12
    verbatim := "18. Functional member. ⎯(1) The Federal Government, based on a short list recommended by the Chief Statistician, may appoint five functional members to assist the Chief Statistician for the efficient performance of functions of the Bureau" }

def statsFunctionalMemberQualTenureText : StatutoryText :=
  { act := "General Statistics (Reorganization) Act, 2011"
    citation := "Section 18(2)-(3)"
    pdfFile := statsPdf
    pdfPage := 13
    verbatim := "university having minimum fifteen years experience with atleast five years in senior management position within an organization of significant size and importance. (3) A functional member shall, other than an ex-officio member, unless he resigns or is removed from office earlier, hold office for a period of four years and shall be eligible for reappointment for such term or terms as the Federal Government may determine, provided that the member shall cease to hold office on attaining the age of sixty-five years or the expiry of the term whichever is earlier." }

/-- Chief Statistician (ss. 14–15) vs. Functional Member (s. 18) eligibility, term, and age-65
retirement parameters. -/
def statsChiefTermYears : Nat := 5
def statsChiefMaxAge : Nat := 65
def statsChiefMinExpYears : Nat := 20
def statsChiefMinSeniorMgmtYears : Nat := 5

def statsFunctionalMemberCount : Nat := 5
def statsFunctionalTermYears : Nat := 4
def statsFunctionalMaxAge : Nat := 65
def statsFunctionalMinExpYears : Nat := 15
def statsFunctionalMinSeniorMgmtYears : Nat := 5

/-- Numeric experience-and-age floor ONLY for the Chief Statistician (ss. 14(3), 15): ≥ 20 yrs
experience incl. ≥ 5 yrs senior management, below the age-65 cessation limit. -/
def statsChiefNumericFloorOk (totalExp seniorExp age : Nat) : Prop :=
  statsChiefMinExpYears ≤ totalExp ∧ statsChiefMinSeniorMgmtYears ≤ seniorExp ∧
  age < statsChiefMaxAge

/-- Numeric experience-and-age floor ONLY for a Functional Member (s. 18(2)-(3)): ≥ 15 yrs
experience incl. ≥ 5 yrs senior management, below the age-65 cessation limit. -/
def statsFunctionalNumericFloorOk (totalExp seniorExp age : Nat) : Prop :=
  statsFunctionalMinExpYears ≤ totalExp ∧ statsFunctionalMinSeniorMgmtYears ≤ seniorExp ∧
  age < statsFunctionalMaxAge

/-- Full qualification = office-specific non-numeric criteria (judged separately for each office:
s. 15 requires technical knowledge of **statistics**, management skills, and an advanced degree in
a relevant subject `"such as statistics and economics"`; s. 18(2) requires technical knowledge of
the member's **relevant field** and an advanced degree in a subject relevant to that field; each
also has a qualitative `"organization of significant size and importance"` criterion) AND the
numeric floor. -/
def statsChiefQualified (meetsChiefNonNumericCriteria : Bool) (totalExp seniorExp age : Nat) :
    Prop :=
  meetsChiefNonNumericCriteria = true ∧ statsChiefNumericFloorOk totalExp seniorExp age

def statsFunctionalQualified (meetsFunctionalNonNumericCriteria : Bool)
    (totalExp seniorExp age : Nat) : Prop :=
  meetsFunctionalNonNumericCriteria = true ∧ statsFunctionalNumericFloorOk totalExp seniorExp age

/-- The Chief Statistician's **numeric experience-and-age floor** implies the Functional Member's
numeric floor (20 ≥ 15 years, same 5-year senior-management floor and age-65 limit). This does NOT
mean a qualified Chief Statistician is qualified for every functional-member post: the
field-specific technical knowledge, subject degree, management-skills and employer-significance
criteria are assessed separately (second conjunct). -/
theorem stats_chief_qual_implies_functional {tot sen age : Nat}
    (h : statsChiefNumericFloorOk tot sen age) :
    statsFunctionalNumericFloorOk tot sen age ∧
    (statsChiefQualified true 20 5 50 ∧ ¬ statsFunctionalQualified false 20 5 50) :=
  ⟨⟨Nat.le_trans (by decide +kernel) h.1, h.2.1, h.2.2⟩,
   by unfold statsChiefQualified statsFunctionalQualified statsChiefNumericFloorOk
        statsFunctionalNumericFloorOk statsFunctionalMinExpYears statsFunctionalMinSeniorMgmtYears
        statsFunctionalMaxAge
        statsChiefMinExpYears statsChiefMinSeniorMgmtYears statsChiefMaxAge; decide +kernel⟩

def statsSecrecyAndDefenceText : StatutoryText :=
  { act := "General Statistics (Reorganization) Act, 2011"
    citation := "Sections 27, 28(1)(e), (2), 29, 30(1)"
    pdfFile := statsPdf
    pdfPage := 16
    verbatim := "27. Act not to authorize collection of certain information or statistics.⎯ Nothing in this Act shall authorize the collection of statistics or of any information relating to any work of defence, arsenal, naval, military or air force establishment or any other defence factory, installation or establishment. 28. Secrecy of answers, information and returns. | (e) disclosed to any person, or used, notwithstanding anything contained in the Qanun-e-Shahadat, 1984 (P.O. 10 of 1984), or be admissible in evidence in any proceedings to which the person giving the answer of furnishing the information or return is a party, except for the purpose of prosecution for contravention of the provisions of this Act. (2) Notwithstanding the provisions of subsection (1), unit records may be released provided no individual or company can be identified and shall be used for genuine research purposes and such research findings thereafter shall acknowledge and made available to the Statistical Authority. 29. Permitted disclosure. ⎯The disclosure of information is authorized to be used if such information has been made public through any authorized means or prior written consent of the person answering the questions has been duly obtained. | 30. Joint collections. ⎯(1) The Statistical Authority may undertake a joint collection of statistical information and shall enter in a contract with another Government department or authority or statutory body where the relevant authority is duly authorized to collect such information, and the information collected shall be shared between the agreeing parties." }

def statsCropCuttingCompText : StatutoryText :=
  { act := "General Statistics (Reorganization) Act, 2011"
    citation := "Section 38(2)"
    pdfFile := statsPdf
    pdfPage := 19
    verbatim := "(2) The owner of the crop shall be entitled to such compensation for any loss or damage caused to him by the conduct of crop-cutting experiment as is not less than such loss or damage" }

/-- Disclosure authorization under ss. 28–30: permitted only if already lawfully public, prior
written consent obtained, anonymized unit records for genuine research (s. 28(2)), sharing with a
**contractual joint collector** under s. 30(1) (whose employees are bound by s. 28 secrecy under
s. 30(2)), or prosecution under this Act. -/
def statsDisclosurePermitted (isAuthorizedPublic hasWrittenConsent isAnonymizedResearch
    isContractualJointCollector isActProsecution : Bool) : Prop :=
  isAuthorizedPublic = true ∨ hasWrittenConsent = true ∨
  isAnonymizedResearch = true ∨ isContractualJointCollector = true ∨ isActProsecution = true

/-- Post-release research obligation (s. 28(2)): research findings based on released unit records
`"shall acknowledge and made available to the Statistical Authority"` — both acknowledgement and
availability to the Authority are required. -/
def statsResearchFindingsObligationMet (acknowledgesAuthority madeAvailableToAuthority : Bool) :
    Prop :=
  acknowledgesAuthority = true ∧ madeAvailableToAuthority = true

/-- Crop-cutting experiment compensation floor: at least the owner's actual loss/damage (s. 38(2)). -/
def statsCropCompensationValid (lossOrDamage compensation : Nat) : Prop :=
  lossOrDamage ≤ compensation

def statsPenaltiesText : StatutoryText :=
  { act := "General Statistics (Reorganization) Act, 2011"
    citation := "Sections 46(d), 47(1), 48"
    pdfFile := statsPdf
    pdfPage := 22
    verbatim := "shall for such offence be punishable with fine which may extend to fifty thousand rupees and in the case of continuing offence to a further fine which may extend to two hundred rupees for each day during which the offence continues or with imprisonment for a term not exceeding six months or with both. 47. Offences by companies. ⎯(1) If the person guilty of an offence under section 46 is a company, every person who at the time the offence was committed was in charge of and was responsible for the conduct of the business of the company, shall be deemed to be guilty of the offence and shall be punishable with fine which may extend up to five hundred thousand rupees and in the case of continuing offence to a further fine which may extend to twenty-five thousand rupees for each day during which the offence continues: Provided that nothing contained in this section shall render any such person liable to any punishment provided in this Act if he proves that the offence was committed without his knowledge or that he exercised all due diligence to prevent the commission of such offence. | 48. Desertion, impersonation or improper disclosure. | shall be punishable for such offence with imprisonment for a term which may extend to six months or with fine which may extend to twenty-five thousand rupees." }

def statsAppealClockText : StatutoryText :=
  { act := "General Statistics (Reorganization) Act, 2011"
    citation := "Section 53(1)-(2)"
    pdfFile := statsPdf
    pdfPage := 23
    verbatim := "53. Appeal against the orders of Federal Statistical Authority and the Provincial Statistical Authorities. -(1) Appeal against the orders of Federal Statistical Authority shall lie to the Secretary, Statistics Division while appeal against the orders of Provincial Statistical Authorities shall lie to the Chairman, Planning and Development Board or such authority as the Provincial Government may, by notification in official Gazette, specify. (2) An appeal under sub-section (1) shall be proposed within thirty days of order by the Federal Statistical Authority or the Provincial Statistical Authority, as the case may be." }

/-- Maximum fine ceiling (Rs.) for s. 46 (individuals) and s. 47 (companies), given `contDays`
of continuing offence. -/
def statsIndividualMaxFineRs (contDays : Nat) : Nat := 50000 + 200 * contDays
def statsCompanyMaxFineRs (contDays : Nat) : Nat := 500000 + 25000 * contDays
def statsIndividualMaxPrisonMonths : Nat := 6

/-- Section 48 (desertion, impersonation, improper disclosure) sentence validity as a
**ceiling/compatibility bound**: strictly disjunctive (`"imprisonment ... six months or with fine
... twenty-five thousand rupees"` — WITHOUT `"or with both"`!), and a sentence must impose
something (`(0, 0)` is not a sentence). -/
def statsSec48SentenceValid (prisonMonths fineRs : Nat) : Prop :=
  (0 < prisonMonths ∨ 0 < fineRs) ∧
  ((prisonMonths ≤ 6 ∧ fineRs = 0) ∨ (prisonMonths = 0 ∧ fineRs ≤ 25000))

/-- Appeal clock against orders of Federal or Provincial Statistical Authority: ≤ 30 days (s. 53(2)). -/
def statsAppealDays : Nat := 30

def statsAppealTimely (orderDay appealDay : Nat) : Prop :=
  withinClock statsAppealDays orderDay appealDay

/-- **Corporate penalty escalation theorem (ss. 46 vs 47):** corporate officer base-fine ceiling is
10× the individual ceiling (Rs. 500,000 vs Rs. 50,000), corporate continuing daily fine is **125×**
the individual daily fine (Rs. 25,000 vs Rs. 200), and therefore for every `d : Nat`,
`10 * statsIndividualMaxFineRs d ≤ statsCompanyMaxFineRs d`. Also s. 48 forbids combining prison
and fine simultaneously, and rejects the empty sentence `(0, 0)`. -/
theorem stats_corporate_multiplier_and_sec48_disjunctive (d : Nat) :
    10 * statsIndividualMaxFineRs d ≤ statsCompanyMaxFineRs d ∧
    25000 = 125 * 200 ∧
    ¬ statsSec48SentenceValid 1 1 ∧
    ¬ statsSec48SentenceValid 0 0 ∧
    statsSec48SentenceValid 6 0 ∧
    statsSec48SentenceValid 0 25000 := by
  refine ⟨?_, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · unfold statsIndividualMaxFineRs statsCompanyMaxFineRs
    rw [Nat.mul_add, ← Statutes.z_mul_assoc]
    have hbase : 10 * 50000 = 500000 := by decide +kernel
    have hrate : 10 * 200 ≤ 25000 := by decide +kernel
    rw [hbase]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right d hrate) 500000
  · unfold statsSec48SentenceValid; decide +kernel
  · unfold statsSec48SentenceValid; decide +kernel
  · unfold statsSec48SentenceValid; decide +kernel
  · unfold statsSec48SentenceValid; decide +kernel

/-- Statistics Act executive term ladder (Governing Council 3 yrs < Functional Member 4 yrs <
Chief Statistician 5 yrs), confidentiality gate (incl. s. 30(1) contractual joint collectors and
the s. 28(2) research-findings obligation), crop-cutting compensation floor, and 30-day appeal
clock. -/
theorem stats_terms_secrecy_and_compensation :
    statsCouncilInitialTermYears < statsFunctionalTermYears ∧
    statsFunctionalTermYears < statsChiefTermYears ∧
    statsChiefMaxAge = statsFunctionalMaxAge ∧
    ¬ statsDisclosurePermitted false false false false false ∧
    statsDisclosurePermitted false false true false false ∧
    statsDisclosurePermitted false false false true false ∧
    statsResearchFindingsObligationMet true true ∧
    ¬ statsResearchFindingsObligationMet true false ∧
    ¬ statsResearchFindingsObligationMet false true ∧
    ¬ statsCropCompensationValid 10000 9999 ∧
    statsCropCompensationValid 10000 10000 ∧
    statsAppealTimely 10 40 := by
  unfold statsCouncilInitialTermYears statsFunctionalTermYears statsChiefTermYears
    statsChiefMaxAge statsFunctionalMaxAge statsDisclosurePermitted
    statsResearchFindingsObligationMet
    statsCropCompensationValid statsAppealTimely statsAppealDays withinClock
  decide +kernel

/-! ## 9. National Energy Efficiency and Conservation Act, 2016 (Act No. XXX of 2016) -/

private theorem z_three_mul_div_three (a : Nat) : (3 * a) / 3 = a := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    rw [Nat.mul_succ, z_add_div_self (by decide +kernel), ih]

private theorem z_three_mul_plus1_div_three (a : Nat) : (3 * a + 1) / 3 = a := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    have e : 3 * (a + 1) + 1 = (3 * a + 1) + 3 := by
      rw [Nat.mul_succ, Nat.add_right_comm]
    rw [e, z_add_div_self (by decide +kernel), ih]

private theorem z_three_mul_plus2_div_three (a : Nat) : (3 * a + 2) / 3 = a := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    have e : 3 * (a + 1) + 2 = (3 * a + 2) + 3 := by
      rw [Nat.mul_succ, Nat.add_right_comm]
    rw [e, z_add_div_self (by decide +kernel), ih]

private theorem z_div3_decomp (n : Nat) :
    n = 3 * (n / 3) ∨ n = 3 * (n / 3) + 1 ∨ n = 3 * (n / 3) + 2 := by
  induction n with
  | zero => exact Or.inl (by decide +kernel)
  | succ n ih =>
    cases ih with
    | inl h =>
      have e : n + 1 = 3 * (n / 3) + 1 := congrArg Nat.succ h
      have d : (n + 1) / 3 = n / 3 := by rw [e]; exact z_three_mul_plus1_div_three (n / 3)
      rw [d]; exact Or.inr (Or.inl e)
    | inr h =>
      cases h with
      | inl h1 =>
        have e : n + 1 = 3 * (n / 3) + 2 := congrArg Nat.succ h1
        have d : (n + 1) / 3 = n / 3 := by rw [e]; exact z_three_mul_plus2_div_three (n / 3)
        rw [d]; exact Or.inr (Or.inr e)
      | inr h2 =>
        have e : n + 1 = 3 * (n / 3 + 1) := by
          rw [Nat.mul_succ]
          exact congrArg Nat.succ h2
        have d : (n + 1) / 3 = n / 3 + 1 := by rw [e]; exact z_three_mul_div_three (n / 3 + 1)
        rw [d]; exact Or.inl e

/-- Exact zero-axiom equivalence for one-third ceiling quorum: `3 * p ≥ n ↔ p ≥ ceilThird n`. -/
theorem ceilThird_iff (n p : Nat) : n ≤ 3 * p ↔ ceilThird n ≤ p := by
  unfold ceilThird
  cases z_div3_decomp n with
  | inl h =>
    have hq : (n + 2) / 3 = n / 3 := by
      have e : n + 2 = 3 * (n / 3) + 2 := congrArg (· + 2) h
      rw [e]; exact z_three_mul_plus2_div_three (n / 3)
    rw [hq]
    constructor
    · intro hle
      have hle' : 3 * (n / 3) ≤ 3 * p := by rw [← h]; exact hle
      exact z_le_of_mul_le_mul_left (k := 3) (by decide +kernel) hle'
    · intro hle
      have h3 : 3 * (n / 3) ≤ 3 * p := Nat.mul_le_mul_left 3 hle
      rw [← h] at h3; exact h3
  | inr h =>
    cases h with
    | inl h1 =>
      have hq : (n + 2) / 3 = n / 3 + 1 := by
        have e : n + 2 = 3 * (n / 3 + 1) := by
          rw [Nat.mul_succ]; exact congrArg (· + 2) h1
        rw [e]; exact z_three_mul_div_three (n / 3 + 1)
      rw [hq]
      constructor
      · intro hle
        have hle' : 3 * (n / 3) + 1 ≤ 3 * p := by rw [← h1]; exact hle
        by_cases hlt : n / 3 < p
        · exact hlt
        · have hpn : p ≤ n / 3 := Nat.le_of_not_lt hlt
          have h3 : 3 * p ≤ 3 * (n / 3) := Nat.mul_le_mul_left 3 hpn
          exact absurd (Nat.le_trans hle' h3) (Nat.not_succ_le_self _)
      · intro hle
        have h3 : 3 * (n / 3 + 1) ≤ 3 * p := Nat.mul_le_mul_left 3 hle
        rw [Nat.mul_succ] at h3
        have hstep : 3 * (n / 3) + 1 ≤ 3 * (n / 3) + 3 :=
          Nat.add_le_add_left (by decide +kernel) (3 * (n / 3))
        have hres : 3 * (n / 3) + 1 ≤ 3 * p := Nat.le_trans hstep h3
        rw [← h1] at hres; exact hres
    | inr h2 =>
      have hq : (n + 2) / 3 = n / 3 + 1 := by
        have e : n + 2 = 3 * (n / 3 + 1) + 1 := by
          rw [Nat.mul_succ]; exact congrArg (· + 2) h2
        rw [e]; exact z_three_mul_plus1_div_three (n / 3 + 1)
      rw [hq]
      constructor
      · intro hle
        have hle' : 3 * (n / 3) + 2 ≤ 3 * p := by rw [← h2]; exact hle
        by_cases hlt : n / 3 < p
        · exact hlt
        · have hpn : p ≤ n / 3 := Nat.le_of_not_lt hlt
          have h3 : 3 * p ≤ 3 * (n / 3) := Nat.mul_le_mul_left 3 hpn
          have h1 : 3 * (n / 3) + 1 ≤ 3 * (n / 3) :=
            Nat.le_trans (Nat.le_succ _) (Nat.le_trans hle' h3)
          exact absurd h1 (Nat.not_succ_le_self _)
      · intro hle
        have h3 : 3 * (n / 3 + 1) ≤ 3 * p := Nat.mul_le_mul_left 3 hle
        rw [Nat.mul_succ] at h3
        have hstep : 3 * (n / 3) + 2 ≤ 3 * (n / 3) + 3 :=
          Nat.add_le_add_left (by decide +kernel) (3 * (n / 3))
        have hres : 3 * (n / 3) + 2 ≤ 3 * p := Nat.le_trans hstep h3
        rw [← h2] at hres; exact hres

def neecaBoardCompText : StatutoryText :=
  { act := "National Energy Efficiency and Conservation Act, 2016"
    citation := "Section 3(1)(a), (p)-(s)"
    pdfFile := neecaPdf
    pdfPage := 6
    verbatim := "known as the Pakistan Energy Efficiency and Conservation Board consisting of the following members, namely:- (a) Federal Minister of the Division to which subject-matter of this Act stands allocated Chairman | (p) one nominee from Chambers of Commerce and Industry Member (q) one person from Agriculture sector nominated by the Federal Government Member (r) Managing Director of the Authority Member (s) Five persons of known integrity and competence from private sector of which three would be full time paid." }

def neecaBoardGovernanceText : StatutoryText :=
  { act := "National Energy Efficiency and Conservation Act, 2016"
    citation := "Section 3(2), (4), (8)"
    pdfFile := neecaPdf
    pdfPage := 7
    verbatim := "(2) A member of the Board other than an ex-officio member, shall hold office for a period of three years from the date of his appointment and shall be eligible for reappointment but for not more than two terms. | (4) The Board shall hold not less than three meeting during a year and may co-opt members for particular meetings or generally as may be necessary. | (8) The presence of not less than one-third of the total members of the Board shall be necessary to constitute a quorum for its meetings and its decisions shall be expressed in terms of the opinion of the majority members present and voting. In case of a tie, the vote of the presiding officer shall be the casting vote." }

/-- NEECA Board ("Pakistan Energy Efficiency and Conservation Board", s. 3): 23 enumerated seats
(1 Chair + 1 Vice Chair + 7 Federal Secretaries + 4 Provincial Secretaries + 2 OGRA/NEPRA Chairs
+ 1 Chambers nominee + 1 Agriculture nominee + 1 MD + 5 private members of whom 3 full-time paid),
3-yr × 2-term lifetime cap (6 yrs max), ≥ 3 meetings/yr, ≥ 1/3 quorum, majority + casting vote. -/
def neecaBoardEnumeratedSeats : Nat := 1 + 1 + 7 + 4 + 2 + 1 + 1 + 1 + 5
def neecaBoardPrivateSeats : Nat := 5
def neecaBoardPrivatePaidSeats : Nat := 3
def neecaBoardTermYears : Nat := 3
def neecaBoardMaxTerms : Nat := 2
def neecaBoardMinMeetingsPerYear : Nat := 3

def neecaBoardQuorum (total present : Nat) : Prop :=
  0 < total ∧ present ≤ total ∧ total ≤ 3 * present

/-- NEECA Board decision rule (s. 3(8)): quorum counts **members present** (≥ one-third of total),
but the decision is `"the opinion of the majority members present and voting"` — abstainers are
excluded from the majority denominator (contrast Statistics Act s. 9(5): majority of members
present). On a tie among those voting (`votesFor = votesAgainst > 0`), the presiding officer's
casting vote decides. -/
def neecaBoardDecisionPasses (total membersPresent votesFor votesAgainst : Nat)
    (chairCastsYes : Bool) : Prop :=
  neecaBoardQuorum total membersPresent ∧ votesFor + votesAgainst ≤ membersPresent ∧
  (votesAgainst < votesFor ∨ (votesFor = votesAgainst ∧ 0 < votesFor ∧ chairCastsYes = true))

/-- **Present-and-voting (NEECA) vs. present (Statistics) majorities:** with 8 of 23 NEECA Board
members present, a 4–2 vote with 2 abstentions passes, whereas the same 4–2 split among 8 present
fails under Statistics s. 9(5) (4 is not a majority of 8 present); with only 7 present the NEECA
quorum fails; a 3–3 NEECA tie passes only with the presiding officer's casting vote. -/
theorem neeca_board_present_and_voting_vs_stats_present :
    neecaBoardDecisionPasses 23 8 4 2 false ∧
    ¬ neecaBoardDecisionPasses 23 7 4 2 false ∧
    neecaBoardDecisionPasses 23 8 3 3 true ∧
    ¬ neecaBoardDecisionPasses 23 8 3 3 false ∧
    ¬ statsCouncilDecisionPasses 8 4 2 false := by
  unfold neecaBoardDecisionPasses neecaBoardQuorum statsCouncilDecisionPasses statsCouncilQuorum
    statsCouncilQuorumCount
  decide +kernel

/-- For any NEECA Board size `total > 0`, the one-third quorum is exact at `ceilThird total`,
and at the 23 enumerated statutory seats quorum requires at least 8 members (7 fails). -/
theorem neeca_board_quorum_exact_and_23 (total present : Nat) (ht : 0 < total)
    (hp : present ≤ total) :
    (neecaBoardQuorum total present ↔ ceilThird total ≤ present) ∧
    neecaBoardEnumeratedSeats = 23 ∧
    neecaBoardQuorum 23 8 ∧
    ¬ neecaBoardQuorum 23 7 := by
  refine ⟨⟨fun h => (ceilThird_iff total present).mp h.2.2,
           fun h => ⟨ht, hp, (ceilThird_iff total present).mpr h⟩⟩,
          by decide +kernel,
          by unfold neecaBoardQuorum; decide +kernel,
          by unfold neecaBoardQuorum; decide +kernel⟩

def neecaMdText : StatutoryText :=
  { act := "National Energy Efficiency and Conservation Act, 2016"
    citation := "Section 6(3)"
    pdfFile := neecaPdf
    pdfPage := 8
    verbatim := "Managing Director shall be an energy and environmental expert of known integrity,competence with at least ten years of related experience in handling energy projects. Managing Director shall be appointed for an initial term of three years and shall be eligible for reappointment upon satisfactory performance for similar term upto a maximum of sixty-five years age." }

/-- Managing Director of NEECA (s. 6(3)): ≥ 10 years energy-projects experience, 3-year initial
term (renewable), maximum age 65. -/
def neecaMdMinExpYears : Nat := 10
def neecaMdTermYears : Nat := 3
def neecaMdMaxAge : Nat := 65

def neecaSeedMoneyText : StatutoryText :=
  { act := "National Energy Efficiency and Conservation Act, 2016"
    citation := "Section 9(3)(a)"
    pdfFile := neecaPdf
    pdfPage := 11
    verbatim := "(a) initial seed money grant of one billion rupees by the Federal Government, for the purpose of meeting expenses in connection with the functions and operations of the Board and the Authority" }

/-- Initial Federal Government seed money grant to the Authority Fund: Rs. 1,000,000,000
(s. 9(3)(a)). -/
def neecaSeedMoneyGrantRs : Nat := 1000000000

def neecaMoratoriumText : StatutoryText :=
  { act := "National Energy Efficiency and Conservation Act, 2016"
    citation := "Section 10(c) provisos"
    pdfFile := neecaPdf
    pdfPage := 12
    verbatim := "Provided that no notification prohibiting manufacture or sale or purchase or import of equipment or appliance shall be issued within a period of six months from the date of notification issued under clause (a): Provided further that the Federal Government may, having regard to the market share and the technological development having impact on equipment or appliance, and for reasons to be recorded in writing, extend the said period of six months referred to in the first proviso by a further period not exceeding six months;" }

/-- Prohibition-notification moratorium after energy standards notification under s. 10(a):
no prohibition within 6 months, extendable by the Federal Government for recorded reasons by
≤ 6 months (total moratorium `6 + extMonths ∈ [6, 12]` months, s. 10(c) provisos). -/
def neecaProhibitionAllowed (stdNotifyMonth prohibitMonth extMonths : Nat) : Prop :=
  extMonths ≤ 6 ∧ elapsedAtLeast (6 + extMonths) stdNotifyMonth prohibitMonth

/-- No appliance prohibition notification may be issued less than 6 months after standards
notification, and the Federal Government's extended moratorium cannot exceed 12 months. -/
theorem neeca_moratorium_bounds {s p ext : Nat} (h : neecaProhibitionAllowed s p ext) :
    s + 6 ≤ p ∧ 6 + ext ≤ 12 :=
  ⟨Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right 6 ext) s) h.2,
   Nat.add_le_add_left h.1 6⟩

def neecaEscText : StatutoryText :=
  { act := "National Energy Efficiency and Conservation Act, 2016"
    citation := "Section 11(1)-(2)"
    pdfFile := neecaPdf
    pdfPage := 13
    verbatim := "11. Powers of the Federal Government to issue energy saving certilicate.-(1) The Federal Government may issue energy saving certificate to a designated consumer whose energy consumption is less than the prescribed norms and standards in accordance with the procedure as may be prescribed. (2) The designated consumer whose energy consumption is more than the prescribed norms and standards shall be entitled to purchase the energy saving certificate to comply with the prescribed norms and standards." }

/-- Energy Saving Certificate (ESC) market role of a designated consumer (s. 11). Note that
s. 11(1) says the Federal Government `"may issue"` an ESC: consumption below the norm makes the
consumer **eligible** to receive one, but issuance remains discretionary (see
`neecaEscIssuanceLawful`). -/
inductive NeecaEscStatus where
  | eligibleToReceiveCert   -- consumption < prescribed norm (s. 11(1)); issuance discretionary
  | exactlyAtNorm           -- consumption = prescribed norm
  | entitledToPurchaseCert  -- consumption > prescribed norm (s. 11(2))
  deriving Repr, DecidableEq

def neecaClassifyEsc (actualConsumption normConsumption : Nat) : NeecaEscStatus :=
  if actualConsumption < normConsumption then .eligibleToReceiveCert
  else if normConsumption < actualConsumption then .entitledToPurchaseCert
  else .exactlyAtNorm

/-- Exact trichotomy of s. 11 ESC status: strictly below norm earns ESCs, strictly above norm
entitles purchase of ESCs, and equality triggers neither. -/
theorem neeca_esc_trichotomy (actual norm : Nat) :
    (actual < norm → neecaClassifyEsc actual norm = .eligibleToReceiveCert) ∧
    (norm < actual → neecaClassifyEsc actual norm = .entitledToPurchaseCert) ∧
    (actual = norm → neecaClassifyEsc actual norm = .exactlyAtNorm) := by
  unfold neecaClassifyEsc
  refine ⟨fun h => by rw [if_pos h], ?_, ?_⟩
  · intro h
    rw [if_neg (Nat.not_lt_of_ge (Nat.le_of_lt h)), if_pos h]
  · intro h
    rw [h, if_neg (Nat.lt_irrefl norm), if_neg (Nat.lt_irrefl norm)]

/-- Lawful ESC issuance (s. 11(1)): the consumer must be below the norm AND the Federal Government
must exercise its discretion to issue (`"may issue"`); eligibility alone is not issuance. -/
def neecaEscIssuanceLawful (actualConsumption normConsumption : Nat) (fedGovtDecidesToIssue : Bool) :
    Prop :=
  neecaClassifyEsc actualConsumption normConsumption = .eligibleToReceiveCert ∧
  fedGovtDecidesToIssue = true

/-- Eligibility does not compel issuance, and issuance to an at-norm consumer is never lawful. -/
theorem neeca_esc_issuance_discretionary :
    neecaEscIssuanceLawful 5 10 true ∧
    ¬ neecaEscIssuanceLawful 5 10 false ∧
    ¬ neecaEscIssuanceLawful 10 10 true := by
  unfold neecaEscIssuanceLawful; decide +kernel

def neecaAuditNoticeText : StatutoryText :=
  { act := "National Energy Efficiency and Conservation Act, 2016"
    citation := "Section 17(1)-(2)"
    pdfFile := neecaPdf
    pdfPage := 16
    verbatim := "(1) The Authority or a designated agency may on its own initiative or upon a complaint require any person to get energy audit carried out within the time stipulated by such agency. (2) The Authority or a designated agency shall bring the wastage of energy into notice of that person and give reasonable time to that person for taking corrective measures thereof." }

def neecaAuditFineTribunalText : StatutoryText :=
  { act := "National Energy Efficiency and Conservation Act, 2016"
    citation := "Sections 17(3)-(4), 18(1)-(2), 19(2)-(4)"
    pdfFile := neecaPdf
    pdfPage := 17
    verbatim := "(3) After the expiry of the stipulated time, the Authority or a designated agency shall require that person to get second energy audit or such remedial measures as may be prescribed. (4) If that person is again found to be contravening the provisions of this Act, he shall be subject to a fine, to be imposed by the Authority or a designated agency, in accordance with section 18, after providing a reasonable opportunity of hearing to that person. 18. Imposition of fine.-(1) Failure on part of any person to comply with the provisions of this Act shall constitute an offence, which shall entail a fine commensurate with the gravity of offence, as determined by the Board from time to time. (2) The amount of fine imposed, in case of default, shall be recovered as arrears of land revenue. | (2) An Energy Conservation Tribunal shall consist of a Chairperson who is, or has been, or is qualified for appointment as a judge of a High Court to be appointed after consultation with the Chief Justice of the High Court concerned and two members to be appointed by the Federal Government of which at least one shall be a technical member with suitable professional qualifications and experience in the energy conservation field as may be prescribed. (3) For every sitting of the Energy Conservation Tribunal, the presence of the Chairperson and not less than one member shall be necessary. (4) A decision of an Energy Conservation Tribunal shall be expressed in terms of the opinion of the majority of its members, including the Chairperson, or if the case has been decided by the Chairperson and only one of the members and there is a difference of opinion between them, the decision of the Energy Conservation Tribunal shall be expressed in terms of the opinion of the Chairperson." }

def neecaTribunalAppealsExemptionText : StatutoryText :=
  { act := "National Energy Efficiency and Conservation Act, 2016"
    citation := "Sections 19(12), (14)-(15), 23(1)-(2)"
    pdfFile := neecaPdf
    pdfPage := 18
    verbatim := "(12) Any person aggrieved by any order or direction of the Authority or any designated Provincial agency under any provision of this Act and rules or regulations may prefer an appeal to the Energy Conservation Tribunal within thirty days of the date of communication of the impugned order or direction to such person. | (14) Any person aggrieved by any final order of the Energy Conservation Tribunal passed under this Act may, within thirty days of communication of such order, prefer an appeal to the High Court concerned. (15) The Energy Conservation Tribunal shall, preferably, dispose of the appeal within a period of ninety days from the date of its filing. In case the Tribunal fails to dispose of the same within the stipulated period, it shall decide within a reasonable period, after recording reasons for such delays. | Provided that the Authority shall not grant exemption to any designated consumer or class of designated consumers for a period exceeding five years. (2) After the expiry of the period specified in the proviso to sub-section (1), the designated consumer or class of designated consumers shall not be entitled for exemption for any further period." }

def neecaTransitionalSunsetText : StatutoryText :=
  { act := "National Energy Efficiency and Conservation Act, 2016"
    citation := "Sections 25(1), 26 proviso"
    pdfFile := neecaPdf
    pdfPage := 19
    verbatim := "provided that all such officers, employees and servants shall have a one time irrevocable option to be exercised within six months of the commencement of this Act either to be absorbed as the employees of the Authority or retain their status which was enjoyed in the ENERCON. | Provided that such power shall not be exercised after one year of the commencement of this Act." }

/-- Notable statutory finding: s. 18(1) fixes no statutory rupee ceiling (`"as determined by the
Board from time to time"`). -/
def neecaHasStatutoryFineCeiling : Bool := false

/-- Follow-up required after the corrective period under s. 17(3): `"second energy audit or such
remedial measures as may be prescribed"` (alternatives). -/
inductive NeecaAuditFollowUp where
  | notRequired
  | secondEnergyAudit
  | prescribedRemedialMeasures
  deriving Repr, DecidableEq

/-- Procedural preconditions for a s. 17(4)/s. 18 fine: (s. 17(2)) the wastage was brought to the
person's notice with reasonable time for corrective measures; (s. 17(3)) after that time, the
person was required to get a second energy audit OR to take prescribed remedial measures;
(s. 17(4)) the person is again found contravening; and a reasonable opportunity of hearing was
given. -/
def neecaFineProceduralPreconditionsOk (noticeWithReasonableTime : Bool)
    (followUp : NeecaAuditFollowUp) (againFoundContravening hearingGiven : Bool) : Prop :=
  noticeWithReasonableTime = true ∧ followUp ≠ .notRequired ∧
  againFoundContravening = true ∧ hearingGiven = true

/-- Energy Conservation Tribunal (s. 19): 3 members (HC-qualified Chair + 2 members incl. ≥ 1
technical), sitting quorum = Chair + ≥ 1 member, Chair opinion prevails on a 2-member 1–1 split;
30-day appeal to Tribunal, preferably 90-day disposal (directory with recorded reasons), 30-day
appeal to High Court. -/
def neecaTribunalSeats : Nat := 3
def neecaTribunalMinTechnicalMembers : Nat := 1
def neecaTribunalDecisionMandatory : Bool := false
def neecaTribunalAppealDays : Nat := 30
def neecaTribunalPreferredDisposalDays : Nat := 90
def neecaHighCourtAppealDays : Nat := 30

def neecaTribunalQuorum (chairPresent : Bool) (membersPresent : Nat) : Prop :=
  chairPresent = true ∧ 1 ≤ membersPresent ∧ membersPresent ≤ 2

/-- Decision rule for a valid Energy Conservation Tribunal sitting (s. 19(4)), **voting-denominator
reading** of `"the majority of its members, including the Chairperson"` (the Chairperson is counted
among the members whose majority decides):
- With 2 sitting (Chair + 1 member), Chair's opinion controls (even on 1–1 disagreement);
- With 3 sitting (Chair + 2 members), strict majority (≥ 2 of 3) controls, so the two other
  members can outvote the Chair. See `neecaTribunalDecisionOutcomeChairConcurrence` for the
  alternative reading. -/
def neecaTribunalDecisionOutcome (chairAgrees : Bool) (otherMembersPresent otherMembersAgree : Nat)
    : Bool :=
  if otherMembersPresent = 1 then
    chairAgrees
  else
    let totalAgree := (if chairAgrees then 1 else 0) + otherMembersAgree
    decide (2 ≤ totalAgree)

/-- **Chair-concurrence reading** of s. 19(4): `"including the Chairperson"` read as requiring the
majority to include the Chairperson, so the Chair must concur in every decision. Under this
reading, two members cannot outvote the Chair on a 3-member bench. -/
def neecaTribunalDecisionOutcomeChairConcurrence (chairAgrees : Bool)
    (otherMembersPresent otherMembersAgree : Nat) : Bool :=
  chairAgrees && neecaTribunalDecisionOutcome chairAgrees otherMembersPresent otherMembersAgree

/-- The two readings of s. 19(4) agree on 2-member sittings and when the Chair is in the majority,
but diverge when two members outvote a dissenting Chair on a full bench. -/
theorem neeca_tribunal_reading_divergence :
    neecaTribunalDecisionOutcome false 2 2 = true ∧
    neecaTribunalDecisionOutcomeChairConcurrence false 2 2 = false ∧
    neecaTribunalDecisionOutcomeChairConcurrence true 2 1 = true ∧
    neecaTribunalDecisionOutcomeChairConcurrence true 1 0 = true := by
  decide +kernel

/-- Non-renewable designated-consumer exemption cap (≤ 5 years, once only, s. 23), ENERCON
absorption option (≤ 6 months, s. 25(1)), and removal-of-difficulty sunset (1 year, s. 26). -/
def neecaExemptionMaxYears : Nat := 5
def neecaExemptionRenewable : Bool := false
def neecaEnerconOptionMaxMonths : Nat := 6
def neecaRemovalOfDifficultyYears : Nat := 1

def neecaExemptionValid (durationYears priorExemptions : Nat) : Prop :=
  durationYears ≤ neecaExemptionMaxYears ∧ priorExemptions = 0

/-- On a 2-member sitting of the Energy Conservation Tribunal (Chair + 1 member), the Chair's
opinion always decides the case; on a full 3-member bench, both other members together can
outvote the Chairperson (2–1). -/
theorem neeca_tribunal_voting_power :
    neecaTribunalDecisionOutcome true 1 0 = true ∧
    neecaTribunalDecisionOutcome false 1 1 = false ∧
    neecaTribunalDecisionOutcome false 2 2 = true ∧
    neecaTribunalDecisionOutcome true 2 0 = false := by
  decide +kernel

/-- No designated consumer that has already received any exemption (`0 < priorExemptions`) can
receive another NEECA exemption under s. 23(2), even if the first lasted less than 5 years. -/
theorem neeca_exemption_strictly_once (d priorExemptions : Nat) (hp : 0 < priorExemptions) :
    ¬ neecaExemptionValid d priorExemptions ∧ neecaExemptionValid 5 0 := by
  refine ⟨fun h => ?_, by unfold neecaExemptionValid neecaExemptionMaxYears; decide +kernel⟩
  rw [h.2] at hp
  exact Nat.lt_irrefl 0 hp

/-- NEECA governance, seed-money grant, s. 17 audit-enforcement preconditions (notice with
reasonable time; second audit OR prescribed remedial measures; renewed contravention; hearing),
and Energy Conservation Tribunal sitting quorum gates (ss. 3, 9, 17, 19). -/
theorem neeca_governance_and_audit_gates :
    neecaBoardPrivatePaidSeats < neecaBoardPrivateSeats ∧
    neecaBoardTermYears * neecaBoardMaxTerms = 6 ∧
    neecaSeedMoneyGrantRs = 1000000000 ∧
    neecaFineProceduralPreconditionsOk true .secondEnergyAudit true true ∧
    neecaFineProceduralPreconditionsOk true .prescribedRemedialMeasures true true ∧
    ¬ neecaFineProceduralPreconditionsOk false .secondEnergyAudit true true ∧
    ¬ neecaFineProceduralPreconditionsOk true .notRequired true true ∧
    ¬ neecaFineProceduralPreconditionsOk true .secondEnergyAudit true false ∧
    ¬ neecaTribunalQuorum false 2 ∧
    ¬ neecaTribunalQuorum true 0 ∧
    neecaTribunalQuorum true 1 := by
  unfold neecaBoardPrivatePaidSeats neecaBoardPrivateSeats neecaBoardTermYears
    neecaBoardMaxTerms neecaSeedMoneyGrantRs neecaFineProceduralPreconditionsOk
    neecaTribunalQuorum
  decide +kernel

/-! ## 10. National Disaster Management Act, 2010 (Act No. XXIV of 2010) -/

def ndmaCommencementText : StatutoryText :=
  { act := "National Disaster Management Act, 2010"
    citation := "Enactment date & Section 1(3)"
    pdfFile := ndmaPdf
    pdfPage := 4
    verbatim := "ACT No. XXIV OF 11th December, 2010 | (3) It shall come into force on the 17th of August, 2007." }

/-- Enactment date (11 December 2010) vs. retrospective statutory commencement date (17 August
2007) under s. 1(3) — over 3 years retroactive! -/
def ndmaEnactmentDate : CalDate := ⟨2010, 12, 11⟩
def ndmaCommencementDate : CalDate := ⟨2007, 8, 17⟩

theorem ndma_retrospective_commencement :
    CalDate.strictlyBefore ndmaCommencementDate ndmaEnactmentDate := by
  decide +kernel

def ndmaNdmcCompP5Text : StatutoryText :=
  { act := "National Disaster Management Act, 2010"
    citation := "Section 3(2)(a)-(k)"
    pdfFile := ndmaPdf
    pdfPage := 5
    verbatim := "(2) The National Commission shall consist of__ (a) the Prime Minister of Pakistan who shall be the Chairperson, ex-officio; (b) Leader of Opposition in the Senate; (c) Leader of Opposition in the National Assembly; (d) Minister for Defence; (e) Minister for Health; (f) Minister for Foreign Affairs; (g) Minister for Social Welfare and Special Education; (h) Minister for Communications; (i) Minister for Finance; (j) Minister for Interior; (k) Governor Khyber Pakhtunkhwa (for Federally Administrative Tribal Areas);" }

def ndmaNdmcCompMeetingsP6Text : StatutoryText :=
  { act := "National Disaster Management Act, 2010"
    citation := "Sections 3(2)(l)-(p), (3), 4(1)-(2)"
    pdfFile := ndmaPdf
    pdfPage := 6
    verbatim := "(l) Chief Ministers of all the Provinces; (m) Prime Minister, AJ&K; (n) Chief Executive, Gilgit-Baltistan; (o) Chairman, JCSC or his nominee; and (p) representatives of civil society or any other person appointed by the Prime Minister. (3) The Director General, appointed under sub-section (3) of section 8 shall act as exofficio Secretary of the National Commission. 4. Meetings of the National Commission.__ (1) The National Commission shall meet as and when necessary and at such time and place as the Chairperson of the National Commission may think fit." }

def ndmaEmergencyAndNdmaText : StatutoryText :=
  { act := "National Disaster Management Act, 2010"
    citation := "Sections 6(3), 8(2)"
    pdfFile := ndmaPdf
    pdfPage := 7
    verbatim := "(3) The Chairperson of the National Commission shall, in the case of emergency, have power to exercise all or any of the powers of the National Commission but exercise of such powers shall be subject to ex-post facto ratification by the National Commission. | (2) The National Authority shall consist of such number of members as may be Prescribed and shall include as the Director General as its Chairperson." }

/-- NDMC ex-officio seat baseline (`14 + numProvinces`: 11 in (a)-(k) + `numProvinces` CMs in (l)
+ 3 in (m)-(o); open-ended PM appointees in (p) prevent a statutory upper cap). The Act fixes
neither a minimum annual meeting cadence (`"as and when necessary"`, s. 4(1)) nor a statutory
quorum. -/
def ndmaNdmcExOfficioSeats (numProvinces : Nat) : Nat := 11 + numProvinces + 3
def ndmaNdmcHasStatutoryQuorum : Bool := false
def ndmaNdmcHasMinMeetingCadence : Bool := false

/-- With 4 Provinces, NDMC has 18 ex-officio seats before Prime Ministerial appointees under (p). -/
theorem ndma_ndmc_ex_officio_18 :
    ndmaNdmcExOfficioSeats 4 = 18 := by
  decide +kernel

def ndmaNationalPlanText : StatutoryText :=
  { act := "National Disaster Management Act, 2010"
    citation := "Section 10(4)"
    pdfFile := ndmaPdf
    pdfPage := 8
    verbatim := "The national plan shall be reviewed and updated annually." }

def ndmaProvincialPlanDistrictAuthText : StatutoryText :=
  { act := "National Disaster Management Act, 2010"
    citation := "Sections 17(4), 18(2)(a)-(c)"
    pdfFile := ndmaPdf
    pdfPage := 11
    verbatim := "The Provincial Plan shall be reviewed and updated annually. | (2) The District Authority shall consist of such number of members, as may be prescribed by the Provincial Government and unless the rules otherwise provide, it shall consist of the following members, namely:__ (a) head of the local council at the district level (by whatever name called) who shall be Chairperson, ex-officio; (b) the District Coordination Officer; (c) the District Police Officer, ex-officio;" }

def ndmaDistrictPlanText : StatutoryText :=
  { act := "National Disaster Management Act, 2010"
    citation := "Section 21(3)"
    pdfFile := ndmaPdf
    pdfPage := 13
    verbatim := "(3) The District Plan shall be reviewed and updated annually." }

/-- Annual review-and-update cadence (1 year) applies uniformly to National, Provincial, and
District Disaster Management Plans (ss. 10(4), 17(4), 21(3)), and District Authorities have 4
named default ex-officio seats (head of district local council, DCO, DPO, EDO Health, s. 18(2)). -/
def ndmaPlanReviewCadenceYears : Nat := 1
def ndmaDistrictAuthorityDefaultNamedSeats : Nat := 4

def ndmaProcAndOffences33_34Text : StatutoryText :=
  { act := "National Disaster Management Act, 2010"
    citation := "Sections 32, 33, 34"
    pdfFile := ndmaPdf
    pdfPage := 18
    verbatim := "32. Emergency procurement and accounting.__Where by reason of any impending disaster situation or disaster, the National Authority or Provincial Authority or District Authority is satisfied that immediate procurement of provisions or materials or the immediate application of resources are necessary for rescue or relief it may authorize the concerned department or authority to make the emergency procurement and in such case, the standard procedure requiring inviting of tenders shall be deemed to be waived. CHAPTER X OFFENCES AND PENALTIES 33. Punishment for obstruction etc___Whoever, without reasonable cause,__ (a) obstructs any officer or employee of the Federal Government or a Provincial Government, or a person authorized by the National Authority or Provincial Authority or District Authority in the discharge of his functions under this Act; or (b) refuses to comply with any direction given by or on behalf of the Federal Government or Provincial Government under this Act; shall be punishable with imprisonment for a term which may extend to one year or with fine or with both and, if such obstruction or refusal to comply with such directions results in loss of lives or imminent danger thereto, shall be punishable with imprisonment for a term which may extend to two years, or with fine, or with both. 34. Punishment for false claim.__ Whoever knowingly makes a claim which he knows or has reason to believe to be false for obtaining any relief or assistance for repair, reconstruction or other benefits consequent to disaster from any officer of the Federal Government, Provincial Government, the National Authority, Provincial authority or District Authority, shall be punishable with imprisonment for a term which may extend to two years or with fine or with both." }

def ndmaOffences35_36AndCompText : StatutoryText :=
  { act := "National Disaster Management Act, 2010"
    citation := "Sections 35, 36, 39 first proviso"
    pdfFile := ndmaPdf
    pdfPage := 19
    verbatim := "35. Punishment for false warning.___ Whoever makes or circulates a false alarm or warning as to disaster or its severity or magnitude leading to panic shall be punishable with imprisonment which may extend to one year or with fine. 36. Failure of officer in duty or his connivance at the contravention of the provisions of this Act.___ Any officer, on whom any duty has been imposed by or under this Act and who refuses to perform or withdraws himself from the duties of his office shall, unless he has obtained the express written permission of his official superior or has other lawful excuse for so doing, be punishable with imprisonment for a term which may extend to one year or with fine. | Provided that any owner of premises being aggrieved by the amount of compensation so determined may within thirty days make all application to the Federal Government or the Provincial Government, as the case may be:" }

def ndmaAnnualReportAndNoSunsetText : StatutoryText :=
  { act := "National Disaster Management Act, 2010"
    citation := "Sections 41(1), 48"
    pdfFile := ndmaPdf
    pdfPage := 20
    verbatim := "41. Annual report.__ (1) The National Authority shall prepare once every year, in such form and at such time as may be prescribed by rules, an annual report giving a true and full account of its activities during the previous year and copies thereof shall be forwarded to the Federal Government which shall lay it before the National Assembly and the Senate. | 48. Removal of difficulties.__ If any difficulty arises in giving effect to the provisions of this Act, the Federal Government or the Provincial Government as the case may be, may, by notification in the official Gazette, make such order, not inconsistent with the provisions of this Act, as may appear to it to be necessary or expedient for the removal of the difficulty." }

/-- Complete enumeration of Chapter X offences under the NDMA Act, 2010 (ss. 33–36). Note that
s. 32 is emergency procurement (tender waiver), NOT an offence, and Chapter X contains NO separate
misappropriation offence! -/
inductive NdmaOffenceKind where
  | obstructionOrdinary          -- s. 33(1st limb): ≤ 1 yr OR uncapped fine OR both
  | obstructionLifeEndangering   -- s. 33(2nd limb): ≤ 2 yrs OR uncapped fine OR both
  | falseClaimForRelief          -- s. 34: ≤ 2 yrs OR uncapped fine OR both
  | falseWarningLeadingToPanic   -- s. 35: ≤ 1 yr OR uncapped fine (strictly disjunctive!)
  | officerFailureOrWithdrawal   -- s. 36: ≤ 1 yr OR uncapped fine (strictly disjunctive!)
  deriving Repr, DecidableEq

/-- Maximum imprisonment term (years) under Chapter X of the NDMA Act, 2010 (ss. 33–36). -/
def ndmaMaxPrisonYears : NdmaOffenceKind → Nat
  | .obstructionOrdinary        => 1
  | .obstructionLifeEndangering => 2
  | .falseClaimForRelief        => 2
  | .falseWarningLeadingToPanic => 1
  | .officerFailureOrWithdrawal => 1

/-- Whether the statutory text expressly authorizes combining imprisonment AND fine (`"or with
both"`) for each Chapter X offence: `true` for ss. 33–34, `false` for ss. 35–36! All four
sections leave the fine amount uncapped (`none` rupee ceiling). -/
def ndmaAllowsBothPrisonAndFine : NdmaOffenceKind → Bool
  | .obstructionOrdinary        => true
  | .obstructionLifeEndangering => true
  | .falseClaimForRelief        => true
  | .falseWarningLeadingToPanic => false
  | .officerFailureOrWithdrawal => false

/-- Sentence legality under Chapter X (ss. 33–36) as a **ceiling/compatibility bound**: a
non-empty sentence (`0 < prison ∨ 0 < fine`; `(0, 0)` is rejected), imprisonment in months `≤`
the statutory ceiling (`12 ×` years), uncapped fine, and both positive simultaneously ONLY when the
section includes `"or with both"`. -/
def ndmaSentenceValid (k : NdmaOffenceKind) (prisonMonths fineRs : Nat) : Prop :=
  (0 < prisonMonths ∨ 0 < fineRs) ∧
  prisonMonths ≤ 12 * ndmaMaxPrisonYears k ∧
  (ndmaAllowsBothPrisonAndFine k = false → prisonMonths = 0 ∨ fineRs = 0)

/-- Statutory defense to s. 36 officer duty failure: express written permission of official
superior OR other lawful excuse. -/
def ndmaOfficerDutyExempt (hasWrittenSuperiorPerm hasLawfulExcuse : Bool) : Prop :=
  hasWrittenSuperiorPerm = true ∨ hasLawfulExcuse = true

/-- Requisitioned-premises compensation challenge clock: within 30 days (s. 39 first proviso),
and absence of a sunset clause on s. 48 removal of difficulties. -/
def ndmaRequisitionChallengeDays : Nat := 30

def ndmaRequisitionChallengeTimely (detDay appDay : Nat) : Prop :=
  withinClock ndmaRequisitionChallengeDays detDay appDay

def ndmaRemovalOfDifficultiesHasSunset : Bool := false

/-- **Chapter X penalty classification theorem (ss. 33–36)** (imprisonment in months):
- Ordinary obstruction (s. 33, first limb) is capped at 1 year (12 months; 13 months is unlawful)
  and may combine prison and fine.
- Aggravated obstruction (s. 33) and false claim (s. 34) carry double the imprisonment ceiling
  (2 years vs 1 year) of ordinary obstruction, false warning, and officer duty failure.
- Combining imprisonment and fine is lawful under ss. 33–34 but NOT under ss. 35–36!
- For every offence, the empty sentence `(0, 0)` is rejected. -/
theorem ndma_chapter_x_penalty_structure (k : NdmaOffenceKind) :
    (k = .obstructionOrdinary →
      ndmaMaxPrisonYears k = 1 ∧ ndmaSentenceValid k 12 100000 ∧ ¬ ndmaSentenceValid k 13 0) ∧
    (k = .obstructionLifeEndangering ∨ k = .falseClaimForRelief →
      ndmaMaxPrisonYears k = 2 ∧ ndmaSentenceValid k 24 100000) ∧
    (k = .falseWarningLeadingToPanic ∨ k = .officerFailureOrWithdrawal →
      ndmaMaxPrisonYears k = 1 ∧ ¬ ndmaSentenceValid k 12 1 ∧
      ndmaSentenceValid k 12 0 ∧ ndmaSentenceValid k 0 100000) ∧
    ¬ ndmaSentenceValid k 0 0 := by
  unfold ndmaSentenceValid ndmaMaxPrisonYears ndmaAllowsBothPrisonAndFine
  cases k <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- NDMA s. 36 statutory defense (written superior permission or lawful excuse) and 30-day
requisition compensation challenge clock (s. 39 first proviso). -/
theorem ndma_officer_defense_and_compensation_clock :
    ¬ ndmaOfficerDutyExempt false false ∧
    ndmaOfficerDutyExempt true false ∧
    ndmaOfficerDutyExempt false true ∧
    ndmaRequisitionChallengeTimely 10 40 ∧
    ¬ ndmaRequisitionChallengeTimely 10 41 ∧
    ndmaPlanReviewCadenceYears = 1 ∧
    ndmaDistrictAuthorityDefaultNamedSeats = 4 := by
  unfold ndmaOfficerDutyExempt ndmaRequisitionChallengeTimely ndmaRequisitionChallengeDays withinClock
    ndmaPlanReviewCadenceYears ndmaDistrictAuthorityDefaultNamedSeats
  decide +kernel

/-! ## 11. Cross-Statute Comparative Theorems Across All Ten Federal Statutes -/

/-- **ICAP (1961) vs. ICMAP (1966) Governance & Penalty Asymmetry:**
1. Both Institutes enforce a minimum age of 21 and 3-consecutive-absence seat vacation, and both
   delegate Council quorum to bye-laws/regulations.
2. ICAP Council serves 4 years (`≥ 12` elected, no upper cap) vs. ICMAP Council's 3 years (`≤ 8`
   elected, `≤ 13` total).
3. ICMAP election disputes require at least 5 attending-member supporters; ICAP does not.
4. **Critical criminal-penalty divergence in s. 24(2):** unqualified signing on subsequent
   conviction carries up to **6 months' imprisonment** under ICAP, but **fine only** (0 months'
   imprisonment) under ICMAP! -/
theorem cross_icap_vs_icmap_asymmetry :
    caMinRegistrationAge = cmaMinRegistrationAge ∧
    caCouncilAbsenceVacateThreshold = cmaCouncilAbsenceVacateThreshold ∧
    caCouncilQuorumInAct = false ∧ cmaCouncilQuorumInAct = false ∧
    cmaCouncilDurationYears < caCouncilDurationYears ∧
    cmaCouncilMaxElected < caCouncilMinElected ∧
    caMaxPrisonMonths .unqualifiedSigning true = 6 ∧
    cmaMaxPrisonMonths .unqualifiedSigning true = 0 := by
  decide +kernel

/-- **Plant Breeders' Rights Act (2016) vs. Seed Act (1976, updated 2024):**
1. Both statutes independently enforce the identical GM bio-safety gate (no-terminator affidavit
   + National Biosafety Committee certificate), with Seed Act s. 22G additionally requiring 2 crop
   seasons of field trials.
2. PBR protection terms (20 / 25 years) are 4× to 5× longer than Seed business/grower registration
   periods (5 years) and far exceed Seed dealer licences (3 years regular / 1 year provisional).
3. PBR s. 41 leaves all penalty ceilings to rules (`false`), whereas Seed Act s. 23 (2024) imposes
   a strict statutory floor of Rs. 500,000 (up to Rs. 2,000,000) plus mandatory imprisonment. -/
theorem cross_pbr_vs_seed_regime :
    pbrCertificateTermYears .otherPlant = 4 * seedBusinessValidityYears ∧
    pbrCertificateTermYears .treeOrVine = 5 * seedBusinessValidityYears ∧
    seedDealerProvisionalYears < seedDealerRegularValidityYears ∧
    seedDealerRegularValidityYears < seedBusinessValidityYears ∧
    pbrHasStatutoryPenaltyCeiling = false ∧
    seedPenaltyMinFineRs = 500000 := by
  decide +kernel

/-- **Statutory Tribunals Comparison (SEZ 2026 vs. Seed 2024 vs. NEECA 2016):**
All three specialist tribunals are 3-member benches, yet they differ sharply on disposal force,
tenure/re-appointment, and appeal clocks:
- SEZ Appellate Tribunal (s. 38): 3-year renewable term, retirement 68/62, **mandatory** 3-month
  disposal, 60-day appeal directly to Supreme Court.
- Seed Tribunal (ss. 24B–24C): 5-year **non-renewable** term, 90-day disposal from first hearing,
  30-day appeal to Tribunal.
- NEECA Energy Conservation Tribunal (s. 19): **directory** (`"preferably"`) 90-day disposal,
  30-day appeal to Tribunal and 30-day appeal to High Court. -/
theorem cross_three_tribunals_comparison :
    sezTribunalSeats = 3 ∧ seedTribunalSeats = 3 ∧ neecaTribunalSeats = 3 ∧
    sezTribunalDecisionMandatory = true ∧ neecaTribunalDecisionMandatory = false ∧
    seedTribunalReappointable = false ∧
    sezTribunalTermYears < seedTribunalTermYears ∧
    neecaHighCourtAppealDays < sezTribunalSupremeCourtAppealDays := by
  decide +kernel

/-- **Appeal Clocks Spectrum Across Eight Statutes** (Trade Organizations, Seed, Statistics, NEECA,
NDMA, SEZ, PBR, ICAP):
Trade Organizations administrative tiers (14 days) < standard 30-day statutory appeals (Seed
Authority/Tribunal, Trade Org High Court, Statistics, NEECA Tribunal & HC, NDMA requisition) <
60-day specialist appellate windows (SEZ Supreme Court, PBR High Court, ICAP High Court). -/
theorem cross_appeal_clocks_hierarchy :
    toAppealAdminToRegulatorDays = 14 ∧
    toAppealRegulatorToSecretaryDays = 14 ∧
    toAppealSecretaryToHcDays = 30 ∧
    seedAppealDays = 30 ∧
    statsAppealDays = 30 ∧
    neecaTribunalAppealDays = 30 ∧
    neecaHighCourtAppealDays = 30 ∧
    ndmaRequisitionChallengeDays = 30 ∧
    sezTribunalSupremeCourtAppealDays = 60 ∧
    pbrHighCourtAppealDays = 60 ∧
    caHighCourtAppealDays = 60 ∧
    toAppealAdminToRegulatorDays < toAppealSecretaryToHcDays ∧
    toAppealSecretaryToHcDays < sezTribunalSupremeCourtAppealDays := by
  decide +kernel

/-- **Statutory Governance Meeting Cadences & Quorum Designs:**
Minimum annual meeting mandates run strictly in order: NDMC (none fixed) < SEZ BOA (2/yr, 50%
quorum) < NEECA Board (3/yr, 1/3 quorum = 8 of 23) < Statistics Governing Council (4/yr, fixed
quorum 3) < Seed Authority (12/yr, Chair + simple majority; `12` is only the derived annual lower
bound of the s. 3B(1) at-least-monthly rule). -/
theorem cross_governance_cadences_and_quorums :
    ndmaNdmcHasMinMeetingCadence = false ∧
    ndmaNdmcHasStatutoryQuorum = false ∧
    sezBoaMinMeetingsPerYear < neecaBoardMinMeetingsPerYear ∧
    neecaBoardMinMeetingsPerYear < statsCouncilMinMeetingsPerYear ∧
    statsCouncilMinMeetingsPerYear < seedAuthorityMinMeetingsPerYear ∧
    ceilThird neecaBoardEnumeratedSeats = 8 ∧
    statsCouncilQuorumCount = 3 := by
  decide +kernel

/-- **Tax Holiday, Exemption, & Safeguard Duration Cap Ordering:**
SEZ Developer income-tax holiday (5 yrs) = NEECA non-renewable consumer exemption cap (5 yrs) =
PBR compulsory licence max (5 yrs) = Trade Org / Seed business licence validity (5 yrs);
Safeguard initial cap (4 yrs) < SEZ Developer holiday (5 yrs) < Safeguard max extension (6 yrs) <
SEZ Zone Enterprise nominal holiday (10 yrs, capped at 30 June 2035) = Safeguard total
developing-country cap (10 yrs) < PBR other-plants term (20 yrs) < PBR trees/vines term (25 yrs). -/
theorem cross_protection_and_incentive_durations :
    sgInitialMaxYears < sezDeveloperTaxHolidayYears ∧
    sezDeveloperTaxHolidayYears = neecaExemptionMaxYears ∧
    sezDeveloperTaxHolidayYears = pbrCompulsoryLicenseMaxYears ∧
    sezDeveloperTaxHolidayYears = toLicenceValidityYears ∧
    sezDeveloperTaxHolidayYears = seedBusinessValidityYears ∧
    sezDeveloperTaxHolidayYears < sgExtensionMaxYears ∧
    sgExtensionMaxYears < sezEnterpriseTaxHolidayNominalYears ∧
    sezEnterpriseTaxHolidayNominalYears = sgTotalMaxYears ∧
    sgTotalMaxYears < pbrCertificateTermYears .otherPlant ∧
    pbrCertificateTermYears .otherPlant < pbrCertificateTermYears .treeOrVine := by
  decide +kernel

/-- **Statutory Fine Ceilings & Penalty Architectures Across All Ten Statutes:**
1. Delegated / unfixed statutory fine caps: PBR (s. 41), NEECA (s. 18), and NDMA (ss. 33–36
   uncapped `"with fine"`).
2. Fixed first-offence / base fine ceilings in strict ascending order: ICAP & ICMAP first
   conviction (Rs. 1,000) < ICAP & ICMAP subsequent (Rs. 5,000) < Statistics s. 48 (Rs. 25,000) <
   Statistics s. 46 individual (Rs. 50,000) < Trade Organizations s. 25 (Rs. 100,000) <
   Statistics s. 47 company & Seed Act 2024 s. 23 floor (Rs. 500,000) < Seed Act 2024 s. 23
   ceiling (Rs. 2,000,000). -/
theorem cross_fine_ceilings_ordering :
    pbrHasStatutoryPenaltyCeiling = false ∧
    neecaHasStatutoryFineCeiling = false ∧
    caMaxFineRs .falseMembershipOrPractice false < caMaxFineRs .falseMembershipOrPractice true ∧
    caMaxFineRs .falseMembershipOrPractice true < 25000 ∧
    25000 < statsIndividualMaxFineRs 0 ∧
    statsIndividualMaxFineRs 0 < toMaxPenaltyRs ∧
    toMaxPenaltyRs < statsCompanyMaxFineRs 0 ∧
    statsCompanyMaxFineRs 0 = seedPenaltyMinFineRs ∧
    seedPenaltyMinFineRs < seedPenaltyMaxFineRs := by
  decide +kernel

/-- **Removal-of-Difficulties Sunset Comparison:**
NEECA (1 year, s. 26) < Safeguard Measures Ordinance (2 years, s. 45), while NDMA (s. 48)
enacts no statutory sunset at all. -/
theorem cross_removal_of_difficulties_sunsets :
    neecaRemovalOfDifficultyYears < sgRemovalOfDifficultiesYears ∧
    ndmaRemovalOfDifficultiesHasSunset = false := by
  decide +kernel

end Statutes.TradeProfessionsAndScience
