import Statutes.Source

open Statutes

/-! # Development Banks, Multilateral Immunities, Public-Entity Reorganization and Corporate-Default Regulation

Formalization of exact statutory multilateral-bank immunity, waiver, and taxation schedules
(comparing **ADB**, **IDA**, and **IsDB** directly across all three), public-bank / insurer /
corporation conversion, amalgamation, employee-transfer, valuation, vesting, and asset-transfer
rules (**IDBP**, **RDFC/SBFC**, **ADBP**, **PIC/PRCL**, **PIDC**, **Banks 1974**), banking-default
prevention and undesirable-company prohibition penalties, and multi-unit co-operative society
jurisdiction and filing rules across **eleven federal statutes and one West Pakistan provincial
Ordinance (`W.P. Ordinance No. XXII of 1959`)**, every rule anchored immediately
beneath its verbatim `StatutoryText` from the official primary-source Pakistan Code PDFs in
`src-data/pdfs/` (plus cross-statute overlays quoted verbatim from the Pakistan Penal Code, 1860,
the General Clauses Act, 1897, the Limitation Act, 1908, and the Constitution of Pakistan, 1973).

## Statutes Formalized (11 Federal Statutes + 1 West Pakistan Provincial Ordinance + 4 Overlay Sources)

1. **Asian Development Bank Ordinance, 1971 (Ordinance No. IX of 1971)** — promulgated 16 April
   1971, retrospectively deemed effective from **19 December 1966** (`s. 1(3)`); Federal
   Consolidated Fund payments & non-interest-bearing notes (`s. 3`), State Bank depository
   (`s. 4`), two-prong domestic customs/price/service-charge proviso (`s. 5(1)`), and Schedule
   Chapter VIII (`Arts. 48–57`): general judicial-process immunity with **three** commercial
   exceptions (borrow money, guarantee obligations, buy/sell/underwrite securities), member-suit
   bar, pre-judgment seizure bar, executive/legislative asset immunity, archives/documents
   inviolability, **experts performing missions** (`Art. 55`, `Art. 56(2)`), salary tax exemption
   subject to ratification **opt-out declaration** (`Art. 56(2)`), issued-vs.-guaranteed
   obligation/security tax asymmetry (`Art. 56(3)–(4)`), and discretionary institutional waiver
   (`Art. 57`).
2. **International Development Association Ordinance, 1960 (Ordinance No. XX of 1960)** —
   promulgated 2 June 1960 (commenced by Gazette notification, fn. 7 October 1960); FCF payments
   & notes (`s. 3`), SBP depository (`s. 4`), two-prong domestic proviso (`s. 5`), no
   Schedule-amendment or rule-making clause; Schedule Article VIII (`ss. 1–10`): **no general
   immunity from private suits** where venue nexus exists (`s. 3`), member-suit bar, pre-judgment
   seizure bar, executive/legislative seizure immunity, archives inviolability, personnel without
   experts (`s. 8`), **automatic local-national exclusion** from salary tax exemption (`s. 9(b)`),
   issued-vs.-guaranteed security tax asymmetry (`s. 9(c)–(d)`), **no general Article waiver**
   (waiver only in `s. 8(i)`), and domestic implementation duty (`s. 10`).
3. **Islamic Development Bank Ordinance, 1978 (PDF: Ordinance No. VI of 1978)** — promulgated
   22 February 1978, retrospectively deemed effective **23 April 1975** (`s. 1(3)`); FCF payments
   without a non-interest-bearing notes clause (`s. 3`), SBP depository (`s. 4`), two-prong
   domestic proviso (`s. 5(1)`), Schedule Chapter VII (`Arts. 50–54, 56–59, 61` — **Arts. 55 and
   60 omitted**): general judicial-process immunity with a **narrower two-ground exception**
   (`raise money`, `buy and sell or under write the sale of securities`, **omitting standalone
   `"guarantee obligations"`** — so guarantees connected with raising money or securities fall
   within Art. `52(1)`, whereas bare guarantees unconnected with raising money/securities remain
   immune), member-suit bar, pre-judgment seizure bar, **`administrative or legislative`**
   asset immunity (`Art. 53`), communications compared to **`any other international organisation`**
   (`Art. 57`), personnel without experts (`Art. 58`), **unconditional** salary tax exemption for
   President/Executive Directors/officers/employees with no local-national exclusion or opt-out
   (`Art. 59(2)`), **security-only and dividend-only** (explicit textual reading covering the
   security itself and dividends, omitting `"obligation"` and `"interest"`) tax
   clauses (`Art. 59(3)–(4)`), and discretionary institutional waiver (`Art. 61`).
4. **Industrial Development Bank of Pakistan (Reorganization and Conversion) Act, 2011 (Act No.
   XII of 2011)** — commenced **14 May 2011**; incorporation of IDBL & stamp-duty exemption
   (`s. 3`), deemed banking company until SBP `s. 27` licence or `s. 14(2)` self-repeal after 18
   months (`s. 4`), Gazette vesting, NAV
   allotment, fair net value & `Notwithstanding` Companies Ord. `s. 146` (`s. 5`), **permanent
   employees with `≥ 1 year` continuous service** plus retired-employee continuity and no
   transfer compensation (`s. 6`), contracts, pending proceedings with 1961 Ord. mutatis mutandis,
   GoP lender guarantees (`ss. 7–8`), ouster & indemnity (`ss. 9–10`), `2-year` removal-of-
   difficulties sunset (`s. 13`), **`18-month` automatic self-repeal** saving only `s. 3(1)` and
   `s. 8` (barring prospective new `s. 13` orders after `14 Nov 2012`, subject to GCA `s. 6`
   savings for prior orders/accrued rights, `s. 14(2)`), and validation window `[26 Nov 2009, 14 May 2011)`
   for acts of IDBP or its officers (`s. 15`).
5. **Regional Development Finance Corporation and Small Business Finance Corporation
   (Amalgamation and Conversion) Ordinance, 2001 (Ordinance No. LVI of 2001)** — promulgated
   **19 October 2001**; **`90-day`** amalgamation-scheme clock (`s. 3`), **registration-fee** and
   **stamp-duty** exemptions & fair net value (`s. 4`), Gazette vesting & **`Without prejudice
   to`** Companies Ord. `s. 146` (`s. 5`), continuation of **existing deposits** & `"bank"` name
   (`s. 6`), **permanent employees with `≥ 1 year` continuous service** (`s. 7`), contracts &
   proceedings (`s. 8`), ouster & indemnity (`ss. 9–10`), `2-year` removal-of-difficulties sunset
   (`s. 13`), and repeal on effective date (`s. 14`).
6. **Agricultural Development Bank of Pakistan (Reorganization and Conversion) Ordinance, 2002
   (Ordinance No. LX of 2002)** — conversion of ADBP into a public limited company (`s. 3`; note
   `"ZTBL"` does not appear in the statutory text), Gazette vesting, **`net value`** (omits
   `"fair"`), Stamp Act 1899 override & `Notwithstanding` `s. 146` (`s. 4`), existing deposits &
   `"bank"` name (`s. 5`), transfer of **all** employees in service before effective date with no
   1-year or permanent restriction (`s. 6`), contracts, pending proceedings with 1961 Ord. mutatis
   mutandis & **`3-year` arrears-of-land-revenue recovery window** (`s. 7(3)`), **good-faith-
   qualified** bar of jurisdiction (`s. 8(1)`), unbounded removal of difficulties (`s. 11`), and
   repeal after dissolution (`s. 12`).
7. **Pakistan Insurance Corporation (Re-Organization) Ordinance, 2000 (Ordinance No. XXXVI of
   2000)** — promulgated **11 August 2000**; selective Gazette vesting into **PRCL** & order-
   specified employee transfer (`s. 3(1)–(3)`), **`30-day`** shareholder cash-out option at
   principal with **old PIC shares surrendered to the Federal Government** and corresponding new
   PRCL shares issued in the name of the President (`s. 3(4)` proviso), **`120-day`** automatic
   stock-exchange delisting/relisting switch taking effect **immediately after close of trading on
   day 120** on exchanges where PIC was previously listed (`s. 3(5)`), deemed charge registration under Companies
   Ord. `ss. 121/130` (`s. 3(6)`), **stamp-duty** (`s. 3(7)`) and **registration-fee** (`s. 5`)
   exemptions, reinsurance contract continuation/run-off swept into vested liabilities (`s. 3`
   Expl.(b)), FG guarantee of service/pensioner terms (`s. 4(1)`), adverse service-term
   alteration gate (`s. 4(2)`), **stricter pension alteration gate** requiring both consent and
   appropriate compensation (`s. 4(3)`), unbounded removal of difficulties (`s. 6`), and repeal of
   PIC Act 1952 upon **incorporation and registration** (`s. 7`).
8. **Pakistan Industrial Development Corporation (Dissolution) Ordinance, 1984 (Ordinance No. LII
   of 1984)** — promulgated **7 November 1984**; transfer of projects/properties to PIDCL or a
   subsidiary and Managed Company/subsidiary shares to PIDCL (`s. 4`), contracts & proceedings
   (`s. 5`), transfer of **all** Corporation employees and project employees **by whomsoever
   appointed** on `not less favourable` terms with **statutory bar on both compensation and
   designation claims** (`s. 6`), two-step dissolution & repeal of 1962 Ord. (`s. 7`), Employees
   Provident Fund devolution (`s. 8`), ouster & indemnity (`s. 9`), and **`1-year`** removal-of-
   difficulties order sunset (`s. 12` proviso — noting the proviso textually names `"order"` while
   the main clause mentions `"order or ... directives"`).
9. **Banks (Transfer of Assets and Liabilities) Act, 1974 (PDF: Act No. XI of 1974)** — commenced
   **1 March 1974**; automatic transfer to National Bank of Pakistan of specified offices/branches
   of Eastern Mercantile Bank Ltd. (7 cities) and Eastern Banking Corporation Ltd. (4 cities)
   (`ss. 2, 4`, Schedule), **asymmetric geographic scope** (assets inside/outside Pakistan vs.
   liabilities limited to Federal Capital, Punjab, and Sind) plus FG **`excepted liabilities`**
   (`s. 6`), **`7-day`** delivery clock (`s. 7`), Magistrate search/seizure warrant to police
   officer **not below the rank of Inspector** (`s. 8`), **`3-month`** Chartered-Accountant-audited
   evaluation report (`s. 9`), good-faith validation (`s. 10`) and **special limitation exclusion**
   (`s. 11`) for `16 December 1971` to `1 March 1974`, penalty up to `3 years` / uncapped fine /
   both (`s. 13`), two-prong ouster & indemnity (`ss. 14–15`), and unbounded removal of
   difficulties (`s. 17`).
10. **Pakistan Banking (Prevention of Default and Evasion of Liabilities) Ordinance, 1947
    (Ordinance No. V of 1947)** — promulgated **15 December 1947**; bar on acting under foreign
    Government/authority instructions without prior written approval (`s. 3`), complaint →
    FG explanation/statement order → non-compliance/dissatisfaction → discretionary FG officer
    authorization for search & break-open if necessary (`s. 4`), asset-removal freeze (`s. 5`),
    payment/delivery order → seizure → **exact surplus return after deducting FG incidental
    expenses** (`s. 6(3)`), substituted service requiring **`≥ 2` witnesses** (`s. 7`), Manager
    criminal penalty (`≤ 3 years` / uncapped fine / both) across four predicate grounds (`s. 8`),
    FG withdrawal/amendment on sufficient cause for **`ss. 5 and 6` orders only** (`s. 9`),
    and bar of proceedings for `"anything done or in good faith intended to be done"` (`s. 10`,
    where good faith qualifies intended acts on its face).
11. **West Pakistan Undesirable Companies Ordinance, 1959 (PDF: W.P. Ordinance No. XXII of 1959 —
    provincial enactment)** — promulgated **22 April 1959** (extending to West Pakistan excluding
    Tribal Areas, `s. 1(2)`); `"specified purpose"` chance/lottery schemes with **Insurance Act,
    1938** carve-out and mixed-purpose capture (`s. 2`), registration bar on carrying or intending
    to carry on (`s. 3`) vs. existing `"undesirable company"` carrying on business (`s. 2(1)(c)`)
    & voiding transactions with the company or its representative officers/agents (`s. 4(2)`),
    cash deposit & preservation duty with joint-and-several civil liability (`s. 5`), **`3-day`**
    statement-of-assets clock (`s. 6`), mandatory winding-up & deemed dissolution (`ss. 7–8`),
    gazetted-officer search & management handover (`s. 9`), **cognizable** (`s. 10`) yet **barred
    from court cognizance without prior written registrar consent** (`s. 11`), and a **four-tier
    substantive-penalty ladder** culminating in `s. 12`'s **rule-making enabling ceiling**
    (`≤ 3 months` OR `≤ Rs. 1,000`, **disjunctive-only** for substantive sentences — no `"or with
    both"`).
12. **Multi-unit Co-operative Societies Act, 1942 (Act No. VI of 1942)** — enacted **2 March
    1942**; multi-jurisdiction trigger (`s. 1(3)` + `s. 3A`: `≥ 2` Provinces OR Federal Capital +
    `≥ 1` Province), deemed registration in object-Provinces vs. home-jurisdiction law for
    registration/control/dissolution (`ss. 2(1), 3(1), 3A(1)`), **`6-month`** non-home branch
    bye-laws filing clock (with GCA `s. 10` office-closure reopening) & host-Province **branch
    audit, inspection, and on-demand returns/information** (`ss. 2(2)–(3), 3(2)–(3), 3A(2)–(3)`),
    Federal Capital registration under the federally appointed **Federal Capital Registrar**
    (`s. 3A`, added 1979), **Central Registrar exclusive displacement of Provincial Registrars**
    (`s. 4(2)` — not displacing the Federal Capital Registrar), and **`fineOnly` `≤ Rs. 50`**
    substantive-sentence penalty (contingent default imprisonment under GCA `s. 25` + PPC `ss. 64,
    67` remaining separate) + discretionary cancellation under `s. 5` (which omits `s. 3A(2)`!).

## Primary-Source Statutory Anomalies, Numbering Discrepancies & PDF Misprints Documented

Every discrepancy below was verified directly in the official Pakistan Code PDFs in `src-data/pdfs/`:
* **IsDB 1978 Ordinance number & Schedule gaps:** The official PDF prints **`ORDINANCE NO. VI OF
  1978`** (not `XXII of 1978`). Its Schedule prints Chapter VII Articles `50–54, 56–59, 61`,
  omitting **Art. 55** and **Art. 60**. Further, **Art. 52(1)** omits `"to guarantee obligations"`
  from the exception to judicial immunity even though the venue clause still mentions `"guaranteed
  securities"`. Printer typos include `"whosesoever"` (Arts. 52(3), 53), `"under write"` (Art.
  52(1)), `"arc"` (Art. 58(ii)), `"properly"` (Art. 59(1)), and `"location and of any office"`
  (Art. 59(4)(ii)).
* **ADB 1971 & IDA 1960 PDF quirks:** ADB 1971 omits text via asterisks between Art. 56(4) and
  Art. 57 and carries orphaned `"page 558, supra"` footnotes; IDA 1960 prints `"ORIDNANCE NO. XX
  OF 1960"` (p. 2), `"deriving claims for members"` (Art. VIII s. 3, p. 4), singular `"other local
  national"` (s. 9(b), p. 5), and a missing closing parenthesis in s. 9(d) (p. 5).
* **IDBP 2011 `s. 13` vs. `s. 14(2)` proven 6-month prospective dead-zone:** `s. 13` sets a **2-year**
  sunset (`14 May 2011` → `14 May 2013`) on removal of difficulties, yet `s. 14(2)` automatically
  repeals the **entire Act** — saving ONLY `s. 3(1)` and `s. 8` — after **18 calendar months**
  (`14 November 2012`)! Prospective new `s. 13` orders during `15 November 2012` through `14 May
  2013` are therefore legally inoperable (`idbp_removal_of_difficulties_dead_zone`), while prior
  orders duly made before repeal and accrued rights remain saved under General Clauses Act, 1897
  `s. 6`. PDF also prints `"financiers or IDBP"`, `"(XLVII of I984)"`, `"(LVll of 1962)"`, `"lDBP"`,
  `"XXXI or 1961"`, `"purposes or this Act"`, and Greek question mark `;` (`U+037E`) for semicolons.
* **RDFC/SBFC 2001 footnote & text quirks:** Footnote on p. 2 prints effective date `"1-1-2001"`
  citing `S.R.O. 898(I)/2001, dt. 29-12-2001` (almost 10 months before the Ordinance's promulgation
  on `19-10-2001`, an apparent misprint for `1-1-2002`). `s. 10` prints `"good faith hone"`;
  `s. 14` prints `"Act, 1972 (XXIX)"` omitting `"of 1972"`.
* **ADBP 2002 PDF omissions:** The PDF header omits the promulgation date altogether and never
  mentions the corporate name `"ZTBL"` (referring only to `"the Company"`). `s. 8(2)` prints
  `"order trade thereunder"` and `s. 12` prints `"ABDP"`.
* **PIC/PRCL 2000 printing & timing quirks:** `s. 3(4)` drops words (`"issue fully Paid result in
  each shareholder"`), `s. 4(1)` cites `"sub-section (2)"` without naming `section 3`, and `s. 7`
  fixes the repeal trigger of the 1952 Act at **incorporation and registration** of PRCL (distinct
  from dissolution/effective-date triggers, without ruling out a same-day `s. 3` vesting order).
* **PIDC 1984 `s. 12` proviso wording:** `s. 12` authorizes `"make such order or issue such
  directives"`, whereas its 1-year proviso literally says `"no such order shall be made"`, omitting
  an express reference to `"directives"`.
* **Banks (Transfer of Assets and Liabilities) Act, 1974 Act number & typo:** The official PDF
  prints **`ACT NO. XI OF 1974`** (not `XXI of 1974`). `s. 10` prints `"Eastern Bank Limited"`,
  omitting `"Mercantile"`. The Act contains no employee-transfer or arbitration clause.
* **Banking Default Ordinance, 1947 statutory gap:** `s. 8` penalizes only breaches of `ss. 4, 5,
  6` by `"the Manager of a Bank"` — a bare breach of `s. 3` (acting on foreign instructions) is
  unpenalized by `s. 8`. There is no statutory appeal clock or claim-verification clock (`s. 9`
  allows FG withdrawal/amendment on sufficient cause for `ss. 5 and 6` orders only, not `s. 4`).
* **West Pakistan Undesirable Companies Ordinance, 1959 Ordinance number & typos:** The official
  PDF prints **`WEST PAKISTAN ORDINANCE No. XXII OF 1959`** (not `W.P. Ord. X of 1959`).
  `s. 1(2)` prints `"Wes Pakistan"`, `s. 2(1)(b)` cites `"Insurance Act, 1938 (V of 1938)"`
  (historically `IV of 1938`), and `s. 9(1)` prints `"undesiredable company"`.
* **Multi-unit Co-operative Societies Act, 1942 scope & `s. 5`/`s. 3A(2)` gap:** Pakistan's Act VI
  of 1942 in the official PDF consists solely of `ss. 1, 2, 3, 3A, 4, 5, 6` — it contains **no**
  post-1956 Indian-style schemes of reconstitution, reorganization, or amalgamation. When `s. 3A`
  (Federal Capital societies) was added in 1979, neither `s. 4(2)` (displacing Provincial
  Registrars) nor `s. 5` (citing only `ss. 2(2)` and `3(2)`) was amended to mention `s. 3A`,
  leaving Federal Capital branch-filing defaults outside `s. 5`'s Rs. 50 penalty and cancellation
  power (`mucs42_jurisdiction_central_registrar_and_s5_s3A_gap`).

Every single theorem in this file is kernel-checked with **zero axioms** (no `sorry`, no `axiom`,
no `native_decide`, no `propext`, no `Classical.choice`, no `Quot.sound`). -/

namespace Statutes.DevelopmentBanksAndPublicReorganization

/-! ## Primary-Source PDF Paths (11 Federal Statutes + 1 West Pakistan Provincial Ordinance + 4 Overlay Sources) -/

private def adbPdf : String :=
  "pdfs/administratora09241bd16f61d40a055c519805e850b-e03f9ddbae7b.pdf"

private def idaPdf : String :=
  "pdfs/administratore4c4cbbff677c804a406277d0f1bc239-d8d196c768a9.pdf"

private def isdbPdf : String :=
  "pdfs/administrator4e3cd6490cf146c10611923f82b5a6cf-6e9a04e16000.pdf"

private def idbpPdf : String :=
  "pdfs/administratorddf3e3fc89e79d12e051082e9fdaa1e7-048affcaefef.pdf"

private def rdfcPdf : String :=
  "pdfs/administrator806b77447397a52a9bd37aa6399878f4-81c3ec4d672b.pdf"

private def adbpPdf : String :=
  "pdfs/administrator95e7dc646919577998f4706dc8b82ccd-95d08a2f04b1.pdf"

private def picPdf : String :=
  "pdfs/administrator1c965c4e8c39cb3fb88c8d52c7a1a313-6ca8549d9ece.pdf"

private def pidcPdf : String :=
  "pdfs/administratorabf2c799818b1c3b4cad372a4972698c-474423bffc28.pdf"

private def banks74Pdf : String :=
  "pdfs/administrator2206851d997920a2e40dfb7fb73292aa-f9e794cbc131.pdf"

private def bd47Pdf : String :=
  "pdfs/administratordd27c025343e72b7598e0dae6c72240c-b714f95d53a3.pdf"

private def uc59Pdf : String :=
  "pdfs/administrator9f0acce7b85b7200d55dfbdba1c11fe7-6541c0377b82.pdf"

private def mucs42Pdf : String :=
  "pdfs/administrator95b1b3b4987792e0d3cc23e46ce18969-3c854d1d137b.pdf"

private def ppcPdf : String :=
  "pdfs/administratord5622ea3f15bfa00b17d2cf7770a8434-2e8ffbdbe21c.pdf"

private def gcaPdf : String :=
  "pdfs/administratore8a332cad1093952d0ecb86288b38c75-ded5b433181b.pdf"

private def limPdf : String :=
  "pdfs/administrator3294e35255f255ea96b3356091fb4844-99f2a0fee4ac.pdf"

private def constPdf : String :=
  "constitution/administrator9d8e2ecc414c6d3371ac41114b61a2c4-ef05ae93ff67.pdf"

/-! ## 0. Shared Zero-Axiom Primitives, Validated Dates, Sentencing Hygiene & Legal Overlays -/

private theorem z_and_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private theorem z_and_false_right (a : Bool) : (a && false) = false := by
  cases a <;> rfl

private theorem z_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ b ih => exact Nat.le_trans ih (Nat.le_succ (a + b))

private theorem z_le_add_left (a b : Nat) : a ≤ b + a := by
  rw [Nat.add_comm]
  exact z_le_add_right a b

private theorem z_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction b generalizing a with
  | zero =>
    cases a with
    | zero => rfl
    | succ a => exact absurd h (Nat.not_succ_le_zero a)
  | succ b ih =>
    cases a with
    | zero => exact Nat.zero_sub (b + 1)
    | succ a =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem z_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.add_succ, Nat.add_succ, Nat.add_succ, ih]

/-- Inclusive elapsed-unit window: `action` is timely after `trigger` within `limit` completed
units iff `trigger ≤ action ≤ trigger + limit`. -/
def withinWindow (trigger action limit : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + limit)

/-- An action strictly before its trigger is never timely. -/
theorem withinWindow_before_trigger {trigger action limit : Nat} (hlt : action < trigger) :
    withinWindow trigger action limit = false := by
  show (decide (trigger ≤ action) && decide (action ≤ trigger + limit)) = false
  rw [decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

/-- Exact upper boundary: `trigger + limit` is timely and `trigger + limit + 1` is late. -/
theorem withinWindow_boundary (trigger limit : Nat) :
    withinWindow trigger (trigger + limit) limit = true ∧
    withinWindow trigger (trigger + limit + 1) limit = false := by
  refine ⟨z_and_intro (decide_eq_true (z_le_add_right trigger limit))
            (decide_eq_true (Nat.le_refl (trigger + limit))), ?_⟩
  show (decide (trigger ≤ trigger + limit + 1) &&
        decide (trigger + limit + 1 ≤ trigger + limit)) = false
  rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (trigger + limit))), z_and_false_right]

/-- Minimum-delay check: `action` is at or after `trigger + gap`. -/
def atOrAfterOffset (trigger action gap : Nat) : Bool :=
  decide (trigger + gap ≤ action)

/-- Boundary of `atOrAfterOffset` for positive `gap`. -/
theorem atOrAfterOffset_boundary (trigger gap : Nat) (hg : 0 < gap) :
    atOrAfterOffset trigger (trigger + gap) gap = true ∧
    atOrAfterOffset trigger (trigger + gap - 1) gap = false := by
  refine ⟨decide_eq_true (Nat.le_refl (trigger + gap)), ?_⟩
  apply decide_eq_false
  intro hle
  have hpos : 0 < trigger + gap := Nat.lt_of_lt_of_le hg (z_le_add_left gap trigger)
  have hlt : trigger + gap - 1 < trigger + gap := Nat.sub_lt hpos Nat.zero_lt_one
  exact Nat.lt_irrefl (trigger + gap) (Nat.lt_of_le_of_lt hle hlt)

/-! ### 0.1 Validated Gregorian Calendar Dates -/

structure Date where
  y : Nat
  m : Nat
  d : Nat
  deriving DecidableEq, Repr

def isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 => 31 | 2 => if isLeapYear y then 29 else 28 | 3 => 31 | 4 => 30 | 5 => 31 | 6 => 30
  | 7 => 31 | 8 => 31 | 9 => 30 | 10 => 31 | 11 => 30 | 12 => 31 | _ => 0

/-- Valid Gregorian calendar date guard (`1 ≤ y`, `1 ≤ m ≤ 12`, and `1 ≤ d ≤ daysInMonth y m`). -/
def Date.valid (x : Date) : Bool :=
  decide (1 ≤ x.y) && decide (1 ≤ x.m) && decide (x.m ≤ 12) &&
    decide (1 ≤ x.d) && decide (x.d ≤ daysInMonth x.y x.m)

/-- Chronological sort key `yyyymmdd` for valid dates. -/
def Date.key (x : Date) : Nat :=
  x.y * 10000 + x.m * 100 + x.d

/-- Validated chronological `≤` (returns `false` if either date is invalid). -/
def Date.le (a b : Date) : Bool :=
  a.valid && b.valid && decide (a.key ≤ b.key)

/-- Validated chronological `<` (returns `false` if either date is invalid). -/
def Date.lt (a b : Date) : Bool :=
  a.valid && b.valid && decide (a.key < b.key)

/-- Corresponding date `k` calendar months later (clamped to month-end if shorter). -/
def Date.addMonths (x : Date) (k : Nat) : Date :=
  let total := x.m - 1 + k
  let ny := x.y + total / 12
  let nm := total % 12 + 1
  { y := ny, m := nm, d := min x.d (daysInMonth ny nm) }

/-- Corresponding date `k` calendar years later (clamped on 29 February -> 28 February). -/
def Date.addYears (x : Date) (k : Nat) : Date :=
  x.addMonths (12 * k)

/-- Days elapsed before month `m` within year `y` (1-indexed month). -/
def daysBeforeMonth (y m : Nat) : Nat :=
  match m with
  | 1 => 0
  | 2 => 31
  | 3 => if isLeapYear y then 60 else 59
  | 4 => if isLeapYear y then 91 else 90
  | 5 => if isLeapYear y then 121 else 120
  | 6 => if isLeapYear y then 152 else 151
  | 7 => if isLeapYear y then 182 else 181
  | 8 => if isLeapYear y then 213 else 212
  | 9 => if isLeapYear y then 244 else 243
  | 10 => if isLeapYear y then 274 else 273
  | 11 => if isLeapYear y then 305 else 304
  | 12 => if isLeapYear y then 335 else 334
  | _ => 0

/-- Exact count of leap years strictly before year `y` (`y ≥ 1`). -/
def leapYearsBefore (y : Nat) : Nat :=
  let p := y - 1
  p / 4 - p / 100 + p / 400

/-- Exact proleptic Gregorian day number (for valid dates with `y ≥ 1`). -/
def Date.dayNumber (x : Date) : Nat :=
  (x.y - 1) * 365 + leapYearsBefore x.y + daysBeforeMonth x.y x.m + (x.d - 1)

/-- Validated Gregorian date-window check for exact `limit` calendar days (`a ≤ b ≤ a + limit`
in exact day numbers). -/
def withinCalendarDays (trigger action : Date) (limitDays : Nat) : Bool :=
  trigger.valid && action.valid &&
    decide (trigger.dayNumber ≤ action.dayNumber) &&
    decide (action.dayNumber ≤ trigger.dayNumber + limitDays)

/-- Validated Gregorian deadline check with optional office/court closure reopening (modeling
General Clauses Act, 1897 `s. 10(1)` for Central Act office deadlines and Limitation Act, 1908
`s. 4` for court deadlines):
* `nextOpenDayIfLastDayClosed = none`: office/court is open on `lastDay`, so `filingDate` is timely
  iff `triggerDate ≤ filingDate ≤ lastDay`.
* `nextOpenDayIfLastDayClosed = some reopenDate`: office/court is closed on `lastDay` and next
  re-opens on `reopenDate` (`lastDay < reopenDate`), so `filingDate` is timely iff
  `triggerDate ≤ filingDate` and either `filingDate < lastDay` or `filingDate = reopenDate`. -/
def timelyWithReopen (triggerDate lastDay filingDate : Date)
    (nextOpenDayIfLastDayClosed : Option Date) : Bool :=
  triggerDate.valid && lastDay.valid && filingDate.valid &&
    Date.le triggerDate filingDate &&
    match nextOpenDayIfLastDayClosed with
    | none => Date.le filingDate lastDay
    | some reopenDate =>
        reopenDate.valid && Date.lt lastDay reopenDate &&
          (Date.lt filingDate lastDay || decide (filingDate = reopenDate))

/-- Gregorian calendar sanity checks: year-0 rejection (`⟨0, 1, 1⟩`), leap years (1972, 2000, 2024
vs. 1900, 1974), exact day spans used in this module (`16 Dec 1971` to `1 Mar 1974` = `806` days;
`19 Oct 2001` + `90` days = `17 Jan 2002`; `22 Apr 1959` + `3` days = `25 Apr 1959`; `2 Mar 1942`
+ `6` months = `2 Sep 1942`). -/
theorem date_calendar_sanity :
    Date.valid ⟨0, 1, 1⟩ = false ∧
    Date.valid ⟨1972, 2, 29⟩ = true ∧ Date.valid ⟨1974, 2, 29⟩ = false ∧
    Date.valid ⟨1900, 2, 29⟩ = false ∧ Date.valid ⟨2000, 2, 29⟩ = true ∧
    (Date.dayNumber ⟨1974, 3, 1⟩ - Date.dayNumber ⟨1971, 12, 16⟩ = 806) ∧
    (Date.dayNumber ⟨2002, 1, 17⟩ - Date.dayNumber ⟨2001, 10, 19⟩ = 90) ∧
    (Date.dayNumber ⟨1959, 4, 25⟩ - Date.dayNumber ⟨1959, 4, 22⟩ = 3) ∧
    (Date.addMonths ⟨1942, 3, 2⟩ 6 = ⟨1942, 9, 2⟩) := by
  decide +kernel

/-! ### 0.2 Sentencing Hygiene & PPC s. 63 / General Clauses Act, 1897 s. 25 Overlay -/

inductive ImprisonmentKind where
  | simple
  | rigorous
  deriving DecidableEq, Repr

/-- Description of imprisonment specified by a penalty clause. -/
inductive PrisonDescription where
  | eitherDescription
  | simpleOnly
  | rigorousOnly
  | unstated
  deriving DecidableEq, Repr

/-- How a statutory penalty clause combines **primary / substantive** imprisonment and fine for
the offence itself (distinct from contingent imprisonment in default of payment of a fine under
General Clauses Act, 1897 `s. 25` read with Pakistan Penal Code, 1860 `ss. 64, 67`).
* `both`: conjunctive ("imprisonment ... and fine").
* `eitherOrBoth`: "imprisonment ..., or with fine ..., or with both".
* `eitherOnly`: strictly disjunctive substantive sentence "imprisonment ... or with fine" (NO
  "or with both", e.g., West Pakistan Undesirable Companies Ordinance, 1959, s. 12).
* `fineOnly`: substantive fine only, no substantive imprisonment for the offence itself (e.g.,
  Multi-unit Co-operative Societies Act, 1942, s. 5; contingent simple imprisonment in default of
  fine payment under PPC ss. 64 & 67 remains separate).
* `imprisonmentOnly`: substantive imprisonment only, no fine. -/
inductive SentenceMode where
  | both
  | eitherOrBoth
  | eitherOnly
  | fineOnly
  | imprisonmentOnly
  deriving DecidableEq, Repr

/-- Statutory punishment ceiling. Imprisonment ceiling `maxMonths` is expressed in months;
`maxFine = none` means no rupee ceiling is expressed by the clause (governed by PPC s. 63 via
General Clauses Act, 1897 s. 25: unlimited, but shall not be excessive). -/
structure SentenceBand where
  maxMonths   : Nat
  maxFine     : Option Nat
  description : PrisonDescription
  mode        : SentenceMode
  deriving DecidableEq, Repr

def kindOk (d : PrisonDescription) (k : ImprisonmentKind) : Bool :=
  match d, k with
  | .simpleOnly, .rigorous => false
  | .rigorousOnly, .simple => false
  | _, _ => true

def termOk (b : SentenceBand) (months : Nat) (k : ImprisonmentKind) : Bool :=
  decide (0 < months) && decide (months ≤ b.maxMonths) && kindOk b.description k

def ppcS63Text : StatutoryText :=
  { act := "Pakistan Penal Code, 1860 (Act XLV of 1860)"
    citation := "Section 63"
    pdfFile := ppcPdf
    pdfPage := 41
    verbatim := "63. Amount of fine. Where no sum is expressed to which a fine may extend, the amount of fine to which the offender is liable is unlimited, but shall not be excessive." }

def ppcS64Text : StatutoryText :=
  { act := "Pakistan Penal Code, 1860 (Act XLV of 1860)"
    citation := "Section 64"
    pdfFile := ppcPdf
    pdfPage := 41
    verbatim := "64. Sentence of imprisonment for non-payment of fine. In every case of an offence punishable with imprisonment as well as fine, in which the offender is sentenced to a fine, whether with or without imprisonment, and in every case of an offence punishable with imprisonment or fine, or with fine only, in which the offender is sentenced to a fine, it shall be competent to the Court which sentences such offender to direct by the sentence that, in default of payment of the fine, the offender shall suffer imprisonment for a certain term, which imprisonment shall be in excess of any other imprisonment to which he may have been sentenced or to which he may be liable under a commutation of a sentence." }

def ppcS67Text : StatutoryText :=
  { act := "Pakistan Penal Code, 1860 (Act XLV of 1860)"
    citation := "Section 67"
    pdfFile := ppcPdf
    pdfPage := 42
    verbatim := "67. Imprisonment for non-payment of fine, when offence punishable with fine only. If the offence be punishable with fine only, the imprisonment which the Court imposes in default of payment of the fine shall be simple, and the term for which the Court directs the offender to be imprisoned, in default of payment of fine, shall not exceed the following scale, that is to say, for any term not exceeding two months when the amount of the fine shall not exceed fifty rupees, and for any term not exceeding four months when the amount shall not exceed one hundred rupees, and for any term not exceeding six months in any other case." }

def gcaS25Text : StatutoryText :=
  { act := "General Clauses Act, 1897 (Act X of 1897)"
    citation := "Section 25"
    pdfFile := gcaPdf
    pdfPage := 22
    verbatim := "25. Recovery of fines. Sections 63 to 70 of the Pakistan Penal Code and the | provisions of the Code of Criminal Procedure for the time being in force in relation to the issue and the execution of warrants for the levy of fines shall apply to all fines imposed under any Act Regulation, rule or bye-law unless the Act, Regulation, rule or bye-law contains an express provision to the" }

/-- PPC s. 67 scale (applied via GCA s. 25): maximum **contingent simple imprisonment** (in months)
that a Court may direct **in default of payment of a fine** for a `fineOnly` offence (`≤ Rs. 50` →
`2` months; `≤ Rs. 100` → `4` months; `> Rs. 100` → `6` months). Separate from substantive
punishment under `sentenceLawful`. -/
def ppcS67FineOnlyDefaultMaxMonths (fineRupees : Nat) : Nat :=
  if decide (fineRupees ≤ 50) then 2
  else if decide (fineRupees ≤ 100) then 4
  else 6

/-- A positive fine lawful under `b`: if a rupee ceiling is expressed, `fine ≤ cap`; if no ceiling
is expressed (`none`), the judicial non-excessiveness finding `fineNotExcessive` is mandatory
(PPC s. 63 via General Clauses Act, 1897 s. 25). -/
def fineOk (b : SentenceBand) (fine : Nat) (fineNotExcessive : Bool) : Bool :=
  decide (0 < fine) &&
    match b.maxFine with
    | none => fineNotExcessive
    | some cap => decide (fine ≤ cap)

/-- Whether a concrete **primary / substantive** offence sentence (`months` substantive imprisonment
of kind `k`, `fine` in rupees) is authorized by `b`. Strictly rejects `(months = 0, fine = 0)`
under every `SentenceMode`, enforces conjunctive vs. disjunctive (`eitherOnly` vs. `eitherOrBoth`
vs. `fineOnly`), checks `kindOk`, and applies PPC s. 63 non-excessiveness whenever `maxFine = none`.
Contingent imprisonment in default of payment of a fine under GCA s. 25 + PPC ss. 64, 67 is
separate from this substantive-sentence check. -/
def sentenceLawful (b : SentenceBand) (months : Nat) (k : ImprisonmentKind)
    (fine : Nat) (fineNotExcessive : Bool) : Bool :=
  match b.mode with
  | .both =>
      termOk b months k && fineOk b fine fineNotExcessive
  | .eitherOrBoth =>
      (termOk b months k && decide (fine = 0)) ||
      (decide (months = 0) && fineOk b fine fineNotExcessive) ||
      (termOk b months k && fineOk b fine fineNotExcessive)
  | .eitherOnly =>
      (termOk b months k && decide (fine = 0)) ||
      (decide (months = 0) && fineOk b fine fineNotExcessive)
  | .fineOnly =>
      decide (months = 0) && fineOk b fine fineNotExcessive
  | .imprisonmentOnly =>
      termOk b months k && decide (fine = 0)

/-- **Zero-sentence rejection:** `(months = 0, fine = 0)` is unlawful under EVERY `SentenceBand`. -/
theorem sentenceLawful_rejects_zero_zero (b : SentenceBand) (k : ImprisonmentKind) (ne : Bool) :
    sentenceLawful b 0 k 0 ne = false := by
  cases b with
  | mk maxM maxF desc mode =>
    cases mode <;> cases maxF <;> cases desc <;> cases k <;> cases ne <;> rfl

/-- **PPC s. 63 / GCA s. 25 non-excessiveness:** when `b.maxFine = none`, any fine component judged
excessive (`fineNotExcessive = false`) is rejected by `fineOk`. -/
theorem ppc63_rejects_excessive_uncapped_fine (b : SentenceBand) (h : b.maxFine = none)
    (fine : Nat) : fineOk b fine false = false := by
  show (decide (0 < fine) && match b.maxFine with | none => false | some cap => decide (fine ≤ cap)) = false
  rw [h]
  exact z_and_false_right _

/-- **Substantive-sentence mode separation (`eitherOnly` vs. `eitherOrBoth` vs. `fineOnly`):**
for primary/substantive sentences, under `eitherOnly`, imposing both positive imprisonment and
positive fine is always unlawful; under `fineOnly`, imposing any positive substantive imprisonment
is always unlawful (while contingent default imprisonment for unpaid fine under PPC ss. 64, 67 via
GCA s. 25 is governed separately). -/
theorem sentenceMode_separation (b : SentenceBand) (months fine : Nat)
    (hm : 0 < months) (hf : 0 < fine) (k : ImprisonmentKind) (ne : Bool) :
    (b.mode = .eitherOnly → sentenceLawful b months k fine ne = false) ∧
    (b.mode = .fineOnly → sentenceLawful b months k fine ne = false) := by
  refine ⟨?_, ?_⟩
  · intro hmode
    show (match b.mode with
      | .both => termOk b months k && fineOk b fine ne
      | .eitherOrBoth => _
      | .eitherOnly => (termOk b months k && decide (fine = 0)) ||
                       (decide (months = 0) && fineOk b fine ne)
      | .fineOnly => _
      | .imprisonmentOnly => _) = false
    rw [hmode]
    have hnf : fine ≠ 0 := fun h => Nat.lt_irrefl 0 (h ▸ hf)
    have hnm : months ≠ 0 := fun h => Nat.lt_irrefl 0 (h ▸ hm)
    rw [decide_eq_false hnf, decide_eq_false hnm, z_and_false_right]
    rfl
  · intro hmode
    show (match b.mode with
      | .both => _
      | .eitherOrBoth => _
      | .eitherOnly => _
      | .fineOnly => decide (months = 0) && fineOk b fine ne
      | .imprisonmentOnly => _) = false
    rw [hmode]
    have hnm : months ≠ 0 := fun h => Nat.lt_irrefl 0 (h ▸ hm)
    rw [decide_eq_false hnm]
    rfl

/-! ### 0.3 Limitation Act, 1908 (ss. 4, 12, 29(2)) & General Clauses Act, 1897 (ss. 6, 10) Overlays -/

def gcaS6Text : StatutoryText :=
  { act := "General Clauses Act, 1897 (Act X of 1897)"
    citation := "Section 6"
    pdfFile := gcaPdf
    pdfPage := 16
    verbatim := "6. Effect of repeal. Where this Act, or any Central Act or Regulation made after the commencement of this Act, repeals any enactment hitherto made or hereafter to be made, then, unless a different intention appears, the repeal shall not- (a) revive anything not in force or existing at the time at which the repeal takes effect; or (b) affect the previous operation of any enactment so repealed or anything duly done or suffered thereunder; or (c) affect any right, privilege, obligation or liability acquired, accrued or incurred under any enactment so repealed; or (d) affect any penalty, forfeiture or punishment incurred in respect of any offence committed against any enactment so repealed; or (e) affect any investigation, legal proceeding or remedy in respect of any such right, privilege, obligation, liability, penalty, forfeiture or punishment as aforesaid; and any such investigation, legal proceeding or remedy may be instituted, continued or enforced, and any such penalty, forfeiture or punishment may be imposed as if the repealing Act or Regulation had not been passed." }

def gcaS10Text : StatutoryText :=
  { act := "General Clauses Act, 1897 (Act X of 1897)"
    citation := "Section 10(1)"
    pdfFile := gcaPdf
    pdfPage := 18
    verbatim := "10. Computation of time. (1) Where, by any Central Act or Regulation made after the commencement of this Act, any act or proceeding is directed or allowed to be done or taken in any Court or office on a certain day or within a prescribed period, then, if the Court or office is closed on that day or the last day of the prescribed period, the act or proceeding shall be considered as done or taken in due time if it is done or taken on the next day afterwards on which the Court or office is open: Provided that nothing in this section shall apply to any act or proceeding to which the Limitation Act, 1908 (IX of 1908), applies." }

def limS4Text : StatutoryText :=
  { act := "Limitation Act, 1908 (Act IX of 1908)"
    citation := "Section 4"
    pdfFile := limPdf
    pdfPage := 4
    verbatim := "4. Where Court is closed when period expires. Where the period of limitation prescribed for any suit, appeal or application expires on a day when the Court is closed, the suit, appeal or application may be instituted, preferred or made on the day that the Court re-opens." }

def limS12Text : StatutoryText :=
  { act := "Limitation Act, 1908 (Act IX of 1908)"
    citation := "Section 12(1)–(2)"
    pdfFile := limPdf
    pdfPage := 7
    verbatim := "12. Exclusion of time in legal proceedings. (1) In computing the period of limitation prescribed for any suit, appeal or application, the day from which such period is to be reckoned shall be excluded. (2) In computing the period of limitation prescribed for an appeal, an application for leave to appeal and an application for a review of judgment, the day on which the judgment complained of was pronounced, and the time requisite for obtaining a copy of the decree, sentence or order appealed from or sought to be reviewed, shall be excluded." }

def limS29Text : StatutoryText :=
  { act := "Limitation Act, 1908 (Act IX of 1908)"
    citation := "Section 29(2)"
    pdfFile := limPdf
    pdfPage := 13
    verbatim := "(2) Where any special or local law prescribes for any suit, appeal or application a period of limitation different from the period prescribed therefor by the first schedule, the provisions of section 3 shall apply, as if such period were prescribed therefor in that schedule, and for the purpose of determining any period of limitation prescribed for any suit, appeal or application by any special or local law (a) the provisions contained in section 4, sections 9 to 18, and section 22 shall apply only in so far as, and to the extent to which, they are not expressly excluded by such special or local law; and (b) the remaining provisions of this Act shall not apply." }

inductive LimitationProceeding where
  | suit
  | appeal
  | application
  | nonJudicialAdministrative
  deriving DecidableEq, Repr

/-- Under Limitation Act, 1908 `s. 29(2)(a)`, when a special or local law prescribes for a suit,
appeal, or application a period of limitation **different from the First Schedule**
(`periodDiffersFromFirstSchedule = true`), the full default set — **`s. 4`, `ss. 9 to 18`, and
`s. 22`** (including `s. 4` court reopening and `s. 12` exclusion of time) — applies unless
expressly excluded by the special law. Non-judicial administrative clocks (such as executive
share-option or bye-law filings, governed instead by GCA `s. 10` for Central Acts) fall outside
`s. 29(2)`, and where the special law does not prescribe a differing period (`false`), `s. 29(2)`
is not triggered. -/
def limitationS29DefaultProvisionsApply (p : LimitationProceeding)
    (periodDiffersFromFirstSchedule : Bool)
    (expresslyExcludedBySpecialLaw : Bool) : Bool :=
  match p with
  | .nonJudicialAdministrative => false
  | _ => periodDiffersFromFirstSchedule && !expresslyExcludedBySpecialLaw

/-- Under `s. 29(2)(b)`, when `s. 29(2)` is triggered for a special-law judicial proceeding
prescribing a period different from the First Schedule, remaining provisions such as **`s. 5`**
(sufficient-cause condonation) do NOT automatically apply unless expressly extended by the special
law. -/
def limitationS5AppliesViaSpecialLaw (p : LimitationProceeding)
    (periodDiffersFromFirstSchedule : Bool)
    (expresslyExtendedBySpecialLaw : Bool) : Bool :=
  match p with
  | .nonJudicialAdministrative => false
  | _ => periodDiffersFromFirstSchedule && expresslyExtendedBySpecialLaw

/-- **Limitation Act `s. 29(2)` trigger & asymmetry:**
(1) for a special-law judicial suit/appeal/application prescribing a period different from the
    First Schedule and silent on the Limitation Act (`expresslyExcluded = false`), the default set
    (`s. 4`, `ss. 9–18`, `s. 22`) applies (`true`) while `s. 5` does NOT (`false`);
(2) if the special law does NOT prescribe a differing period (`periodDiffersFromFirstSchedule =
    false`) or expressly excludes them, `s. 29(2)(a)` does not apply (`false`);
(3) for non-judicial administrative deadlines, neither applies (GCA `s. 10` governs Central Act
    office closures instead). -/
theorem limitation_s29_special_law_asymmetry :
    limitationS29DefaultProvisionsApply .suit true false = true ∧
    limitationS29DefaultProvisionsApply .appeal true false = true ∧
    limitationS29DefaultProvisionsApply .application true false = true ∧
    limitationS29DefaultProvisionsApply .suit false false = false ∧
    limitationS29DefaultProvisionsApply .suit true true = false ∧
    limitationS29DefaultProvisionsApply .nonJudicialAdministrative true false = false ∧
    limitationS5AppliesViaSpecialLaw .suit true false = false ∧
    limitationS5AppliesViaSpecialLaw .suit true true = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 0.4 Constitution of Pakistan, 1973, Article 199(1)(a) & 199(3) Overlay on Statutory Ouster Clauses

Six statutes in this module contain statutory ouster / proceedings-bar clauses (`IDBP s. 9`,
`RDFC/SBFC s. 9`, `ADBP s. 8(1)`, `PIDC s. 9(1)`, `Banks 1974 s. 14`, and `Banking Default 1947
s. 10`, where `s. 10` bars proceedings for `"anything done or in good faith intended to be done"`,
grammatically qualifying intended acts by good faith on its face). An ordinary federal statute can
bar ordinary civil/statutory remedies, but CANNOT oust the constitutional writ jurisdiction of a
High Court under Article 199(1)(a)(ii) when all constitutional prerequisites are satisfied (and
subject to Article 199(3)'s Armed Forces exclusion). -/

def constArt199Text : StatutoryText :=
  { act := "Constitution of the Islamic Republic of Pakistan, 1973"
    citation := "Article 199(1)(a)"
    pdfFile := constPdf
    pdfPage := 94
    verbatim := "199. Jurisdiction of High Court.__ (1) Subject to the Constitution, a High Court may, if it is satisfied that no other adequate remedy is provided by law,__ (a) on the application of any aggrieved party, make an order- (i) directing a person performing, within the territorial jurisdiction of the Court, functions in connection with the affairs of the Federation, a Province or a local authority, to refrain from doing anything he is not permitted by law to do, or to do anything he is required by law to do; or (ii) declaring that any act done or proceeding taken within the territorial jurisdiction of the Court by a person performing functions in connection with the affairs of the Federation, a Province or a local authority has been done or taken without lawful authority and is of no legal effect; or" }

def constArt199Clause3Text : StatutoryText :=
  { act := "Constitution of the Islamic Republic of Pakistan, 1973"
    citation := "Article 199(3)"
    pdfFile := constPdf
    pdfPage := 94
    verbatim := "(3) An order shall not be made under clause (1) on application made by or in relation to a person who is a member of the Armed Forces of Pakistan, or who is for the time being subject to any law relating to any of those Forces, in respect of his terms and conditions of service, in respect of any matter arising out of his service, or in respect of any action taken in relation to him as a member of the Armed Forces of Pakistan or as a person subject to such law." }

/-- Kind of statutory ouster clause printed on the face of a federal statute. -/
inductive OusterScope where
  /-- Unqualified on its face ("no court shall call in question anything done or purported to be done"). -/
  | unqualifiedOnFace
  /-- Expressly qualified by good faith on its face (e.g., ADBP Ordinance, 2002, s. 8(1)). -/
  | goodFaithQualified
  /-- No separate ouster clause in the statute. -/
  | none
  deriving DecidableEq, Repr

/-- Whether a statutory ouster clause bars an **ordinary civil / statutory proceeding** on its face. -/
def ordinaryCourtBarredByOuster (scope : OusterScope) (actedInGoodFaith : Bool) : Bool :=
  match scope with
  | .unqualifiedOnFace => true
  | .goodFaithQualified => actedInGoodFaith
  | .none => false

/-- High Court constitutional writ review under Article 199(1)(a)(ii) & Article 199(3): survives
EVERY ordinary statutory ouster clause when (and only when) ALL constitutional prerequisites hold:
1. application by an aggrieved party with no other adequate remedy provided by law;
2. act done or proceeding taken **within the territorial jurisdiction of the High Court**;
3. respondent is a **person performing functions in connection with the affairs of the Federation,
   a Province, or a local authority** (excluding purely private actors);
4. application is **not excluded by Article 199(3)** (Armed Forces service/action bar); and
5. the act/proceeding was done or taken without lawful authority / coram non judice / mala fide. -/
def art199ReviewSurvivesOuster (_scope : OusterScope)
    (aggrievedNoAdequateRemedy : Bool)
    (withinHighCourtTerritorialJurisdiction : Bool)
    (performingFunctionsInConnectionWithFederationProvinceOrLocalAuthority : Bool)
    (notExcludedByArt199_3 : Bool)
    (withoutLawfulAuthorityOrMalaFide : Bool) : Bool :=
  aggrievedNoAdequateRemedy &&
    withinHighCourtTerritorialJurisdiction &&
    performingFunctionsInConnectionWithFederationProvinceOrLocalAuthority &&
    notExcludedByArt199_3 &&
    withoutLawfulAuthorityOrMalaFide

/-- **Constitutional supremacy & Art. 199(1)(a)(ii)/(3) jurisdictional gates:**
(1) When all five constitutional prerequisites hold, Article 199(1)(a)(ii) jurisdiction survives
    EVERY statutory `OusterScope`;
(2) Extraterritorial acts, purely private actors, and Armed Forces matters barred by Art. 199(3)
    all fail the Art. 199 gate (`false`);
(3) A good-faith-qualified ouster (`ADBP s. 8(1)`) does not bar ordinary courts for mala fide acts. -/
theorem art199_survives_all_statutory_ousters (scope : OusterScope) :
    art199ReviewSurvivesOuster scope true true true true true = true ∧
    art199ReviewSurvivesOuster scope true false true true true = false ∧
    art199ReviewSurvivesOuster scope true true false true true = false ∧
    art199ReviewSurvivesOuster scope true true true false true = false ∧
    ordinaryCourtBarredByOuster .unqualifiedOnFace false = true ∧
    ordinaryCourtBarredByOuster .goodFaithQualified false = false ∧
    ordinaryCourtBarredByOuster .goodFaithQualified true = true := by
  cases scope <;> decide +kernel

/-! ## Shared Multilateral Development Bank Immunity Vocabulary (Acts 1–3) -/

/-- Category of claimant suing a multilateral development bank. -/
inductive MdbClaimant where
  | memberState
  | memberAgencyOrInstrumentality
  | entityDerivingClaimFromMember
  | privateNonMember
  deriving DecidableEq, Repr

/-- Subject matter of a judicial action brought against a multilateral development bank.
Separates a guarantee claim **arising out of or in connection with** the Bank's powers to raise
money or buy/sell/underwrite securities (within IsDB Art. 52(1)'s exception as well as ADB Art.
50(1)) from a **bare guarantee of obligations** unconnected with raising money or securities
(within ADB Art. 50(1)'s explicit `"to guarantee obligations"` prong, but outside IsDB Art. 52(1)). -/
inductive MdbClaimKind where
  | borrowingOrRaisingMoney
  | guaranteeConnectedWithRaisingMoneyOrSecurities
  | bareGuaranteeOfObligationsUnconnectedWithRaisingOrSecurities
  | securitiesBuySellOrUnderwrite
  | generalPrivateContractOrTort
  deriving DecidableEq, Repr

/-- Venue nexus linking the forum country to the multilateral bank. -/
structure MdbVenueNexus where
  hasOfficeInCountry             : Bool
  hasServiceAgentInCountry       : Bool
  issuedOrGuaranteedInCountry    : Bool
  deriving DecidableEq, Repr

def MdbVenueNexus.satisfied (v : MdbVenueNexus) : Bool :=
  v.hasOfficeInCountry || v.hasServiceAgentInCountry || v.issuedOrGuaranteedInCountry

/-- Stage of judicial proceedings for seizure / attachment / execution of Bank assets. -/
inductive JudicialStage where
  | preFinalJudgment
  | postFinalJudgment
  deriving DecidableEq, Repr

/-- Kind of non-judicial state action against Bank property or assets. -/
inductive StateTakingAction where
  | executiveAction
  | administrativeAction
  | legislativeAction
  deriving DecidableEq, Repr

/-- Personnel category across the ADB, IDA, and IsDB Schedules. -/
inductive MdbPersonnelRole where
  | governor
  | president
  | directorOrExecutiveDirector
  | alternate
  | officerOrEmployee
  | expertPerformingMission
  deriving DecidableEq, Repr

/-- Domestic tax/customs claim tested against the uniform s. 5 proviso in all three Ordinances. -/
inductive DomesticTaxClaim where
  | generalInstitutionalTaxOrCustoms
  | unrestrictedResaleOfDutyFreeImports
  | taxPartOfGoodsPrice
  | chargeForServicesRendered
  deriving DecidableEq, Repr

/-- Basis for taxing an obligation/security issued or guaranteed by a multilateral bank
(ADB Art. 56(3)–(4), IDA Art. VIII s. 9(c)–(d), IsDB Art. 59(3)–(4)).
Explicitly enforces the **`"solely"`** qualifier in clause `(i)` across all three treaties: a tax
that discriminates on mixed or non-exclusive grounds (not *solely* because of Bank issuance or
guarantee) falls outside clause `(i)`. -/
inductive SecurityTaxBasis where
  | discriminatesSolelyBecauseIssuedOrGuaranteedByBank
  | discriminatesNotSolelyBecauseOfBank
  | soleBasisPlaceOrCurrencyOfIssueOrPayment
  | soleBasisBankOfficeLocation
  | generalNonDiscriminatoryResidenceOrIncome
  deriving DecidableEq, Repr

/-- Taxed object or yield under the multilateral security-taxation clauses (ADB Art. 56(3)–(4),
IDA Art. VIII s. 9(c)–(d), IsDB Art. 59(3)–(4)). Separates a tax on the **security itself** from
taxes on **yield/income** (`dividend` vs. `interest`) and on non-security **debt obligations** —
highlighting an explicit textual reading of IsDB Art. 59(3)–(4), which protects a Bank-issued or
guaranteed `security` and `any dividend thereon` while omitting `"obligation"` and `"interest"`. -/
inductive SecurityYieldKind where
  | securityItself
  | securityDividend
  | securityInterest
  | debtObligationItselfOrInterest
  deriving DecidableEq, Repr

/-- Domestic implementing machinery common to multilateral-bank Ordinances: Federal Consolidated
Fund routing, State Bank of Pakistan depository, authority to issue non-interest-bearing
non-negotiable notes, Gazette Schedule-amendment power, and rule-making power. -/
structure MdbDomesticMachinery where
  fcfPaymentsAndReceipts         : Bool
  sbpDepository                  : Bool
  nonInterestBearingNotesClause  : Bool
  gazetteScheduleAmendmentPower  : Bool
  ruleMakingPower                : Bool
  deriving DecidableEq, Repr

/-- Uniform domestic s. 5 proviso present in ADB s. 5(1), IDA s. 5, and IsDB s. 5(1): exempts
institutional operations from taxation/customs EXCEPT unrestricted duty-free import resale,
duties/taxes forming part of the price of goods sold, and charges merely for services rendered. -/
def mdbDomesticS5TaxExempt (claim : DomesticTaxClaim) : Bool :=
  match claim with
  | .generalInstitutionalTaxOrCustoms => true
  | .unrestrictedResaleOfDutyFreeImports => false
  | .taxPartOfGoodsPrice => false
  | .chargeForServicesRendered => false

/-! ## 1. Asian Development Bank Ordinance, 1971 (Ordinance No. IX of 1971) -/

def adbCommencementText : StatutoryText :=
  { act := "Asian Development Bank Ordinance, 1971 (Ordinance No. IX of 1971)"
    citation := "Preamble & Section 1"
    pdfFile := adbPdf
    pdfPage := 2
    verbatim := "THE ASIAN DEVELOPMENT BANK ORDINANCE, 1971 | ORDINANCE NO. IX | 16th April, 1971 | 1. Short title, extent and commencement.- (1) This Ordinance may be called the Asian Development Bank Ordinance, 1971. (2) It extends to the whole of Pakistan. (3) It shall come into force at once and shall be deemed to have taken effect from the 19th December, 1966." }

def adbPromulgationDate : Date := ⟨1971, 4, 16⟩
def adbDeemedEffectiveDate : Date := ⟨1966, 12, 19⟩

/-- **ADB s. 1(3) retrospective commencement:** promulgated 16 April 1971, deemed effective
19 December 1966 (retrospective by more than four years). -/
theorem adb_retrospective_commencement :
    adbDeemedEffectiveDate.valid = true ∧ adbPromulgationDate.valid = true ∧
    Date.lt adbDeemedEffectiveDate adbPromulgationDate = true ∧
    Date.dayNumber adbPromulgationDate - Date.dayNumber adbDeemedEffectiveDate = 1579 := by
  decide +kernel

def adbFinancialDepositoryText : StatutoryText :=
  { act := "Asian Development Bank Ordinance, 1971 (Ordinance No. IX of 1971)"
    citation := "Sections 3–4"
    pdfFile := adbPdf
    pdfPage := 3
    verbatim := "(3) Any sums received by or on behalf of the Federal Government from the Bank shall be paid into the Federal Consolidated Fund. 4. State Bank to be depository of the Bank. The State Bank of Pakistan shall be the depository of the Pakistan currency holdings and other assets of the Bank located in Pakistan." }

def adbNotesText : StatutoryText :=
  { act := "Asian Development Bank Ordinance, 1971 (Ordinance No. IX of 1971)"
    citation := "Section 3(2)"
    pdfFile := adbPdf
    pdfPage := 2
    verbatim := "(2) The Federal Government may, if it thinks fit so to do, create and issue to the Bank, in such form as it thinks fit, any such non-interest Bearing and non-negotiable notes or other obligations as are provided for by paragraph 3 of Article 6 of the Agreement." }

def adbForceOfLawProvisoText : StatutoryText :=
  { act := "Asian Development Bank Ordinance, 1971 (Ordinance No. IX of 1971)"
    citation := "Section 5(1)–(2)"
    pdfFile := adbPdf
    pdfPage := 3
    verbatim := "5. Certain provisions of the agreement to have force of law.- (1) Notwithstanding anything to the contrary contained in any other law, the provisions of the Agreement set out in the Schedule shall have the force of law in Pakistan; Provided that nothing in Article 56 of the Agreement shall be construed as- (a) entitling the Bank to import into Pakistan goods free of any duty of customs without any restriction on their subsequent sale therein, or (b) conferring on the Bank any exemption from duties or taxes which form part of the price of goods sold or which are in fact no more than charges for services rendered. (2) The Federal Government may, by notification in the official Gazette, amend the Schedule in conformity with any amendments, which may hereafter be duly made and adopted, of the provisions of the Agreement-set out therein." }

/-- ADB ss. 3–6 domestic machinery: FCF, SBP depository, Art. 6(3) non-interest-bearing notes,
Gazette Schedule amendment (`s. 5(2)`), and rule-making (`s. 6`). -/
def adbDomesticMachinery : MdbDomesticMachinery :=
  { fcfPaymentsAndReceipts := true
    sbpDepository := true
    nonInterestBearingNotesClause := true
    gazetteScheduleAmendmentPower := true
    ruleMakingPower := true }

/-- ADB s. 5(1) proviso applied to institutional tax/customs exemption under Art. 56(1). -/
def adbInstitutionalTaxExempt (claim : DomesticTaxClaim) (waivedByBank : Bool) : Bool :=
  !waivedByBank && mdbDomesticS5TaxExempt claim

def adbJudicialImmunityText : StatutoryText :=
  { act := "Asian Development Bank Ordinance, 1971 (Ordinance No. IX of 1971)"
    citation := "Schedule, Chapter VIII, Articles 49–50"
    pdfFile := adbPdf
    pdfPage := 4
    verbatim := "ARTICLE 49 Legal Status The Bank shall possess full juridical personality and, in particular, full capacity : (i) to contract; (ii) to acquire, and dispose of, immovable and movable property; and (iii) to institute legal proceedings. ARTICLE 50 Immunity from Judicial Proceedings 1. The Bank shall enjoy immunity from every form of legal process, except in cases arising, out of or in connection with the exercise of its powers to borrow money, to guarantee obligations, or to buy and sell or underwrite the sale of securities, in which cases actions may be brought against the Bank in a court of competent jurisdiction in the territory of a country in which the Bank has its principal or a branch office, or has appointed an agent for the purpose of accepting service, or notice of process, or has issued or guaranteed securities. 2. Notwithstanding the provisions of paragraph 1 of this Article, no action shall be brought against the Bank by any member, or by any agency or instrumentality of a member, or by any entity or person directly or indirectly acting for or deriving claims from a member or from any agency or instrumentality of a member. | 3. Property and assets of the Bank, shall, wheresoever located and by whomsoever held, be immune from all forms of seizure, attachment or execution, before the delivery of final judgement against the Bank." }

/-- ADB Art. 50(1)–(2) & Art. 57: whether an action against ADB may proceed in a **court of
competent jurisdiction** in the relevant member/country territory (note ADB Art. 50(1) prints `"in
the territory of a country"`, coinciding with a member's territory in domestic Pakistani suits).
Having an office or even an Art. 57 waiver is NOT a substitute for a competent court! Subject to
that threshold, member/agency/derived-claim suits are barred unless waived under Art. 57; private
non-member suits fall outside immunity ONLY for the three enumerated commercial powers (`borrow
money`, `guarantee obligations` — whether connected with raising money/securities or bare — and
`buy/sell/underwrite securities`) AND with a valid venue nexus (or if expressly waived under
Art. 57). -/
def adbActionAllowed (claimant : MdbClaimant) (kind : MdbClaimKind)
    (courtOfCompetentJurisdictionInMemberTerritory : Bool)
    (venue : MdbVenueNexus) (waivedUnderArt57 : Bool) : Bool :=
  if !courtOfCompetentJurisdictionInMemberTerritory then false
  else if waivedUnderArt57 then true
  else
    match claimant with
    | .privateNonMember =>
        match kind with
        | .generalPrivateContractOrTort => false
        | .borrowingOrRaisingMoney
        | .guaranteeConnectedWithRaisingMoneyOrSecurities
        | .bareGuaranteeOfObligationsUnconnectedWithRaisingOrSecurities
        | .securitiesBuySellOrUnderwrite =>
            venue.satisfied
    | _ => false

/-- ADB Art. 50(3) & Art. 57: seizure, attachment, or execution against ADB assets is barred
before final judgment unless waived under Art. 57; post-judgment execution requires an underlying
action allowed against the Bank (or waiver). -/
def adbExecutionAllowed (stage : JudicialStage) (suitAllowed : Bool)
    (waivedExecutionUnderArt57 : Bool) : Bool :=
  if waivedExecutionUnderArt57 then true
  else
    match stage with
    | .preFinalJudgment => false
    | .postFinalJudgment => suitAllowed

/-- **ADB Art. 50(1)–(3) immunity boundaries:**
(1) without a court of competent jurisdiction in member/country territory, NO action proceeds even
    with full venue nexus OR Art. 57 waiver;
(2) a private general contract/tort claim is immune even with competent court and full venue nexus;
(3) all commercial exceptions (borrowing, both connected and bare guarantees, and securities) are
    suable by a private claimant in a competent court with venue nexus, but immune without nexus;
(4) member/agency/derived-claim suits are barred even on borrowing/securities claims with venue;
(5) pre-judgment seizure/attachment/execution is barred even where the suit itself is allowed. -/
theorem adb_judicial_immunity_rules (v : MdbVenueNexus) :
    adbActionAllowed .privateNonMember .borrowingOrRaisingMoney false ⟨true, true, true⟩ true = false ∧
    adbActionAllowed .privateNonMember .generalPrivateContractOrTort true v false = false ∧
    adbActionAllowed .privateNonMember .borrowingOrRaisingMoney true ⟨true, false, false⟩ false = true ∧
    adbActionAllowed .privateNonMember .guaranteeConnectedWithRaisingMoneyOrSecurities true ⟨false, true, false⟩ false = true ∧
    adbActionAllowed .privateNonMember .bareGuaranteeOfObligationsUnconnectedWithRaisingOrSecurities true ⟨false, true, false⟩ false = true ∧
    adbActionAllowed .privateNonMember .securitiesBuySellOrUnderwrite true ⟨false, false, true⟩ false = true ∧
    adbActionAllowed .privateNonMember .borrowingOrRaisingMoney true ⟨false, false, false⟩ false = false ∧
    adbActionAllowed .memberState .borrowingOrRaisingMoney true v false = false ∧
    adbActionAllowed .memberAgencyOrInstrumentality .bareGuaranteeOfObligationsUnconnectedWithRaisingOrSecurities true v false = false ∧
    adbActionAllowed .entityDerivingClaimFromMember .securitiesBuySellOrUnderwrite true v false = false ∧
    adbExecutionAllowed .preFinalJudgment true false = false ∧
    adbExecutionAllowed .postFinalJudgment true false = true := by
  cases v with
  | mk o a s => cases o <;> cases a <;> cases s <;> decide +kernel

def adbAssetsArchivesText : StatutoryText :=
  { act := "Asian Development Bank Ordinance, 1971 (Ordinance No. IX of 1971)"
    citation := "Schedule, Chapter VIII, Articles 51–52"
    pdfFile := adbPdf
    pdfPage := 4
    verbatim := "ARTICLE 51 Immunity of assets Property and assets of the Bank, wheresoever located and by whomsoever held, shall be immune from search, requisition, confiscation, expropriation or any other form of taking or foreclosure by executive or legislative action. ARTICLE 52 Immunity of Archives The archives of the Bank, and, in general, all documents belonging to it, or held by it, shall be inviolable, wherever located." }

def adbPersonnelText : StatutoryText :=
  { act := "Asian Development Bank Ordinance, 1971 (Ordinance No. IX of 1971)"
    citation := "Schedule, Chapter VIII, Articles 54–55"
    pdfFile := adbPdf
    pdfPage := 5
    verbatim := "ARTICLE 54 Privilege for Communications Official communications of the Bank shall be accorded by each member treatment not less favourable than that it accords to the official communications of any other member. ARTICLE 55 Immunities and Privileges of Bank Personnel All Governors, Directors, alternates, officers and employees of the Bank, including experts performing missions for the Bank: (i) shall be immune from legal process with respect to acts performed by them in their official capacity, except when the Bank waives the immunity; (ii) where they are not local citizens or nationals, shall be accorded the same immunities from immigration restrictions, alien registration requirements and national service obligations, and the same facilities as regards exchange, .regulations, as are accorded by members to the representatives, officials and employees of comparable rank of other members; and (iii) shall be granted the same treatment in respect of travelling facilities as is accorded by members to representatives, officials and employees of comparable rank of other members." }

/-- ADB Art. 55(i): covers Governors, Directors, alternates, officers, employees, **and experts
performing missions** (note: President is an officer of the Bank); immune for official acts
unless waived by the Bank. -/
def adbPersonnelOfficialImmunity (_role : MdbPersonnelRole) (officialAct : Bool)
    (waivedByBank : Bool) : Bool :=
  officialAct && !waivedByBank

/-- ADB Art. 55(ii): immigration / alien-registration / national-service / exchange privileges
apply only to non-local citizens/nationals (unless waived). -/
def adbPersonnelImmigrationPrivilege (isLocalCitizenOrNational : Bool) (waived : Bool) : Bool :=
  !isLocalCitizenOrNational && !waived

/-- **ADB Art. 55 & Art. 57 personnel immunity rules:** every enumerated category (including
experts performing missions) is immune for official acts until waived by the Bank, is never
immune for non-official acts, and receives immigration/exchange privileges only when non-local. -/
theorem adb_personnel_and_waiver_rules (r : MdbPersonnelRole) :
    adbPersonnelOfficialImmunity r true false = true ∧
    adbPersonnelOfficialImmunity r true true = false ∧
    adbPersonnelOfficialImmunity r false false = false ∧
    adbPersonnelImmigrationPrivilege false false = true ∧
    adbPersonnelImmigrationPrivilege true false = false := by
  cases r <;> decide +kernel

def adbTaxationText : StatutoryText :=
  { act := "Asian Development Bank Ordinance, 1971 (Ordinance No. IX of 1971)"
    citation := "Schedule, Chapter VIII, Article 56(1)–(2)"
    pdfFile := adbPdf
    pdfPage := 5
    verbatim := "ARTICLE 56 Exemption from Taxation 1. The Bank, its assets, property, income and its operations and transactions, shall be exempt from all taxation and from all customs duties. The Bank shall also be exempt from any obligation for the payment, withholding or collection of any tax or duty. 2. No tax shall be levied on or in respect of salaries and emoluments paid by the Bank to Directors, alternates, officers or employees of the Bank, including experts performing missions for the Bank, except where a member deposits with its instrument of ratification or acceptance a declaration, that such member retains for itself and its political sub-divisions the right to tax salaries and emoluments paid by the Bank to citizens or nationals of such member." }

/-- ADB Art. 56(2): salary/emolument tax exemption covers Directors, alternates, officers,
employees, and **experts performing missions** (Governors are not listed in Art. 56(2)); local
citizens/nationals ARE exempt **unless** the member deposited a ratification/acceptance opt-out
declaration (or the Bank waives under Art. 57). -/
def adbSalaryTaxExempt (role : MdbPersonnelRole) (isLocalNational : Bool)
    (memberDepositedTaxDeclaration : Bool) (waivedByBank : Bool) : Bool :=
  if waivedByBank then false
  else
    match role with
    | .governor => false
    | .president | .directorOrExecutiveDirector | .alternate
    | .officerOrEmployee | .expertPerformingMission =>
        !(isLocalNational && memberDepositedTaxDeclaration)

def adbSecuritiesTaxText : StatutoryText :=
  { act := "Asian Development Bank Ordinance, 1971 (Ordinance No. IX of 1971)"
    citation := "Schedule, Chapter VIII, Article 56(3)–(4) & Article 57"
    pdfFile := adbPdf
    pdfPage := 6
    verbatim := "3. No tax of any kind shall be levied on any obligation or security issued by the Bank, including any dividend or interest thereon, by whomsoever held : (i) which discriminates against such obligation .or security solely because it is issued by the Bank; or (ii) if the sole jurisdictional basis for such taxation is the place or currency in which it is issued, made payable or paid, or the location of any office or place of business maintained by the Bank. 4. No tax of any kind shall be levied on any obligation or security guaranteed by the Bank, including any dividend or interest thereon, by whomsoever held : (i) which discriminates against such obligation or security solely because it is guaranteed by the Bank; or (ii) if the sole jurisdictional basis for such taxation is the location of any office or place of business maintained by the Bank. | ARTICLE 57 Waiver of Immunities, Exemptions and Privileges The Bank at its discretion may waive any of the privileges, immunities and exemptions conferred under this Chapter in any case or instance, in such manner and upon such conditions as it may determine to be appropriate in the best interests of the Bank." }

/-- ADB Art. 56(3)–(4): whether a tax on an ADB-issued (`isIssued = true`) or ADB-guaranteed
(`isIssued = false`) obligation or security (itself, or dividend/interest thereon) is **prohibited**.
Notice both the issued-vs.-guaranteed place/currency asymmetry AND the **`"solely"`** comparator
in clause `(i)` (discrimination not solely because of Bank issuance/guarantee is NOT barred). -/
def adbSecurityTaxProhibited (isIssued : Bool) (_yield : SecurityYieldKind)
    (basis : SecurityTaxBasis) (waivedByBank : Bool) : Bool :=
  if waivedByBank then false
  else
    match basis with
    | .discriminatesSolelyBecauseIssuedOrGuaranteedByBank => true
    | .discriminatesNotSolelyBecauseOfBank => false
    | .soleBasisBankOfficeLocation => true
    | .soleBasisPlaceOrCurrencyOfIssueOrPayment => isIssued
    | .generalNonDiscriminatoryResidenceOrIncome => false

/-- **ADB Art. 56(2)–(4) & s. 5(1) proviso verification:**
(1) experts performing missions are salary-tax exempt (and local experts remain exempt unless
    Pakistan deposited a ratification declaration);
(2) issued vs. guaranteed security asymmetry: sole jurisdictional basis of place/currency of issue
    or payment is prohibited on issued obligations/securities (`true`) but permitted on guaranteed
    ones (`false`), and clause `(i)` applies ONLY where discrimination is *solely* because of Bank
    issuance/guarantee;
(3) s. 5(1) domestic proviso denies duty-free resale, price-embedded taxes, and service charges. -/
theorem adb_taxation_and_proviso_rules :
    adbSalaryTaxExempt .expertPerformingMission true false false = true ∧
    adbSalaryTaxExempt .expertPerformingMission true true false = false ∧
    adbSalaryTaxExempt .expertPerformingMission false true false = true ∧
    adbSecurityTaxProhibited true .debtObligationItselfOrInterest .soleBasisPlaceOrCurrencyOfIssueOrPayment false = true ∧
    adbSecurityTaxProhibited false .debtObligationItselfOrInterest .soleBasisPlaceOrCurrencyOfIssueOrPayment false = false ∧
    adbSecurityTaxProhibited true .securityItself .discriminatesSolelyBecauseIssuedOrGuaranteedByBank false = true ∧
    adbSecurityTaxProhibited true .securityItself .discriminatesNotSolelyBecauseOfBank false = false ∧
    adbInstitutionalTaxExempt .generalInstitutionalTaxOrCustoms false = true ∧
    adbInstitutionalTaxExempt .unrestrictedResaleOfDutyFreeImports false = false ∧
    adbInstitutionalTaxExempt .taxPartOfGoodsPrice false = false ∧
    adbInstitutionalTaxExempt .chargeForServicesRendered false = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. International Development Association Ordinance, 1960 (Ordinance No. XX of 1960) -/

def idaCommencementFinancialText : StatutoryText :=
  { act := "International Development Association Ordinance, 1960 (Ordinance No. XX of 1960)"
    citation := "Preamble, Section 1 & Section 3(1)–(2)"
    pdfFile := idaPdf
    pdfPage := 2
    verbatim := "THE INTERNATIONAL DEVELOPMENT ASSOCIATION ORDINANCE, 1960 | ORIDNANCE NO. XX | 2nd June, 1960 | 1. Short title, extent and commencement.___ (1) This Ordinance may be called the International Development Association Ordinance, 1960. (2) It extends to the whole of Pakistan. (3) It shall come into force on such date as the Federal Government may, by notification in the official Gazette, appoint. | 3. Financial provisions.___ (1) There shall be paid out of the Federal Consolidated Fund all such sums as may be required for the purpose of making payments on behalf of the Government of Pakistan under section 2 (a) of Article II and section 1 (a) of Article III of the Agreement. (2) Any sums received by the Government of Pakistan from the Association in pursuance of the Agreement shall be paid into the Federal Consolidated Fund." }

def idaNotesDepositoryProvisoText : StatutoryText :=
  { act := "International Development Association Ordinance, 1960 (Ordinance No. XX of 1960)"
    citation := "Sections 3(3), 4 & 5"
    pdfFile := idaPdf
    pdfPage := 3
    verbatim := "(3) The Federal Government may, if it thinks fit so to do, create and issue to the International Development Association, in such form as it thinks fit, any such non-interest bearing and non-negotiable notes or other obligations as are provided for by paragraph (e) of section 2 of Article II of the Agreement. 4. State Bank to be depository for this Association.- The State Bank of Pakistan shall be the depository of the Pakistan currency holdings or other assets of the Association. 5. Certain provisions of Agreement to have force of law.- Notwithstanding anything to the contrary contained in any other law, the provisions of Article VIII of the Agreement set out in the Schedule shall have the force of law in Pakistan : Provided that nothing in section 9 thereof shall be construed as___ (a) entitling the Association to import into Pakistan goods free of any duty of customs without any restriction on their subsequent sale therein, or (b) conferring on the Association any exemption from duties or taxes which form part of the price of goods sold or which are in fact no more than charges for services rendered." }

/-- IDA ss. 3–5 domestic machinery: FCF, SBP depository, Art. II s. 2(e) non-interest-bearing
notes (added by Ord. XLIX of 1960), but **NO Gazette Schedule-amendment power and NO rule-making
section** in the 1960 Ordinance. -/
def idaDomesticMachinery : MdbDomesticMachinery :=
  { fcfPaymentsAndReceipts := true
    sbpDepository := true
    nonInterestBearingNotesClause := true
    gazetteScheduleAmendmentPower := false
    ruleMakingPower := false }

def idaJudicialProcessText : StatutoryText :=
  { act := "International Development Association Ordinance, 1960 (Ordinance No. XX of 1960)"
    citation := "Schedule, Article VIII, Sections 3–7"
    pdfFile := idaPdf
    pdfPage := 4
    verbatim := "SECTION 3.___ Position of the Association with regard to Judicial Process. Actions may be brought against the Association only in a court of competent jurisdiction in the territories of a member in which the Association has an office, has appointed an agent for the purpose of accepting service or notice of process, or has issued or guaranteed securities. No actions shall, however, be brought by members or persons acting for or deriving claims for members. The property and assets of the Association shall, wheresoever located and by whomsoever held, be immune from all forms of seizure, attachment or execution before the delivery of final judgment against the Association. SECTION 4.___ Immunity of Assets from Seizure Property and assets of the Association, wherever located and by whomsoever held, shall be immune from search, requisition, confiscation, expropriation or any other form of seizure by executive or legislative action. SECTION 5.___ Immunity of Archives The archives of the Association shall be inviolable. | SECTION 7.___ Privileges for Communications The Official Communications of the Association shall be accorded by each member the same treatment that it accords to the official Communications of other members." }

/-- IDA Art. VIII s. 3: unlike ADB and IsDB, IDA enjoys **no general subject-matter immunity**
from non-member suits! Any private non-member action may be brought against IDA **only in a court
of competent jurisdiction in the territories of a member** satisfying the venue nexus (`office`,
`service agent`, or `issued/guaranteed securities`), regardless of `MdbClaimKind`. Having an office
alone is NOT a substitute for a competent court in a member's territory! Member / member-agency /
derived-claim actions remain strictly barred. (Note: IDA Schedule Art. VIII has NO general
institutional waiver section.) -/
def idaActionAllowed (claimant : MdbClaimant) (_kind : MdbClaimKind)
    (courtOfCompetentJurisdictionInMemberTerritory : Bool)
    (venue : MdbVenueNexus) : Bool :=
  if !courtOfCompetentJurisdictionInMemberTerritory then false
  else
    match claimant with
    | .privateNonMember => venue.satisfied
    | _ => false

/-- IDA Art. VIII s. 3: assets are immune from all forms of seizure, attachment, or execution
before delivery of final judgment; after final judgment, execution is allowed when the action
itself was permitted under s. 3. -/
def idaExecutionAllowed (stage : JudicialStage) (suitAllowed : Bool) : Bool :=
  match stage with
  | .preFinalJudgment => false
  | .postFinalJudgment => suitAllowed

def idaPersonnelText : StatutoryText :=
  { act := "International Development Association Ordinance, 1960 (Ordinance No. XX of 1960)"
    citation := "Schedule, Article VIII, Section 8"
    pdfFile := idaPdf
    pdfPage := 4
    verbatim := "SECTION 8.___ Immunities and Privileges of Officers and Employees. All Governors, Executive Directors, Alternates, Officers and employees of the Association: (i) shall be immune from legal process with respect to acts performed by them in their official capacity except when Association waives this immunity ; (ii) not being local national, shall be accorded the same immunities from immigration restrictions, alien registration requirements and national service obligations and the same facilities as regards exchange restriction as are accorded by members to the representatives, official, and employees of comparable rank of other members; (iii) shall be granted the same treatment in respect of travelling facilities as is accorded by members to representatives, officials and employees of comparable rank of other members." }

/-- IDA Art. VIII s. 8(i): official-act legal-process immunity covers Governors, Executive
Directors, Alternates, Officers, and employees (including President as Officer), but does **not**
list `experts performing missions`. Waivable by the Association under s. 8(i). -/
def idaPersonnelOfficialImmunity (role : MdbPersonnelRole) (officialAct : Bool)
    (waivedByAssociation : Bool) : Bool :=
  match role with
  | .expertPerformingMission => false
  | _ => officialAct && !waivedByAssociation

def idaTaxationText : StatutoryText :=
  { act := "International Development Association Ordinance, 1960 (Ordinance No. XX of 1960)"
    citation := "Schedule, Article VIII, Sections 9–10"
    pdfFile := idaPdf
    pdfPage := 5
    verbatim := "(a) The Association, its assets, property, income and its operations and transactions authorized by this Agreement, shall be immune from all taxation and from all customs duties. The Association shall also be immune from liability for the collection or payment of any tax or duty. (b) No tax shall be levied on or in respect of salaries and emoluments paid by the Association to Executive Directors, Alternates, officials or employees of the Association who are not local citizens, local subjects, or other local national. (c) No taxation of any kind shall be levied on any obligation or security issued by the Association (including any dividend or interest thereon) by whomsoever held: (i) which discriminates against such obligation or security solely because it is issued by the Association; or (ii) if the sole jurisdictional basis for such taxation is the place or currency in which it is issued, made payable or paid, or the location of any office or place of business maintained by the Association. (d) No taxation of any kind shall be levied on any obligation or security guaranteed by the Association (including any dividend or interest thereon by whomsoever held: (i) which discriminates against such obligation or security solely because it is guaranteed by the Association; or (ii) if the sole jurisdictional basis for such taxation is the location of any office or place of business maintained by the Association. SECTION 10.___ Application of Article Each member shall take such action as is necessary in its own territories for the purpose of making effective in terms of its own law the principles set forth in this Article and shall inform the Association of the detailed action which it has taken." }

/-- IDA Art. VIII s. 9(b): **automatic local-national exclusion** (no opt-out declaration
required!). Only non-local Executive Directors, Alternates, officials, or employees are tax-exempt
on IDA salaries; Governors and experts on mission are not listed. -/
def idaSalaryTaxExempt (role : MdbPersonnelRole) (isLocalNational : Bool) : Bool :=
  if isLocalNational then false
  else
    match role with
    | .governor | .expertPerformingMission => false
    | .president | .directorOrExecutiveDirector | .alternate | .officerOrEmployee => true

/-- IDA Art. VIII s. 9(c)–(d): obligation/security (itself, dividend, or interest) taxation bar
with the same issued-vs.-guaranteed asymmetry and `"solely"` clause `(i)` comparator as ADB
Art. 56(3)–(4). -/
def idaSecurityTaxProhibited (isIssued : Bool) (_yield : SecurityYieldKind)
    (basis : SecurityTaxBasis) : Bool :=
  match basis with
  | .discriminatesSolelyBecauseIssuedOrGuaranteedByBank => true
  | .discriminatesNotSolelyBecauseOfBank => false
  | .soleBasisBankOfficeLocation => true
  | .soleBasisPlaceOrCurrencyOfIssueOrPayment => isIssued
  | .generalNonDiscriminatoryResidenceOrIncome => false

/-- **IDA Art. VIII ss. 3, 8, 9 verification:**
(1) a private claimant can sue IDA even on a general contract/tort claim ONLY in a court of
    competent jurisdiction in a member's territory with venue nexus (office alone without a
    competent member-territory court fails!), while member/derived-claim suits and pre-judgment
    seizures are barred;
(2) experts performing missions are outside s. 8(i) and s. 9(b);
(3) local-national officials/employees are automatically taxable on salaries under s. 9(b);
(4) issued vs. guaranteed security asymmetry and `"solely"` comparator hold for security itself,
    dividend, and interest alike. -/
theorem ida_immunities_and_taxation_rules (k : MdbClaimKind) :
    idaActionAllowed .privateNonMember k true ⟨true, false, false⟩ = true ∧
    idaActionAllowed .privateNonMember k false ⟨true, true, true⟩ = false ∧
    idaActionAllowed .privateNonMember k true ⟨false, false, false⟩ = false ∧
    idaActionAllowed .memberState k true ⟨true, true, true⟩ = false ∧
    idaExecutionAllowed .preFinalJudgment true = false ∧
    idaPersonnelOfficialImmunity .expertPerformingMission true false = false ∧
    idaSalaryTaxExempt .officerOrEmployee true = false ∧
    idaSalaryTaxExempt .officerOrEmployee false = true ∧
    idaSecurityTaxProhibited true .securityInterest .soleBasisPlaceOrCurrencyOfIssueOrPayment = true ∧
    idaSecurityTaxProhibited false .securityInterest .soleBasisPlaceOrCurrencyOfIssueOrPayment = false ∧
    idaSecurityTaxProhibited true .securityItself .discriminatesNotSolelyBecauseOfBank = false := by
  cases k <;> decide +kernel

/-! ## 3. Islamic Development Bank Ordinance, 1978 (PDF: Ordinance No. VI of 1978) & Cross-Treaty Comparison -/

def isdbCommencementFinancialText : StatutoryText :=
  { act := "Islamic Development Bank Ordinance, 1978 (PDF: Ordinance No. VI of 1978)"
    citation := "Preamble, Section 1 & Section 3(1)"
    pdfFile := isdbPdf
    pdfPage := 2
    verbatim := "THE ISLAMIC DEVELOPMENT BANK ORDINANCE, 1978. | ORDINANCE NO. VI | 22nd February, 1978 | 1. Short title, extent and commencement.-(1) This Ordinance may be called the Islamic Development Bank Ordinance, 1978. (2) It extends to the whole of Pakistan. (3) It shall come into force at once and shall be deemed to have taken effect on the twenty-third day of April, 1975. | 3. Financial provisions.___ (1) There shall be paid out of the Federal Consolidated Fund all such sums as may, from time to time, be required for the purpose of paying- (a) the subscription payable by the Federal Government to the Bank under paragraphs 1, 2, 3, 4 and 5 of Article 5; and (b) any other sums payable by the Federal Government to the Bank under the Agreement." }

def isdbPromulgationDate : Date := ⟨1978, 2, 22⟩
def isdbDeemedEffectiveDate : Date := ⟨1975, 4, 23⟩

/-- **IsDB s. 1(3) retrospective commencement:** promulgated 22 February 1978, deemed effective
23 April 1975 (`1036` days retrospective, including leap year 1976). Note PDF prints
`ORDINANCE NO. VI OF 1978` (not `XXII of 1978`). -/
theorem isdb_retrospective_commencement :
    isdbDeemedEffectiveDate.valid = true ∧ isdbPromulgationDate.valid = true ∧
    Date.lt isdbDeemedEffectiveDate isdbPromulgationDate = true ∧
    Date.dayNumber isdbPromulgationDate - Date.dayNumber isdbDeemedEffectiveDate = 1036 := by
  decide +kernel

def isdbForceOfLawProvisoText : StatutoryText :=
  { act := "Islamic Development Bank Ordinance, 1978 (PDF: Ordinance No. VI of 1978)"
    citation := "Sections 4–5"
    pdfFile := isdbPdf
    pdfPage := 3
    verbatim := "4. State Bank to be depository of the Bank. The State Bank of Pakistan shall be the depository of the Pakistan currency holdings and other assets of the Bank located in Pakistan. 5. Certain provisions of the Agreement to have force of law.___ (1) Notwithstanding anything to the contrary contained in any other law, the provisions of the Agreement set out in the Schedule shall have the force of law in Pakistan: Provided that nothing in Article 59 of the Agreement shall be construed as- (a) entitling the Bank to import into Pakistan goods free of any duty of customs without any restriction on their sub-sequent sale therein, or (b) conferring on the Bank an exemption from duties or taxes which form part of the prices of goods sold or which are in fact no more than charges for services rendered. (2) The Federal Government may, by notification in the official Gazette, amend the Schedule in conformity with any amendments, which may hereafter be duly made and adopted, of the provisions of the Agreement set out therein." }

/-- IsDB ss. 3–6 domestic machinery: FCF, SBP depository, Gazette Schedule amendment (`s. 5(2)`),
and rule-making (`s. 6`), but **NO non-interest-bearing promissory-notes sub-section** in `s. 3`. -/
def isdbDomesticMachinery : MdbDomesticMachinery :=
  { fcfPaymentsAndReceipts := true
    sbpDepository := true
    nonInterestBearingNotesClause := false
    gazetteScheduleAmendmentPower := true
    ruleMakingPower := true }

def isdbJudicialImmunityText : StatutoryText :=
  { act := "Islamic Development Bank Ordinance, 1978 (PDF: Ordinance No. VI of 1978)"
    citation := "Schedule, Chapter VII, Articles 52–54 & 56"
    pdfFile := isdbPdf
    pdfPage := 4
    verbatim := "ARTICLE 52 Immunity from Judicial Proceedings 1. The Bank shall enjoy immunity from every legal process except in cases arising out of or in connection with the exercise of its powers to raise money, or to buy and sell or under write the sale of securities, in which cases actions may be brought against the Bank in a court of competent jurisdiction in the territory of a country in which the Bank has its principal or a branch office, or has appointed, an agent for the purpose of accepting service or notice of process, or has issued or guaranteed securities. 2. Notwithstanding the provisions of paragraph 1 of this Article, no action shall be brought against the Bank by any member, or by any agency or instrumentality of a member, or by an entity or person directly or indirectly acting for or deriving claims from a member. | 3. Property and assets of the Bank shall, whosesoever located and by whomsoever held, be immune from all forms of seizure, attachment or execution before the delivery of final judgment against the Bank. ARTICLE 53 Immunity of Assets Property and assets of the Bank, whosesoever located and by whomsoever held, shall be immune from search, requisition, confiscation, expropriation or any other form of taking or foreclosure by administrative or legislative action. ARTICLE 54 Immunity of Archives The archives of the Bank and, in general, all documents belonging to it, or held by it, shall be inviolable wherever located. ARTICLE 56 Freedom of Assets from Restrictions To the extent necessary to carry out the purpose and functions of the Bank effectively, and subject to the provisions of this Agreement, all property and assets of the Bank shall be free from restriction, regulations, controls and moratoria of any nature." }

/-- IsDB Ch. VII Art. 52(1)–(2) & Art. 61: requires a **court of competent jurisdiction** in the
relevant member/country territory (note Art. 52(1) prints `"in the territory of a country"` —
office/waiver are NOT substitutes for a competent court!). Subject to that prerequisite, IsDB
enjoys general judicial immunity with a **narrower two-ground** commercial exception (`arising out
of or in connection with the exercise of its powers to raise money, or to buy and sell or
underwrite the sale of securities`) — critically **omitting standalone `"to guarantee obligations"`**
from the exception clause. Thus a guarantee claim **connected with** IsDB's raising money or
securities IS within Art. 52(1)'s exception (harmonizing with the venue clause's reference to
`"guaranteed securities"`), whereas a **bare guarantee** unconnected with raising money/securities
remains immune unless waived under Art. 61! Member / agency / derived-claim actions remain barred
unless waived under Art. 61. -/
def isdbActionAllowed (claimant : MdbClaimant) (kind : MdbClaimKind)
    (courtOfCompetentJurisdictionInMemberTerritory : Bool)
    (venue : MdbVenueNexus) (waivedUnderArt61 : Bool) : Bool :=
  if !courtOfCompetentJurisdictionInMemberTerritory then false
  else if waivedUnderArt61 then true
  else
    match claimant with
    | .privateNonMember =>
        match kind with
        | .borrowingOrRaisingMoney
        | .guaranteeConnectedWithRaisingMoneyOrSecurities
        | .securitiesBuySellOrUnderwrite => venue.satisfied
        | .bareGuaranteeOfObligationsUnconnectedWithRaisingOrSecurities
        | .generalPrivateContractOrTort => false
    | _ => false

/-- IsDB Art. 52(3) & Art. 61: pre-judgment seizure, attachment, or execution is barred unless
waived under Art. 61. -/
def isdbExecutionAllowed (stage : JudicialStage) (suitAllowed : Bool)
    (waivedExecutionUnderArt61 : Bool) : Bool :=
  if waivedExecutionUnderArt61 then true
  else
    match stage with
    | .preFinalJudgment => false
    | .postFinalJudgment => suitAllowed

def isdbPersonnelTaxText : StatutoryText :=
  { act := "Islamic Development Bank Ordinance, 1978 (PDF: Ordinance No. VI of 1978)"
    citation := "Schedule, Chapter VII, Articles 57, 58 & 59(1)–(4)(i)"
    pdfFile := isdbPdf
    pdfPage := 5
    verbatim := "The official communications of the Bank shall be accorded by each member treatment which is not less favourable than that accorded by it to any other international organisation. ARTICLE 58 Immunities and Privileges of Bank Personnel All Governors, Alternates, Executive Directors, the President, officers and employees of the Bank- (i) shall be immune from legal process with respect to acts performed by them in their official capacity; (ii) where they arc not local citizens or nationals, shall be accorded the same immunities from immigration restrictions, alien registration requirements and national service obligations, and the same facilities as regards exchange regulations, as are accorded by members to the representatives, officials and employees of comparable rank of other members; and (iii) shall be granted the same treatment in respect of travelling facilities as accorded by members to representatives, officials and employees of comparable rank of other members. ARTICLE 59 Exemption from Taxation 1. The Bank, its assets, properly, income and its operations and transactions shall be exempt from all taxation and from all customs duties. The Bank shall be also exempt from any obligation for the payment, withholding or collection of any tax or duty. 2. No tax shall be levied on or in respect of salaries and emoluments paid by the Bank to the President, the Executive Directors, officers or employees of the Bank. 3. No tax shall be levied on any security issued by the Bank, including any dividend thereon, by whomsoever held- (i) which discriminates against such security solely because it is issued by the Bank; or (ii) if the sole jurisdictional basis for such taxation is the place or currency in which it is issued, made payable or paid, or the location of any office or place of business maintained by the Bank. 4. No tax of any kind shall be levied on any security guaranteed by the Bank, including any dividend thereon, by whomsoever held- (i) which discriminates against such security solely because it is guaranteed by the Bank; or" }

def isdbSecGuaranteeWaiverText : StatutoryText :=
  { act := "Islamic Development Bank Ordinance, 1978 (PDF: Ordinance No. VI of 1978)"
    citation := "Schedule, Chapter VII, Article 59(4) & Article 61"
    pdfFile := isdbPdf
    pdfPage := 6
    verbatim := "(ii) if the sole jurisdictional basis for such taxation is the location and of any office or place of business maintained by the Bank. ARTICLE 61 Waiver of Immunities, Exemptions and Privileges The Bank, at its discretion, may waive any of the privileges, immunities and exemptions conferred under this Chapter in any case or instance, in such manner and upon such conditions as it may determine to be appropriate in its best interest." }

/-- IsDB Art. 58(i) & Art. 61: official-act immunity covers Governors, Alternates, Executive
Directors, President, officers and employees (NO `experts performing missions`); waivable via
general Art. 61. -/
def isdbPersonnelOfficialImmunity (role : MdbPersonnelRole) (officialAct : Bool)
    (waivedUnderArt61 : Bool) : Bool :=
  match role with
  | .expertPerformingMission => false
  | _ => officialAct && !waivedUnderArt61

/-- IsDB Art. 59(2) & Art. 61: **unconditional** salary tax exemption for President, Executive
Directors, officers, or employees — NO local-national exclusion AND NO member opt-out declaration
(local citizens are exempt unless IsDB waives under Art. 61). Governors, Alternates, and experts
are not enumerated in Art. 59(2). -/
def isdbSalaryTaxExempt (role : MdbPersonnelRole) (_isLocalNational : Bool)
    (waivedUnderArt61 : Bool) : Bool :=
  if waivedUnderArt61 then false
  else
    match role with
    | .president | .directorOrExecutiveDirector | .officerOrEmployee => true
    | .governor | .alternate | .expertPerformingMission => false

/-- IsDB Art. 59(3)–(4) & Art. 61 (explicit textual reading): separates taxes on the **`security`
itself** and on **`any dividend thereon`** (both expressly protected under `"any security ...
including any dividend thereon"`) from taxes on **`interest`** or non-security **`debt obligations`**
(both textually omitted from Art. 59(3)–(4) in conformity with Islamic finance principles, unlike
ADB Art. 56(3)–(4) and IDA Art. VIII s. 9(c)–(d)). Preserves both the issued-vs.-guaranteed
place/currency asymmetry and the `"solely"` clause `(i)` comparator. -/
def isdbSecurityTaxProhibited (isIssued : Bool) (yield : SecurityYieldKind)
    (basis : SecurityTaxBasis) (waivedUnderArt61 : Bool) : Bool :=
  if waivedUnderArt61 then false
  else
    match yield with
    | .securityItself | .securityDividend =>
        match basis with
        | .discriminatesSolelyBecauseIssuedOrGuaranteedByBank => true
        | .discriminatesNotSolelyBecauseOfBank => false
        | .soleBasisBankOfficeLocation => true
        | .soleBasisPlaceOrCurrencyOfIssueOrPayment => isIssued
        | .generalNonDiscriminatoryResidenceOrIncome => false
    | .securityInterest | .debtObligationItselfOrInterest => false

/-- **IsDB Ch. VII Arts. 52, 58, 59 & 61 verification:**
(1) `Art. 52(1)` requires a competent court (even with waiver!), allows raising-money, securities,
    and guarantees connected with raising money/securities, while keeping bare guarantees immune
    unless waived under `Art. 61`;
(2) `Art. 58` omits experts performing missions;
(3) `Art. 59(2)` grants unconditional local-national salary exemption for President, Executive
    Directors, officers, and employees (unless waived under `Art. 61`);
(4) `Art. 59(3)–(4)` protects taxes on the security itself and security dividends (with the
    issued-vs.-guaranteed asymmetry and `"solely"` comparator) while omitting `"interest"` and
    non-security `"obligation"`. -/
theorem isdb_immunities_taxation_and_waiver_rules :
    isdbActionAllowed .privateNonMember .borrowingOrRaisingMoney false ⟨true, true, true⟩ true = false ∧
    isdbActionAllowed .privateNonMember .borrowingOrRaisingMoney true ⟨true, false, false⟩ false = true ∧
    isdbActionAllowed .privateNonMember .guaranteeConnectedWithRaisingMoneyOrSecurities true ⟨true, false, false⟩ false = true ∧
    isdbActionAllowed .privateNonMember .bareGuaranteeOfObligationsUnconnectedWithRaisingOrSecurities true ⟨true, true, true⟩ false = false ∧
    isdbActionAllowed .privateNonMember .bareGuaranteeOfObligationsUnconnectedWithRaisingOrSecurities true ⟨false, false, false⟩ true = true ∧
    isdbPersonnelOfficialImmunity .president true false = true ∧
    isdbPersonnelOfficialImmunity .expertPerformingMission true false = false ∧
    isdbSalaryTaxExempt .president true false = true ∧
    isdbSalaryTaxExempt .governor false false = false ∧
    isdbSalaryTaxExempt .officerOrEmployee true true = false ∧
    isdbSecurityTaxProhibited true .securityItself .discriminatesSolelyBecauseIssuedOrGuaranteedByBank false = true ∧
    isdbSecurityTaxProhibited true .securityItself .discriminatesNotSolelyBecauseOfBank false = false ∧
    isdbSecurityTaxProhibited true .securityDividend .soleBasisPlaceOrCurrencyOfIssueOrPayment false = true ∧
    isdbSecurityTaxProhibited false .securityDividend .soleBasisPlaceOrCurrencyOfIssueOrPayment false = false ∧
    isdbSecurityTaxProhibited true .securityInterest .discriminatesSolelyBecauseIssuedOrGuaranteedByBank false = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3.1 Cross-Treaty Comparison: ADB (1971) vs. IDA (1960) vs. IsDB (1978) -/

/-- Multilateral bank selector for direct cross-treaty comparisons. -/
inductive MultilateralBank where
  | adb
  | ida
  | isdb
  deriving DecidableEq, Repr

/-- Whether the scheduled treaty chapter prints a **general institutional waiver** clause. -/
def mdbHasGeneralWaiver : MultilateralBank → Bool
  | .adb => true    -- Ch. VIII, Art. 57
  | .ida => false   -- Art. VIII has ONLY personnel s. 8(i) waiver
  | .isdb => true   -- Ch. VII, Art. 61

/-- Whether the scheduled personnel immunity & salary-tax clauses explicitly cover **experts
performing missions**. -/
def mdbCoversExpertsOnMission : MultilateralBank → Bool
  | .adb => true    -- Arts. 55, 56(2)
  | .ida => false   -- Art. VIII ss. 8, 9(b)
  | .isdb => false  -- Arts. 58, 59(2)

/-- Non-judicial state taking wording in the Asset Immunity article: ADB Art. 51 and IDA Art. VIII
s. 4 specify `"executive or legislative action"`, whereas IsDB Art. 53 specifies `"administrative
or legislative action"`. -/
def mdbAssetImmunityTextMatches (bank : MultilateralBank) (act : StateTakingAction) : Bool :=
  match bank, act with
  | .adb, .executiveAction => true
  | .adb, .legislativeAction => true
  | .ida, .executiveAction => true
  | .ida, .legislativeAction => true
  | .isdb, .administrativeAction => true
  | .isdb, .legislativeAction => true
  | _, _ => false

/-- Comparator used in the Official Communications article: `"other members"` (ADB Art. 54,
IDA Art. VIII s. 7) vs. `"any other international organisation"` (IsDB Art. 57). -/
inductive CommComparator where
  | otherMembers
  | otherInternationalOrganisations
  deriving DecidableEq, Repr

def mdbCommComparator : MultilateralBank → CommComparator
  | .adb => .otherMembers
  | .ida => .otherMembers
  | .isdb => .otherInternationalOrganisations

/-- **Cross-Treaty Theorem 1 (Strictness Hierarchy of Judicial Immunity: IsDB > ADB > IDA):**
Across ALL claimants, claim kinds, competent-court flags, and venue nexuses (unwaived):
1. Every action allowed against **IsDB** is also allowed against **ADB**, and every action allowed
   against **ADB** is also allowed against **IDA** (strict inclusion `IsDB ⊂ ADB ⊂ IDA`);
2. Without a competent court in member/country territory (`comp = false`), ALL THREE reject suits
   even with an office nexus (and even with Art. 57 / Art. 61 waiver!);
3. On a private **general contract/tort** claim (competent court + nexus), ONLY **IDA** is suable
   (`ADB` and `IsDB` immune);
4. On a private **guarantee connected with raising money/securities**, ALL THREE are suable; on a
   **bare guarantee unconnected with raising money/securities**, **IDA** and **ADB** are suable
   while **IsDB** is immune (Art. 52(1) omits standalone `"to guarantee obligations"`);
5. Member-state / agency / derived-claim suits and **pre-judgment** seizure/attachment/execution
   are uniformly barred across ALL THREE banks. -/
theorem mdb_judicial_immunity_hierarchy (c : MdbClaimant) (k : MdbClaimKind)
    (comp : Bool) (v : MdbVenueNexus) :
    (isdbActionAllowed c k comp v false = true → adbActionAllowed c k comp v false = true) ∧
    (adbActionAllowed c k comp v false = true → idaActionAllowed c k comp v = true) ∧
    (idaActionAllowed .privateNonMember .borrowingOrRaisingMoney false ⟨true, true, true⟩ = false ∧
     adbActionAllowed .privateNonMember .borrowingOrRaisingMoney false ⟨true, true, true⟩ true = false ∧
     isdbActionAllowed .privateNonMember .borrowingOrRaisingMoney false ⟨true, true, true⟩ true = false) ∧
    (idaActionAllowed .privateNonMember .generalPrivateContractOrTort true ⟨true, false, false⟩ = true ∧
     adbActionAllowed .privateNonMember .generalPrivateContractOrTort true ⟨true, false, false⟩ false = false ∧
     isdbActionAllowed .privateNonMember .generalPrivateContractOrTort true ⟨true, false, false⟩ false = false) ∧
    (idaActionAllowed .privateNonMember .guaranteeConnectedWithRaisingMoneyOrSecurities true ⟨true, false, false⟩ = true ∧
     adbActionAllowed .privateNonMember .guaranteeConnectedWithRaisingMoneyOrSecurities true ⟨true, false, false⟩ false = true ∧
     isdbActionAllowed .privateNonMember .guaranteeConnectedWithRaisingMoneyOrSecurities true ⟨true, false, false⟩ false = true) ∧
    (idaActionAllowed .privateNonMember .bareGuaranteeOfObligationsUnconnectedWithRaisingOrSecurities true ⟨true, false, false⟩ = true ∧
     adbActionAllowed .privateNonMember .bareGuaranteeOfObligationsUnconnectedWithRaisingOrSecurities true ⟨true, false, false⟩ false = true ∧
     isdbActionAllowed .privateNonMember .bareGuaranteeOfObligationsUnconnectedWithRaisingOrSecurities true ⟨true, false, false⟩ false = false) ∧
    (idaActionAllowed .memberState k comp v = false ∧
     adbActionAllowed .memberState k comp v false = false ∧
     isdbActionAllowed .memberState k comp v false = false) ∧
    (idaExecutionAllowed .preFinalJudgment true = false ∧
     adbExecutionAllowed .preFinalJudgment true false = false ∧
     isdbExecutionAllowed .preFinalJudgment true false = false) := by
  cases c <;> cases k <;> cases comp <;> cases v with
  | mk o a s => cases o <;> cases a <;> cases s <;> decide +kernel

/-- **Cross-Treaty Theorem 2 (Three-Way Local-National Salary-Taxation Matrix):**
For an unwaived **local-national officer/employee**:
* **IDA** (`Art. VIII s. 9(b)`): **taxable** (`false`) automatically — no declaration needed;
* **ADB** (`Art. 56(2)`): **exempt** (`true`) unless the member deposited a ratification/acceptance
  opt-out declaration, in which case **taxable** (`false`);
* **IsDB** (`Art. 59(2)`): **exempt** (`true`) unconditionally (no local-national carve-out and no
  opt-out declaration), regardless of any domestic opt-out!
By contrast, for a **non-local officer/employee**, all three grant tax exemption (unwaived). -/
theorem mdb_local_national_salary_tax_trilemma :
    idaSalaryTaxExempt .officerOrEmployee true = false ∧
    adbSalaryTaxExempt .officerOrEmployee true false false = true ∧
    adbSalaryTaxExempt .officerOrEmployee true true false = false ∧
    isdbSalaryTaxExempt .officerOrEmployee true false = true ∧
    idaSalaryTaxExempt .officerOrEmployee false = true ∧
    adbSalaryTaxExempt .officerOrEmployee false true false = true ∧
    isdbSalaryTaxExempt .officerOrEmployee false false = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Cross-Treaty Theorem 3 (Experts, General Waiver, Security Asymmetry, Domestic Proviso &
Textual Divergences):**
1. Experts on mission are covered ONLY by **ADB** (`Art. 55`, `Art. 56(2)`), not **IDA** or **IsDB**;
2. General Chapter/Article waiver exists in **ADB** (`Art. 57`) and **IsDB** (`Art. 61`), but NOT
   in **IDA** (`Art. VIII`);
3. Across ALL THREE banks, taxing a security dividend solely on place/currency of issue or payment
   is prohibited for **issued** securities and NOT prohibited for **guaranteed** securities — while
   **interest** on obligations/securities is expressly covered in ADB & IDA but omitted in IsDB;
4. All three share the identical domestic `s. 5` customs-resale / price-tax / service-charge
   proviso;
5. IsDB uniquely uses `"administrative or legislative"` (`Art. 53`) and compares communications to
   `"any other international organisation"` (`Art. 57`). -/
theorem mdb_cross_treaty_structural_matrix :
    (mdbCoversExpertsOnMission .adb = true ∧
     mdbCoversExpertsOnMission .ida = false ∧
     mdbCoversExpertsOnMission .isdb = false) ∧
    (mdbHasGeneralWaiver .adb = true ∧
     mdbHasGeneralWaiver .ida = false ∧
     mdbHasGeneralWaiver .isdb = true) ∧
    (adbSecurityTaxProhibited true .securityDividend .soleBasisPlaceOrCurrencyOfIssueOrPayment false = true ∧
     adbSecurityTaxProhibited false .securityDividend .soleBasisPlaceOrCurrencyOfIssueOrPayment false = false ∧
     idaSecurityTaxProhibited true .securityDividend .soleBasisPlaceOrCurrencyOfIssueOrPayment = true ∧
     idaSecurityTaxProhibited false .securityDividend .soleBasisPlaceOrCurrencyOfIssueOrPayment = false ∧
     isdbSecurityTaxProhibited true .securityDividend .soleBasisPlaceOrCurrencyOfIssueOrPayment false = true ∧
     isdbSecurityTaxProhibited false .securityDividend .soleBasisPlaceOrCurrencyOfIssueOrPayment false = false ∧
     isdbSecurityTaxProhibited true .securityItself .discriminatesSolelyBecauseIssuedOrGuaranteedByBank false = true ∧
     adbSecurityTaxProhibited true .securityInterest .discriminatesSolelyBecauseIssuedOrGuaranteedByBank false = true ∧
     idaSecurityTaxProhibited true .securityInterest .discriminatesSolelyBecauseIssuedOrGuaranteedByBank = true ∧
     isdbSecurityTaxProhibited true .securityInterest .discriminatesSolelyBecauseIssuedOrGuaranteedByBank false = false ∧
     adbSecurityTaxProhibited true .securityItself .discriminatesNotSolelyBecauseOfBank false = false ∧
     idaSecurityTaxProhibited true .securityItself .discriminatesNotSolelyBecauseOfBank = false ∧
     isdbSecurityTaxProhibited true .securityItself .discriminatesNotSolelyBecauseOfBank false = false) ∧
    (mdbDomesticS5TaxExempt .unrestrictedResaleOfDutyFreeImports = false ∧
     mdbDomesticS5TaxExempt .taxPartOfGoodsPrice = false ∧
     mdbDomesticS5TaxExempt .chargeForServicesRendered = false) ∧
    (mdbAssetImmunityTextMatches .adb .executiveAction = true ∧
     mdbAssetImmunityTextMatches .ida .executiveAction = true ∧
     mdbAssetImmunityTextMatches .isdb .administrativeAction = true ∧
     mdbCommComparator .adb = .otherMembers ∧
     mdbCommComparator .ida = .otherMembers ∧
     mdbCommComparator .isdb = .otherInternationalOrganisations) := by
  decide +kernel

/-- **Cross-Treaty Theorem 4 (Domestic Implementing Machinery across ADB, IDA, and IsDB):**
all three designate the State Bank of Pakistan as depository and route funds through the Federal
Consolidated Fund; ADB and IDA include a non-interest-bearing notes clause while IsDB omits it;
and ADB and IsDB include Gazette Schedule-amendment and rule-making powers while IDA 1960 omits
both. -/
theorem mdb_domestic_machinery_comparison :
    (adbDomesticMachinery.fcfPaymentsAndReceipts = true ∧
     idaDomesticMachinery.fcfPaymentsAndReceipts = true ∧
     isdbDomesticMachinery.fcfPaymentsAndReceipts = true) ∧
    (adbDomesticMachinery.sbpDepository = true ∧
     idaDomesticMachinery.sbpDepository = true ∧
     isdbDomesticMachinery.sbpDepository = true) ∧
    (adbDomesticMachinery.nonInterestBearingNotesClause = true ∧
     idaDomesticMachinery.nonInterestBearingNotesClause = true ∧
     isdbDomesticMachinery.nonInterestBearingNotesClause = false) ∧
    (adbDomesticMachinery.gazetteScheduleAmendmentPower = true ∧
     idaDomesticMachinery.gazetteScheduleAmendmentPower = false ∧
     isdbDomesticMachinery.gazetteScheduleAmendmentPower = true) ∧
    (adbDomesticMachinery.ruleMakingPower = true ∧
     idaDomesticMachinery.ruleMakingPower = false ∧
     isdbDomesticMachinery.ruleMakingPower = true) :=
  ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

/-! ## 4. Industrial Development Bank of Pakistan (Reorganization and Conversion) Act, 2011 (Act No. XII of 2011) -/

def idbpCommencementText : StatutoryText :=
  { act := "Industrial Development Bank of Pakistan (Reorganization and Conversion) Act, 2011 (Act No. XII of 2011)"
    citation := "Preamble & Section 1"
    pdfFile := idbpPdf
    pdfPage := 2
    verbatim := "(ACT No. XII of 2011) 14th May, 2011 | (1) This Act may be called the Industrial Development Bank of Pakistan (Reorganization and Conversion) Act, 2011. (2) It extends to the whole of Pakistan. (3) It shall come into force at once." }

def idbpCommencementDate : Date := ⟨2011, 5, 14⟩

def idbpEstablishTaxBankText : StatutoryText :=
  { act := "Industrial Development Bank of Pakistan (Reorganization and Conversion) Act, 2011 (Act No. XII of 2011)"
    citation := "Sections 3–4"
    pdfFile := idbpPdf
    pdfPage := 3
    verbatim := "(1) As soon as may be, after the commencement of this Act, the Federal Government shall establish a Company to be known as the Industrial Development Bank Limited, by shares and cause it to be incorporated | with the principal object of taking over the business, functions, contracts, proceedings, undertakings, assets and liabilities of IDBP. (2) No stamp duty or any other charges shall be payable by the Company under any law for the time being in force for the transfer and vesting of the assets, contracts, liabilities, proceedings or undertakings of IDBP to the Company or any shares or securities issued in favour of the shareholders or financiers or IDBP by the Company. | (1) The Company shall be deemed to be a banking company for the purposes of the State Bank of Pakistan Act, 1956, (XXXIII of 1956) Banking Companies Ordinance, 1962 (LVII of 1962), and any other law for the time being in force relating to banking companies until such time that the license is granted to the Company under sub-section (2). (2) Without prejudice to the provisions of sub-section (1), the Company shall apply to the State Bank of Pakistan, for a license for permitting to carry on the business of banking in Pakistan in accordance with the provisions of section 27 of the Banking Companies Ordinance, 1962 (LVll of 1962), through the existing branches of IDBP." }

/-- IDBP Act 2011 `s. 14(2)` automatic-repeal boundary (`18` calendar months from `14 May 2011` =
`14 November 2012`) and `s. 13` nominal `2-year` sunset (`14 May 2013`). -/
def idbpS14RepealBoundaryDate : Date := Date.addMonths idbpCommencementDate 18
def idbpS13NominalSunsetDate : Date := Date.addYears idbpCommencementDate 2

/-- IDBP s. 14(2): every section of the 2011 Act EXCEPT `s. 3(1)` and `s. 8` stands automatically
repealed after `18` calendar months from commencement (`14 May 2011` → `14 November 2012`).
Returns `true` on `actionDate` iff `actionDate` lies within the live 18-month period
(`14 May 2011 ≤ actionDate ≤ 14 November 2012`, validated Gregorian dates). -/
def idbpNonSavedProvisionInForce (actionDate : Date) : Bool :=
  Date.le idbpCommencementDate actionDate && Date.le actionDate idbpS14RepealBoundaryDate

/-- IDBP Act 2011 `s. 4(1)–(2)` read with `s. 14(2)`: IDBL enjoys deemed banking-company status for
SBP Act 1956 and BCO 1962 purposes ONLY while (a) the SBP licence under BCO `s. 27` has not yet been
granted AND (b) `s. 4` itself remains in force prior to `s. 14(2)`'s 18-month self-repeal
(`14 May 2011` through `14 November 2012`, since `s. 14(2)` saves ONLY `s. 3(1)` and `s. 8`!). -/
def idbpDeemedBankingActive (actionDate : Date) (sbpLicenceGranted : Bool) : Bool :=
  !sbpLicenceGranted && idbpNonSavedProvisionInForce actionDate

def idbpVestingText : StatutoryText :=
  { act := "Industrial Development Bank of Pakistan (Reorganization and Conversion) Act, 2011 (Act No. XII of 2011)"
    citation := "Section 5(1)–(2)"
    pdfFile := idbpPdf
    pdfPage := 3
    verbatim := "(1) After the registration of the Company, the Federal Government shall by an order, published in the official Gazette, direct that all the assets, contracts, liabilities, proceedings and undertakings of IDBP stand transferred to and vest in the Company, on the date specified therein, on such terms and conditions as may be determined by the Federal Government in this behalf. (2) The order issued under sub-section (1) shall, inter-alia, provide for (a) the transfer of all the assets, contracts, liabilities, proceedings and undertakings of IDBP to the Company; (b) the allotment of shares or debentures of the Company to the Shareholders, debenture-holders or bond-holders of lDBP in proportion to their shares, debentures, bonds or other securities in IDBP, as the case may be, after determining the net asset value of lDBP on the effective date; (c) the dissolution of IDBP from the effective date;" }

def idbpValuationBusinessText : StatutoryText :=
  { act := "Industrial Development Bank of Pakistan (Reorganization and Conversion) Act, 2011 (Act No. XII of 2011)"
    citation := "Section 5(3)–(4)"
    pdfFile := idbpPdf
    pdfPage := 4
    verbatim := "(3) The value ascribed to the assets and liabilities transferred to, and vested in, the Company by the Federal Government under the order shall represent the fair net value of the assets for taxation, depreciation or any other purposes. (4) Notwithstanding the provisions of section 146 of the Companies Ordinance, 1984 (XLVII of 1984), the Company shall, upon transfer, continue all business and undertakings of IDBP as were being carried on immediately prior to the effective date." }

def idbpEmployeesText : StatutoryText :=
  { act := "Industrial Development Bank of Pakistan (Reorganization and Conversion) Act, 2011 (Act No. XII of 2011)"
    citation := "Section 6(1)–(2)"
    pdfFile := idbpPdf
    pdfPage := 4
    verbatim := "(1) All permanent employees and officers of IDBP, who were continuously in the service of IDBP for a period of one year or more immediately before the effective date, shall stand transferred to and become the employees of the Company as on the effective date on the same terms and conditions as were applicable to them before the effective date. The terms and conditions applicable to the retired employees of IDBP shall continue to apply to such retired employees. (2) Notwithstanding anything contained in any law, contract, agreement or conditions of service no person transferred to the Company pursuant to sub-section (1) shall be entitled to any compensation as a consequence of transfer to the Company." }

/-- IDBP s. 6(1): automatic statutory transfer to IDBL requires BOTH permanent status AND at least
`12` completed continuous months (`1 year or more`) immediately before the effective date. -/
def idbpEmployeeAutoTransfers (isPermanent : Bool) (continuousMonthsBeforeEffective : Nat) : Bool :=
  isPermanent && decide (12 ≤ continuousMonthsBeforeEffective)

/-- IDBP s. 6(2): no employee transferred under s. 6(1) is entitled to transfer compensation. -/
def idbpTransferCompensationEntitled (_transferredUnderS6 : Bool) : Bool := false

/-- **IDBP s. 6(1)–(2) & s. 4(1)/s. 14(2) boundaries:** permanent employees with `≥ 12` continuous
months transfer (with no transfer compensation), while `< 12` months or non-permanent staff do not;
and `s. 4(1)` deemed banking-company status terminates EITHER upon grant of the SBP `s. 27` licence
OR upon `s. 14(2)`'s automatic self-repeal after `14 November 2012` (`15 Nov 2012` returns `false`
even without an SBP licence!). -/
theorem idbp_employee_transfer_boundary (m : Nat) :
    (12 ≤ m → idbpEmployeeAutoTransfers true m = true) ∧
    (m < 12 → idbpEmployeeAutoTransfers true m = false) ∧
    idbpEmployeeAutoTransfers false m = false ∧
    idbpTransferCompensationEntitled true = false ∧
    idbpDeemedBankingActive ⟨2012, 11, 14⟩ false = true ∧
    idbpDeemedBankingActive ⟨2012, 11, 14⟩ true = false ∧
    idbpDeemedBankingActive ⟨2012, 11, 15⟩ false = false ∧
    idbpDeemedBankingActive ⟨2011, 5, 13⟩ false = false := by
  refine ⟨?_, ?_, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro hm
    show (true && decide (12 ≤ m)) = true
    rw [decide_eq_true hm]; rfl
  · intro hm
    show (true && decide (12 ≤ m)) = false
    rw [decide_eq_false (Nat.not_le_of_gt hm)]; rfl

def idbpContractsGuaranteesOusterText : StatutoryText :=
  { act := "Industrial Development Bank of Pakistan (Reorganization and Conversion) Act, 2011 (Act No. XII of 2011)"
    citation := "Sections 7–9"
    pdfFile := idbpPdf
    pdfPage := 4
    verbatim := "(1) All contracts subsisting or having effect, immediately before the effective date, to which IDBP may have been a party or beneficiary, shall be deemed to have been made by the Company and shall remain in force for all intents and purposes. (2) All proceedings by or against or relating to IDBP pending on the effective date before any court, tribunal, arbitrator or any other authority shall be continued, prosecuted, defended, enforced and executed by or against the Company in the same manner and to the same extent as might have been continued, prosecuted, defended, enforced and executed by or against IDBP, as the case may be, and for the purposes of the proceedings under Industrial Development Bank of Pakistan Ordinance, 1961 (XXXI of 1961) the relevant provisions of Industrial Development Bank of Pakistan Ordinance, 1961 (XXXI of 1961) shall, mutatis mutandis, continue to apply to these proceedings notwithstanding the repeal of the Industrial Development Bank of Pakistan Ordinance, 1961 (XXXI or 1961). | Notwithstanding the repeal of the said Industrial Development Bank of Pakistan Ordinance, 1961 (XXXI of 1961) all guarantees given by the Government of Pakistan in favour of foreign and local institutions which extended loans to IDBP shall remain in force as though these guarantees were given on behalf of IDBP. | No court, tribunal, arbitrator or authority shall question or permit to be called in question, any transfer or order made, anything done or action taken or purported to be made, done or taken under this Act." }

def idbpRemovalRepealValidationText : StatutoryText :=
  { act := "Industrial Development Bank of Pakistan (Reorganization and Conversion) Act, 2011 (Act No. XII of 2011)"
    citation := "Sections 13–15"
    pdfFile := idbpPdf
    pdfPage := 5
    verbatim := "If any difficulty arises in giving effect to any provision of this Act, the Federal Government may make such order, not inconsistent with the provisions of this Act, as may appear to it to be necessary, for the purpose of removing the difficulty: Provided that no such power shall be exercised after the expiry of two years from the commencement of this Act. | (1) Immediately after the dissolution of IDBP in pursuance of clause (c) of sub-section (2) of section 5, the Industrial Development Bank of Pakistan Ordinance, 1961 (XXXI of 1961), shall stand repealed. (2) This Act, save as is provided in sub-section (1) of section 3 and section 8, shall stand repealed after the expiry of a period of eighteen months from its commencement and subject to sub-section (3) the Company shall continue to operate. | Anything done, actions taken, orders passed, instruments made, notifications issued, agreements made, proceedings initiated, processes or communication issued, powers conferred, assumed or exercised, by the Industrial Development Bank of Pakistan (IDBP) or its officers on or after the 26th November, 2009 and before the commencement of this Act, shall be deemed to have been validly done, made, issued, taken, initiated, conferred, assumed, and exercised" }

/-- IDBP `s. 13` proviso (standing alone): nominal `2-year` window from commencement using exact
calendar-year anniversary (`14 May 2011` through `14 May 2013` inclusive, validated Gregorian
dates). -/
def idbpS13WindowStandalone (orderDate : Date) : Bool :=
  Date.le idbpCommencementDate orderDate && Date.le orderDate idbpS13NominalSunsetDate

/-- Effective operability of `s. 13` for making a **prospective new** removal-of-difficulties order
on `orderDate`, once `s. 14(2)`'s 18-month automatic repeal (`14 November 2012`) is applied.
(Note: prior `s. 13` orders duly made on or before `14 November 2012` and rights accrued thereunder
remain saved by General Clauses Act, 1897 `s. 6(b)–(c)`.) -/
def idbpS13NewOrderEffectivelyOperable (orderDate : Date) : Bool :=
  idbpS13WindowStandalone orderDate && idbpNonSavedProvisionInForce orderDate

/-- **PROVEN STATUTORY ANOMALY — IDBP 2011 `s. 13` vs. `s. 14(2)` 6-Month Prospective Dead-Zone:**
Because `s. 14(2)` automatically repeals the entire Act except `s. 3(1)` and `s. 8` after **18
calendar months** (`14 November 2012`), `s. 13` itself stands repealed as to **prospective new
orders** after `14 November 2012` (subject to GCA `s. 6` savings for prior orders/accrued rights).
Thus for EVERY valid calendar date `d` in the exact 6-month band `14 November 2012 < d ≤ 14 May
2013`, `s. 13`'s own 2-year sunset purports to remain open (`true`) while `s. 14(2)` has already
repealed `s. 13` (`false`), rendering prospective new `s. 13` orders legally inoperable! -/
theorem idbp_removal_of_difficulties_dead_zone (d : Date) (hv : d.valid = true)
    (hlo : idbpS14RepealBoundaryDate.key < d.key)
    (hhi : d.key ≤ idbpS13NominalSunsetDate.key) :
    idbpS13WindowStandalone d = true ∧
    idbpNonSavedProvisionInForce d = false ∧
    idbpS13NewOrderEffectivelyOperable d = false ∧
    idbpS13NewOrderEffectivelyOperable ⟨2012, 11, 14⟩ = true ∧
    idbpS13NewOrderEffectivelyOperable ⟨2012, 11, 15⟩ = false ∧
    idbpS13WindowStandalone ⟨2013, 5, 14⟩ = true ∧
    idbpS13WindowStandalone ⟨2013, 5, 15⟩ = false := by
  have hstart : idbpCommencementDate.key ≤ d.key :=
    Nat.le_trans (by decide +kernel : idbpCommencementDate.key ≤ idbpS14RepealBoundaryDate.key)
      (Nat.le_of_lt hlo)
  have h1 : idbpS13WindowStandalone d = true := by
    show ((idbpCommencementDate.valid && d.valid && decide (idbpCommencementDate.key ≤ d.key)) &&
          (d.valid && idbpS13NominalSunsetDate.valid && decide (d.key ≤ idbpS13NominalSunsetDate.key))) = true
    have hvc : idbpCommencementDate.valid = true := by decide +kernel
    have hvs : idbpS13NominalSunsetDate.valid = true := by decide +kernel
    rw [hvc, hvs, hv, decide_eq_true hstart, decide_eq_true hhi]
    rfl
  have h2 : idbpNonSavedProvisionInForce d = false := by
    show ((idbpCommencementDate.valid && d.valid && decide (idbpCommencementDate.key ≤ d.key)) &&
          (d.valid && idbpS14RepealBoundaryDate.valid && decide (d.key ≤ idbpS14RepealBoundaryDate.key))) = false
    have hvc : idbpCommencementDate.valid = true := by decide +kernel
    have hvr : idbpS14RepealBoundaryDate.valid = true := by decide +kernel
    rw [hvc, hvr, hv, decide_eq_true hstart, decide_eq_false (Nat.not_le_of_gt hlo)]
    rfl
  refine ⟨h1, h2, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  show (idbpS13WindowStandalone d && idbpNonSavedProvisionInForce d) = false
  rw [h1, h2]
  rfl

/-- IDBP `s. 15` retrospective validation window: validates ONLY acts, orders, instruments,
proceedings, powers, etc. **by the Industrial Development Bank of Pakistan (IDBP) or its officers**
within `s. 15`'s subject-matter scope, done on or after `26 November 2009` and strictly before
commencement (`14 May 2011`). Actions of unrelated actors (e.g., an unrelated provincial officer)
are NEVER validated by `s. 15`! -/
def idbpValidatedUnderS15 (actByIdbpOrItsOfficersWithinSec15Scope : Bool)
    (actionDate : Date) : Bool :=
  actByIdbpOrItsOfficersWithinSec15Scope &&
    Date.le ⟨2009, 11, 26⟩ actionDate &&
    Date.lt actionDate idbpCommencementDate

/-- **IDBP `s. 15` actor-scope & exact date boundaries:**
(1) for qualifying acts by IDBP or its officers: `25 Nov 2009` is excluded, `26 Nov 2009` and
    `13 May 2011` are included, and `14 May 2011` (commencement day) is strictly excluded;
(2) an action by an unrelated actor (e.g., an unrelated Punjab officer on `31 Aug 2010`) returns
    `false` even squarely inside the date window! -/
theorem idbp_s15_validation_window_boundaries :
    idbpValidatedUnderS15 true ⟨2009, 11, 25⟩ = false ∧
    idbpValidatedUnderS15 true ⟨2009, 11, 26⟩ = true ∧
    idbpValidatedUnderS15 true ⟨2011, 5, 13⟩ = true ∧
    idbpValidatedUnderS15 true ⟨2011, 5, 14⟩ = false ∧
    idbpValidatedUnderS15 false ⟨2010, 8, 31⟩ = false := by
  decide +kernel

/-! ## 5. RDFC and SBFC (Amalgamation and Conversion) Ordinance, 2001 (Ordinance No. LVI of 2001) -/

def rdfcCommencementText : StatutoryText :=
  { act := "RDFC and SBFC (Amalgamation and Conversion) Ordinance, 2001 (Ordinance No. LVI of 2001)"
    citation := "Preamble & Section 1"
    pdfFile := rdfcPdf
    pdfPage := 2
    verbatim := "ORDINANCE 2001 | ORDINANCE No. LVI | 19th October, 2001 | 1. Short title, extent and commencement.___ (1) This Ordinance may be called the Regional Development Finance Corporation and Small Business Finance Corporation (Amalgamation and Conversion) Ordinance, 2001. (2) It extends to the whole of Pakistan. (3) It shall come into force at once." }

def rdfcPromulgationDate : Date := ⟨2001, 10, 19⟩

def rdfcSchemeRegTaxText : StatutoryText :=
  { act := "RDFC and SBFC (Amalgamation and Conversion) Ordinance, 2001 (Ordinance No. LVI of 2001)"
    citation := "Sections 3–4"
    pdfFile := rdfcPdf
    pdfPage := 3
    verbatim := "3. Amalgamation of the RDFC and SBFC-Within ninety days of the promulgation of this Ordinance, the Federal Government shall, in consultation with the R.D.F.C. and S.B.F.C: and their shareholders, prepare a scheme for the amalgamation of the R.D.F.C. and S.B.F.C. into a company. 4. Registration of the company.___ (1) Pursuant to the scheme for amalgamation made under section 3, the Federal Government shall, in collaboration with the shareholders of the R.D.F.C. and S.B.F.C., form a public limited company and register the same under the Companies Ordinance, 1984 (XLVII of 1984). (2) Notwithstanding anything contained in section 470 of the Companies Ordinance, 1984 (XLVII of 1984), and the Sixth Schedule thereto, the company shall be exempt from the payment of any registration fee or any other charges for the purpose of its registration. (3) The value ascribed to the assets and liabilities transferred to, and vested in the company by the Federal Government under the order shall represent the fair net value of the assets for taxation, depreciation or any other purposes. (4) No stamp duty or any other charges shall be payable by the company under -any law for the time being in force for the transfer and vesting of the assets, contracts, liabilities, proceedings or undertakings of the R.D.F.C. and S.B.F.C. to the company or any shares or securities issued in favour of the shareholders or financiers of the R.D.F.C. and S.B.F.C. by the company." }

/-- RDFC/SBFC s. 3: the Federal Government's amalgamation scheme must be prepared within `90`
calendar days of promulgation (`19 October 2001`, i.e., up to and including `17 January 2002`). -/
def rdfcSchemeTimely (schemeDate : Date) : Bool :=
  withinCalendarDays rdfcPromulgationDate schemeDate 90

/-- **RDFC/SBFC s. 3 90-day scheme clock boundary:** `18 Oct 2001` (pre-promulgation) fails,
`19 Oct 2001` and `17 Jan 2002` (day 90) pass, and `18 Jan 2002` (day 91) fails. (Note also PDF
footnote anomaly on p. 2 citing effective date `"1-1-2001"` under S.R.O. 898(I)/2001 dated
`29-12-2001` — an apparent printer misprint for `1-1-2002`.) -/
theorem rdfc_s3_scheme_90_day_boundary :
    rdfcSchemeTimely ⟨2001, 10, 18⟩ = false ∧
    rdfcSchemeTimely ⟨2001, 10, 19⟩ = true ∧
    rdfcSchemeTimely ⟨2002, 1, 17⟩ = true ∧
    rdfcSchemeTimely ⟨2002, 1, 18⟩ = false := by
  decide +kernel

def rdfcVestingDepositsEmpText : StatutoryText :=
  { act := "RDFC and SBFC (Amalgamation and Conversion) Ordinance, 2001 (Ordinance No. LVI of 2001)"
    citation := "Sections 5(3), 6 & 7"
    pdfFile := rdfcPdf
    pdfPage := 4
    verbatim := "(3) Without prejudice to the provisions of section 146 of the Companies Ordinance,1984 (XLVII of 1984), the company shall, upon transfer, continue all undertakings of the R.D.F.C. and S.B.F.C. as were being carried on immediately prior to the effective date. 6. Continuation of taking deposits and other business.___(1) Notwithstanding anything contained in any other law for the time being in force, the company shall take and maintain existing deposits, continue, lending and any other business which were being undertaken by the R.D.F.C. and S.B.F.C., respectively, without prejudice to its application to the State Bank of Pakistan for a licence to transact banking business. (2) The company shall be authorised to use the word “bank” or any of its derivatives as a part of its name. Explanation.-For the purposes of this section the expression “existing deposits” means deposits received by the company as part of the transfer. 7. Continuation of service in the company.___ (1) All permanent employees of the R.D.F.C. and S.B.F.C., who were continuously in the service of the R.D.F.C. or, as the case may be, S.B.F.C. for a period of one year immediately before the effective date shall stand transferred to, and become the employees of, the company as of the effective date on the same terms and conditions and shall be subject to the same rules and regulations as were applicable to them before the effective date. (2) No person transferred to the company pursuant to subsection (1) shall be entitled to any compensation as a consequence of transfer to the company." }

/-- RDFC/SBFC s. 6(1) & Explanation: without an SBP banking licence, deposit-taking authority
extends ONLY to `"existing deposits"` (defined as deposits received as part of the transfer), not
fresh post-transfer retail deposits. -/
def rdfcDepositAuthorizedWithoutSbpLicence (isTransferredExistingDeposit : Bool) : Bool :=
  isTransferredExistingDeposit

/-- RDFC/SBFC s. 7(1): automatic employee transfer requires permanent status AND `≥ 12` continuous
months (`one year`) immediately before the effective date. -/
def rdfcEmployeeAutoTransfers (isPermanent : Bool) (continuousMonthsBeforeEffective : Nat) : Bool :=
  isPermanent && decide (12 ≤ continuousMonthsBeforeEffective)

def rdfcOusterRemovalRepealText : StatutoryText :=
  { act := "RDFC and SBFC (Amalgamation and Conversion) Ordinance, 2001 (Ordinance No. LVI of 2001)"
    citation := "Sections 9, 10, 13 & 14"
    pdfFile := rdfcPdf
    pdfPage := 5
    verbatim := "9. Bar to jurisdiction.-No Court, tribunal, arbitrator or authority shall question, or permit to be called in question, any transfer or order made, anything done, or action taken or purported to be made, done or taken under this Ordinance. 10. Indemnity.___ No suit, prosecution of other legal proceedings shall lie against the Federal Government, the R.D.F.C., the S. B. F. C. the company or any other person for anything which is in good faith hone or intended to be done under this Ordinance or any rule or order made thereunder. | 13. Removal of difficulties.___ If any difficulty arises in giving effect to any provision of this Ordinance, the Federal Government may make such order, not inconsistent with the provisions of this Ordinance, as may appear to it to be necessary, for the purpose of removing the difficulty: Provided that no such power shall be exercised after the expiry of two years from the commencement of this Ordinance. 14. Repeal.-The Regional Development Finance Corporation Ordinance, 1985 (XXXII of 1985), and the Small. Business Finance Corporation Act, 1972 (XXIX), shall stand repealed on the effective date." }

/-- RDFC/SBFC s. 13 proviso: removal-of-difficulties power expires `2` calendar years after
promulgation (`19 October 2001` → `19 October 2003`). -/
def rdfcRemovalOfDifficultiesTimely (orderDate : Date) : Bool :=
  Date.le rdfcPromulgationDate orderDate &&
    Date.le orderDate (Date.addYears rdfcPromulgationDate 2)

/-- **RDFC/SBFC ss. 6, 7 & 13 rules:** existing transferred deposits are authorized while fresh
non-transferred deposits are not without an SBP licence; permanent employees with `≥ 12` months
transfer; and `s. 13` expires right after `19 October 2003`. -/
theorem rdfc_deposits_employees_and_sunset :
    rdfcDepositAuthorizedWithoutSbpLicence true = true ∧
    rdfcDepositAuthorizedWithoutSbpLicence false = false ∧
    rdfcEmployeeAutoTransfers true 12 = true ∧
    rdfcEmployeeAutoTransfers true 11 = false ∧
    rdfcEmployeeAutoTransfers false 24 = false ∧
    rdfcRemovalOfDifficultiesTimely ⟨2003, 10, 19⟩ = true ∧
    rdfcRemovalOfDifficultiesTimely ⟨2003, 10, 20⟩ = false := by
  decide +kernel

/-! ## 6. Agricultural Development Bank of Pakistan (Reorganization and Conversion) Ordinance, 2002 (Ordinance No. LX of 2002)

Primary-source note: the official Pakistan Code PDF prints `ORDINANCE No. LX OF 2002` with **no**
bracketed promulgation date on its header and never mentions the successor corporate name `"ZTBL"`
(Zarai Taraqiati Bank Limited was later incorporated as `"the Company"` under `s. 3` / `s. 5(2)`).
All clocks are therefore modeled parametrically relative to the Gazette `effective date`. -/

def adbpConversionVestingText : StatutoryText :=
  { act := "Agricultural Development Bank of Pakistan (Reorganization and Conversion) Ordinance, 2002 (Ordinance No. LX of 2002)"
    citation := "Sections 3 & 4(1)–(2)"
    pdfFile := adbpPdf
    pdfPage := 3
    verbatim := "3. Registration of the company.-As soon as may be, after the commencement of this Ordinance, the Federal Government shall, in accordance with the provisions of this Ordinance and in consultation with the share-holders of ADBP, take steps for the conversion of the ADBP, existing immediately before such commencement into a public limited company under the Companies Ordinance, 1984 (XLVII of 1984). 4. Transfer and vesting of assets, contracts, liabilities, proceedings and undertakings.- (1) After the registration of the Company, the Federal Government shall by an order, published in the Official Gazette, direct that all the assets, contracts, liabilities, proceedings and undertakings of ADBP stand transferred to, vest in the Company from the date specified therein, upon such terms and conditions as may be determined by the Federal Government in this behalf. (2) The Order issued under sub-section (1) shall, inter alia, provide for- (a) the transfer of all the assets, contracts, liabilities, proceedings and undertakings of ADBP to the Company; (b) the allotment of shares or debentures of the Company to the shareholders and debenture-holders of ADBP, as the case may be, after determining the net asset value of their shareholding in ADBP on the effective date; | (d) the dissolution of ADBP from the effective date." }

def adbpTaxDepositsEmpText : StatutoryText :=
  { act := "Agricultural Development Bank of Pakistan (Reorganization and Conversion) Ordinance, 2002 (Ordinance No. LX of 2002)"
    citation := "Sections 4(3)–(5), 5 & 6"
    pdfFile := adbpPdf
    pdfPage := 4
    verbatim := "(3) The value ascribed to the assets and liabilities transferred to, and vested in, the Company shall represent the net value of assets for taxation, depreciation or any other purposes. (4) Notwithstanding anything in the Stamp Act, 1899 (II of 1899), no stamp duty or any other charges shall be payable by the Company under any law for the time being in force for the transfer and vesting of the assets, contracts, liabilities, proceedings or undertakings of ADBP to the Company or any share or securities issued by the company in favour of the shareholders or debenture-holders of ADBP. (5) Notwithstanding the provisions of section 146 of the Companies Ordinance, 1984 (XLVII of 1984), the Company shall, upon transfer, continue, all undertakings of ADBP as were being carried on immediately prior to the effective date. 5. Continuation of receiving deposits and other business.- (1) Notwithstanding anything contained in any other law for the time being in force, the Company shall take and maintain existing deposits, continue lending and to do any other business, which were being undertaken by ADBP without prejudice to its application to the State Bank of Pakistan for a licence to transact banking business. (2) The Company shall be authorised to use the word “bank” or any of its derivatives as a part of its name. | 6. Continuation in service of the company.- (1) The employees of ADBP who were in the service of ADBP before the effective date shall stand transferred to and become the employees of the Company as of the effective date on the same terms and conditions and shall be subject to the same rules and regulations as were applicable to them before the effective date. (2) Notwithstanding anything contained in law, contract, agreement or the conditions of service no person transferred to the Company in pursuant to sub-section (1) shall be entitled to any compensation by reason of such transfer." }

/-- ADBP s. 6(1): **universal employee transfer** — unlike IDBP s. 6(1) and RDFC/SBFC s. 7(1),
there is NO `"permanent"` restriction and NO 1-year continuous-service threshold; every person in
the service of ADBP before the effective date stands transferred. -/
def adbpEmployeeAutoTransfers (inServiceBeforeEffectiveDate : Bool)
    (_isPermanent : Bool) (_continuousMonths : Nat) : Bool :=
  inServiceBeforeEffectiveDate

def adbpLandRevenueOusterText : StatutoryText :=
  { act := "Agricultural Development Bank of Pakistan (Reorganization and Conversion) Ordinance, 2002 (Ordinance No. LX of 2002)"
    citation := "Sections 7(3), 8, 11 & 12"
    pdfFile := adbpPdf
    pdfPage := 5
    verbatim := "(3) Notwithstanding anything contained in any other law for the time being in force, for the period of three years from the effective date, all sums due to the Company shall, in addition to any other mode of recovery, be recoverable as arrears of land revenue. 8. Bar of jurisdiction and indemnity.- (1) No court, tribunal or any authority shall question anything done, order made, step or action taken or purported to be made, done or taken which is in good faith, done, made or taken under this Ordinance. (2) No suit, prosecution or other legal proceedings or action shall lie against the Federal Government, ADBP, the Company or any other person for anything which is in good faith done or intended to be done under this Ordinance or any rule or order trade thereunder. | 11. Removal of difficulties.- If any difficulty arises in giving effect to any provisions of this Ordinance, the Federal Government may make such orders, not inconsistent with the provisions of this Ordinance, as may appear to it, to be necessary for the purpose of removing the difficulty. 12. Repeal.- Immediately after the dissolution of the ABDP in pursuance of clause (d) of sub-section (2) of section 4 the Agricultural Development Bank Ordinance, 1961 (IV of 1961), shall stand repealed from the effective date." }

/-- ADBP `s. 7(3)` (added by Ordinance CXXXV of 2002): recovery of sums due as **arrears of land
revenue** is available only during the `3` calendar years starting on the Gazette `effectiveDate`
(`effectiveDate ≤ actionDate ≤ effectiveDate.addYears 3`, using exact validated Gregorian calendar
anniversaries — e.g., `10 Jan 2003` + `3` years expires on `10 Jan 2006`, NOT `20 Jan 2006`!). -/
def adbpLandRevenueRecoveryAvailable (effectiveDate actionDate : Date) : Bool :=
  Date.le effectiveDate actionDate &&
    Date.le actionDate (Date.addYears effectiveDate 3)

/-- ADBP s. 8(1): **good-faith-qualified** statutory bar of jurisdiction — uniquely among the
reorganization statutes in this module, mala fide acts are excluded from the bar on s. 8(1)'s
own text (independently of Constitution Art. 199). -/
def adbpOrdinaryCourtBarred (actedInGoodFaith : Bool) : Bool :=
  ordinaryCourtBarredByOuster .goodFaithQualified actedInGoodFaith

/-- **ADBP ss. 6(1), 7(3) & 8(1) rules:**
(1) even a non-permanent employee with `0` completed prior months transfers if in service before
    the effective date;
(2) arrears-of-land-revenue recovery uses exact Gregorian 3-year anniversaries (`2003-01-10` →
    `2006-01-10` timely, `2006-01-11` and `2006-01-20` expired, and any date strictly before `eff`
    returns `false`);
(3) `s. 8(1)` bars ordinary courts ONLY for good-faith acts (`true`), NOT bad-faith acts (`false`). -/
theorem adbp_employees_land_revenue_and_good_faith_ouster (eff act : Date) (hlt : act.key < eff.key) :
    adbpEmployeeAutoTransfers true false 0 = true ∧
    adbpLandRevenueRecoveryAvailable eff act = false ∧
    adbpLandRevenueRecoveryAvailable ⟨2003, 1, 10⟩ ⟨2003, 1, 9⟩ = false ∧
    adbpLandRevenueRecoveryAvailable ⟨2003, 1, 10⟩ ⟨2003, 1, 10⟩ = true ∧
    adbpLandRevenueRecoveryAvailable ⟨2003, 1, 10⟩ ⟨2006, 1, 10⟩ = true ∧
    adbpLandRevenueRecoveryAvailable ⟨2003, 1, 10⟩ ⟨2006, 1, 11⟩ = false ∧
    adbpLandRevenueRecoveryAvailable ⟨2003, 1, 10⟩ ⟨2006, 1, 20⟩ = false ∧
    adbpOrdinaryCourtBarred true = true ∧
    adbpOrdinaryCourtBarred false = false := by
  refine ⟨rfl, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, rfl, rfl⟩
  show ((eff.valid && act.valid && decide (eff.key ≤ act.key)) &&
        Date.le act (Date.addYears eff 3)) = false
  rw [decide_eq_false (Nat.not_le_of_gt hlt), z_and_false_right]
  rfl

/-! ## 7. Pakistan Insurance Corporation (Re-Organization) Ordinance, 2000 (Ordinance No. XXXVI of 2000) -/

def picCommencementText : StatutoryText :=
  { act := "Pakistan Insurance Corporation (Re-Organization) Ordinance, 2000 (Ordinance No. XXXVI of 2000)"
    citation := "Preamble, Section 1 & Section 2(1)"
    pdfFile := picPdf
    pdfPage := 2
    verbatim := "ORDINANCE, 2000 | ORDINANCE No. XXXVI | 11th August, 2000 | 1. Short title, extent and commencement.___ (1) This Ordinance may be called the Pakistan Insurance Corporation (Re-Organization) Ordinance, 2000. (2) It extends to the whole of Pakistan. (3) It shall come into force at once. 2. Definitions.___ (1) In this Ordinance, unless there is anything repugnant in the subject or context,- (a) “Company” means the Pakistan Reinsurance Company Limited incorporated under the Companies Ordinance, 1984; (XLVII of 1984) (b) “Corporation” means the Pakistan Insurance Corporation established under the Pakistan Insurance Corporation Act, 1952; (XXXVIII of 1952)" }

def picVestingOptionText : StatutoryText :=
  { act := "Pakistan Insurance Corporation (Re-Organization) Ordinance, 2000 (Ordinance No. XXXVI of 2000)"
    citation := "Section 3(1)–(4)"
    pdfFile := picPdf
    pdfPage := 3
    verbatim := "3. Vesting of the rights, property and liabilities of the Corporation in the Company.___ (1) As soon as may be after the commencement of this Ordinance the Federal Government may, by order, published in the official Gazette, direct that as and from such date, as may be specified in the order by the Federal Government, all or any property, rights and liabilities to which the Corporation was entitled or subject, immediately before such orders, and identified therein, shall, on such terms and conditions as the Federal Government may determine, vest in the Company and become the property, rights and liabilities of the Company. (2) An order issued under sub-section (1) shall- | (b) specify the employees of the Corporation who shall, as from the effective date, be transferred to, and become employees of, the Company referred to in the order: Provided that such order shall not vary the terms and conditions of service of such employees to their disadvantage. | (4) In Consideration of the vesting in the Company of the Property of the Corporation, the Company Shall issue fully Paid result in each shareholder having the same Proportionate voting rights in the Company as he enjoyed in the Corporation immediately before the effective date: Provided that at the option of a shareholder exercised in writing to the Federal Government not later than thirty days from the effective date, the Federal Government shall pay the shareholder an amount equal to the principal of the shares in the Corporation held by that shareholder, and in such a case the shares in the Corporation shall be surrendered to the Federal Government and the shares in the Company which would, but for the operation of this proviso, have been issued to that shareholder shall instead be issued in the name of the President of Islamic Republic of Pakistan." }

/-- PIC/PRCL s. 3(2)(b): selective vesting — only employees **specified in the Gazette order**
transfer (and the order may not vary their service terms to their disadvantage). -/
def picEmployeeTransfers (specifiedInVestingOrder : Bool) : Bool :=
  specifiedInVestingOrder

/-- PIC/PRCL `s. 3(4)` proviso: shareholder cash-out option requires (a) an actual PIC shareholder
(`isShareholder`), (b) exercise **in writing to the Federal Government** (`writtenOptionGivenToFedGov`),
and (c) delivery **not later than `30` days from the effective date**. When validly exercised, the
Federal Government pays principal, the **old PIC shares are surrendered to the Federal Government**,
and the corresponding new PRCL shares issue in the name of the **President of the Islamic Republic
of Pakistan**. -/
def picShareholderCashOutValid (isShareholder : Bool) (writtenOptionGivenToFedGov : Bool)
    (effectiveDay optionDay : Nat) : Bool :=
  isShareholder && writtenOptionGivenToFedGov && withinWindow effectiveDay optionDay 30

def picListingChargesReinsuranceText : StatutoryText :=
  { act := "Pakistan Insurance Corporation (Re-Organization) Ordinance, 2000 (Ordinance No. XXXVI of 2000)"
    citation := "Section 3(5)–(7) & Explanation(b)"
    pdfFile := picPdf
    pdfPage := 4
    verbatim := "shall, as from a date one hundred and twenty days after the effective date, cease to be listed on any stock exchange in Pakistan and immediately after the close of trading on that day, shares in the company shall, without any further action, be listed on any stock exchange in Pakistan on which the shares of the Corporation were listed immediately before that date. (6) If any property of the Corporation vests in the Company subject to any charge, burden, hypothecation or encumbrance, the same shall be deemed to be on the assets of the Company and the provisions of section 121 of the Companies Ordinance, 1984, (XLVII of 1984) shall apply to such charge, burden, hypothecation or encumbrance as if it had been created on the assets of the Company on the effective date and so that the publication of the order in the official gazette shall take effect in the same manner in all respect as a certificate of registration under section 130 of the said Ordinance. (7) No stamp duty shall be payable under any law for the time being in force on or in relation to the transfer or vesting of property of the Corporation under any order issued under subsection (1), or on any shares or securities or the certificates or scrips evidencing title thereto issued to the President of the Islamic Republic of Pakistan or any shareholder. | (b) the expression “liabilities” includes duties, obligations, loans, encumbrances, claims and charges of every description and nature, actual or contingent, and all matters pertaining to continuation or run-off in respect of reinsurance contracts and arrangements, whether or not they are capable under any law of Pakistan or of any other State or under any arrangement or otherwise, of being vested, transferred or assigned by the Corporation." }

/-- PIC/PRCL `s. 3(5)` stock-exchange listing switch:
* Applies ONLY to stock exchanges in Pakistan on which PIC shares were previously listed
  (`exchangePreviouslyListedPic = true`; other exchanges return `.notCoveredByS3_5`);
* On covered exchanges, PRCL listing takes effect **immediately after the close of trading on day
  120** (`currentDay = effectiveDay + 120` with `afterCloseOfTrading = true`, or any `currentDay >
  effectiveDay + 120`) — NOT during trading on day 120 (`afterCloseOfTrading = false`), when PIC
  remains the listed entity until close of trading! -/
inductive PicExchangeListedEntity where
  | corporationPIC
  | companyPRCL
  | notCoveredByS3_5
  deriving DecidableEq, Repr

def picListedEntity (exchangePreviouslyListedPic : Bool)
    (effectiveDay currentDay : Nat) (afterCloseOfTrading : Bool) : PicExchangeListedEntity :=
  if !exchangePreviouslyListedPic then .notCoveredByS3_5
  else if decide (effectiveDay + 120 < currentDay) ||
          (decide (currentDay = effectiveDay + 120) && afterCloseOfTrading) then
    .companyPRCL
  else
    .corporationPIC

def picEmployeePensionRepealText : StatutoryText :=
  { act := "Pakistan Insurance Corporation (Re-Organization) Ordinance, 2000 (Ordinance No. XXXVI of 2000)"
    citation := "Sections 4, 5, 6 & 7"
    pdfFile := picPdf
    pdfPage := 5
    verbatim := "Provided that the Federal Government shall guarantee the existing terms and conditions of service and rights including pensioner benefits of the Transferred Employees to which they were entitled on the date of their transfer to the Company. (2) The terms and conditions of service of any Transferred Employee shall not be altered adversely by the Company except in accordance with the laws of Pakistan or with the consent of the Transferred Employees and the award of appropriate compensation. (3) Under the order vesting property of the Corporation in the Company, the Federal Government shall require the Company to assume the responsibility of pension benefits of relevant employees and the Company shall not alter such pension benefits without the consent of the employees concerned and the award of appropriate compensation. 5. Registration Fees.___ The Pakistan Reinsurance Company Limited being a successor company to a continuing Corporation shall be exempted from any registration fees of any Registration Authority or Commission by whatever name. 6. Removal of difficulties.___ If any difficulty arises in giving effect to the provisions of this Ordinance, the Federal Government may make such order, not inconsistent with the provisions of this Ordinance, as may appear to it to be necessary for the purposes of removing the difficulty. 7. Repeal.___ Immediately after incorporation and registration of Pakistan Reinsurance Company as public limited company, the Pakistan Insurance Corporation Act, 1952, (XXXVIII of 1952) shall stand repealed." }

/-- PIC/PRCL s. 4(2): adverse alteration of general service terms of a Transferred Employee by
PRCL is lawful iff either (i) in accordance with the laws of Pakistan OR (ii) with BOTH consent
of the Transferred Employees AND award of appropriate compensation. -/
def picAdverseServiceAlterationLawful (inAccordanceWithLaw : Bool)
    (employeeConsent : Bool) (appropriateCompensationAwarded : Bool) : Bool :=
  inAccordanceWithLaw || (employeeConsent && appropriateCompensationAwarded)

/-- PIC/PRCL s. 4(3): alteration of **pension benefits** by PRCL is strictly prohibited unless
BOTH consent of the employees concerned AND award of appropriate compensation are obtained —
notice s. 4(3) contains NO `"in accordance with the laws of Pakistan"` unilateral bypass! -/
def picPensionAlterationLawful (employeeConsent : Bool)
    (appropriateCompensationAwarded : Bool) : Bool :=
  employeeConsent && appropriateCompensationAwarded

/-- **PIC/PRCL ss. 3(2)(b), 3(4)–(5) & 4(2)–(3) selective transfer, clocks and pension-protection
supremacy:**
1. Only order-specified employees transfer (`s. 3(2)(b)`);
2. Shareholder cash-out option requires shareholder status AND written option given to the Federal
   Government, fails before `effectiveDay`, and closes on day `30` (`day 31` fails);
3. Stock-exchange listing switch (`s. 3(5)`) applies ONLY to exchanges where PIC was previously
   listed, leaves PIC listed on day `119` and during trading on day `120` (`afterCloseOfTrading =
   false`), and lists PRCL immediately **after close of trading on day `120`** and on day `121+`;
4. Pension protection (`s. 4(3)`) is **strictly stronger** than general service-term protection
   (`s. 4(2)`): any alteration lawful for pensions is also lawful for general service terms,
   whereas a unilateral alteration `"in accordance with the laws of Pakistan"` without consent and
   compensation satisfies `s. 4(2)` yet is unlawful for pensions under `s. 4(3)` — and outside the
   `"in accordance with law"` route (`law = false`), consent alone without compensation fails both
   (while under `s. 4(3)` consent alone without compensation ALWAYS fails!). -/
theorem pic_clocks_and_pension_stronger_than_service_terms (eff pre : Nat) (hpre : pre < eff)
    (law c comp : Bool) :
    (picEmployeeTransfers true = true ∧ picEmployeeTransfers false = false) ∧
    (picShareholderCashOutValid true true eff pre = false ∧
     picShareholderCashOutValid true true eff (eff + 30) = true ∧
     picShareholderCashOutValid true true eff (eff + 31) = false ∧
     picShareholderCashOutValid false true eff (eff + 10) = false ∧
     picShareholderCashOutValid true false eff (eff + 10) = false) ∧
    (picListedEntity false eff (eff + 120) true = .notCoveredByS3_5 ∧
     picListedEntity true eff (eff + 119) true = .corporationPIC ∧
     picListedEntity true eff (eff + 120) false = .corporationPIC ∧
     picListedEntity true eff (eff + 120) true = .companyPRCL ∧
     picListedEntity true eff (eff + 121) false = .companyPRCL) ∧
    (picPensionAlterationLawful c comp = true →
       picAdverseServiceAlterationLawful law c comp = true) ∧
    (picAdverseServiceAlterationLawful true false false = true ∧
     picAdverseServiceAlterationLawful true true false = true ∧
     picAdverseServiceAlterationLawful false true false = false ∧
     picPensionAlterationLawful false false = false ∧
     picPensionAlterationLawful true false = false ∧
     picPensionAlterationLawful true true = true) := by
  have h30 := withinWindow_boundary eff 30
  have hpreW : withinWindow eff pre 30 = false := withinWindow_before_trigger hpre
  have hlt119 : eff + 119 < eff + 120 := Nat.lt_succ_self (eff + 119)
  have hlt121 : eff + 120 < eff + 121 := Nat.lt_succ_self (eff + 120)
  refine ⟨⟨rfl, rfl⟩, ⟨?_, h30.1, h30.2, rfl, rfl⟩, ⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · show (true && true && withinWindow eff pre 30) = false
    rw [hpreW]; rfl
  · show (if decide (eff + 120 < eff + 119) || (decide (eff + 119 = eff + 120) && true)
          then PicExchangeListedEntity.companyPRCL else .corporationPIC) = .corporationPIC
    rw [decide_eq_false (Nat.not_lt_of_gt hlt119), decide_eq_false (Nat.ne_of_lt hlt119)]
    rfl
  · show (if decide (eff + 120 < eff + 120) || (decide (eff + 120 = eff + 120) && false)
          then PicExchangeListedEntity.companyPRCL else .corporationPIC) = .corporationPIC
    rw [decide_eq_false (Nat.lt_irrefl (eff + 120)), z_and_false_right]
    rfl
  · show (if decide (eff + 120 < eff + 120) || (decide (eff + 120 = eff + 120) && true)
          then PicExchangeListedEntity.companyPRCL else .corporationPIC) = .companyPRCL
    rw [decide_eq_false (Nat.lt_irrefl (eff + 120)), decide_eq_true rfl]
    rfl
  · show (if decide (eff + 120 < eff + 121) || (decide (eff + 121 = eff + 120) && false)
          then PicExchangeListedEntity.companyPRCL else .corporationPIC) = .companyPRCL
    rw [decide_eq_true hlt121]
    rfl
  · cases law <;> cases c <;> cases comp <;> decide +kernel

/-! ## 8. Pakistan Industrial Development Corporation (Dissolution) Ordinance, 1984 (Ordinance No. LII of 1984) -/

def pidcCommencementText : StatutoryText :=
  { act := "Pakistan Industrial Development Corporation (Dissolution) Ordinance, 1984 (Ordinance No. LII of 1984)"
    citation := "Preamble & Section 1"
    pdfFile := pidcPdf
    pdfPage := 2
    verbatim := "THE PAKISTAN INDUSTRIAL DEVELOPMENT CORPORATION (DISSOLUTION) ORDINANCE, 1984. | ORDINANCE NO. LII | 7th November, 1984 | 1. Short title and commencement.__ (1) This Ordinance may be called the Pakistan Industrial Development Corporation (Dissolution) Ordinance, 1984. (2) It shall come into force at once." }

def pidcPromulgationDate : Date := ⟨1984, 11, 7⟩

def pidcTransferText : StatutoryText :=
  { act := "Pakistan Industrial Development Corporation (Dissolution) Ordinance, 1984 (Ordinance No. LII of 1984)"
    citation := "Section 4"
    pdfFile := pidcPdf
    pdfPage := 3
    verbatim := "4. Transfer of projects, etc. of the Corporation. The Federal Government may, by order, direct that__ (a) the business, projects and properties of the Corporation shall stand transferred to the Company or to such subsidiary on such date in such manner and to such extent as may be specified in the order and the business, projects and properties so transferred shall, as from that date, be carried on by, and vest, in the Company or subsidiary, as the case may be; and (b) all the shares held by the Corporation and its nominees in the capital of a Managed Company and subsidiary shall stand transferred to and vest in the Company on such date as may be specified in the order" }

def pidcEmployeesDissolutionText : StatutoryText :=
  { act := "Pakistan Industrial Development Corporation (Dissolution) Ordinance, 1984 (Ordinance No. LII of 1984)"
    citation := "Sections 6, 7, 8 & 9"
    pdfFile := pidcPdf
    pdfPage := 4
    verbatim := "6. Continuance in service of employees, etc.__ (1) All officers, advisers, workmen and other employees of the Corporation shall stand transferred to the Company or, as the case may be, subsidiary as from the date of vesting of the projects and properties in the Company or the subsidiary. (2) Every officer, adviser, workman and other employee employed in a business or project or in connection with the properties vested in the Company or a subsidiary, by whomsoever appointed, shall, on the day of the vesting of the business, properties or project in the Company or the subsidiary, become an officer, adviser, workman or other employee as the case may be, of the Company or the subsidiary. (3) An officer, adviser, workman or other employee who becomes an officer, adviser, workman or other employee of the Company or a subsidiary shall in the Company or the subsidiary be entitled to such terms and conditions as are not less favourable than those to which he was or may be entitled immediately before the day on which he becomes an officer, adviser, workman or other employee of the Company or the subsidiary and his transfer to the company or the subsidiary shall not entitle any such officer, adviser, workman or other employee to any compensation or to the designation he was holding at the time of such transfer and no claim for such compensation or designation shall be entertained by any court tribunal or other authority. 7. Dissolution of the Corporation.__ (1) As soon as may be after the order under section 4 is issued, the Federal Government may, by notification in the official Gazette, direct that the Corporation shall be dissolved on such date as may be specified in the notification and thereupon the Corporation shall stand dissolved. (2) Upon the dissolution of the Corporation under sub-section (I), the Pakistan industrial Development Corporation Ordinance, 1962 (XXXVIII of 1962), shall stand repealed. 8. Provident Fund. Notwithstanding anything contained in the Employees Provident Fund Trust Deed or Rules of the Corporation or any other law for the time being in force, the rights and privileges of the Corporation in respect of the Employees Provident Fund shall devolve upon the Company upon the dissolution of the Corporation and any such Fund shall become the fund of the Company. 9. Bar of Jurisdiction, etc.__ (1) No Court shall call in question, or permit to be called in question, any order made or anything done or any action taken or purporting to be made, done or taken under this Ordinance." }

/-- PIDC s. 6(1)–(2): transfers BOTH all direct Corporation employees AND every officer, adviser,
workman, or employee employed in a vested business/project/property **by whomsoever appointed**
(no permanent-only or 1-year service filter). -/
def pidcEmployeeTransfers (corporationEmployee : Bool) (employedInVestedProject : Bool) : Bool :=
  corporationEmployee || employedInVestedProject

/-- PIDC s. 6(3): kind of post-transfer employee claim tested against the statutory bar. -/
inductive PidcEmployeeClaim where
  | notLessFavourableTerms
  | transferCompensation
  | priorDesignation
  deriving DecidableEq, Repr

/-- PIDC s. 6(3): guarantees `"not less favourable"` terms, while **explicitly barring claims for
BOTH transfer compensation AND the prior designation** before any court, tribunal, or authority. -/
def pidcEmployeeClaimEntertainable : PidcEmployeeClaim → Bool
  | .notLessFavourableTerms => true
  | .transferCompensation => false
  | .priorDesignation => false

def pidcRemovalText : StatutoryText :=
  { act := "Pakistan Industrial Development Corporation (Dissolution) Ordinance, 1984 (Ordinance No. LII of 1984)"
    citation := "Section 12"
    pdfFile := pidcPdf
    pdfPage := 5
    verbatim := "12. Removal of difficulties. If any difficulty arises in giving effect to any provision of this Ordinance, the Federal Government may make such order or issue such directives, not inconsistent with the provisions of this Ordinance, as may appear to it to be necessary or expedient for the purpose of removing the difficulty: Provided that no such order shall be made after the expiry of one year from the commencement of this Ordinance." }

/-- PIDC `s. 12` proviso: `1-year` sunset from commencement (`7 November 1984` → `7 November 1985`)
on making a removal-of-difficulties **order** (note: while the main clause mentions `"make such
order or issue such directives"`, the proviso textually says `"no such order shall be made"`
without explicitly repeating `"directives"`). -/
def pidcRemovalOfDifficultiesTimely (orderDate : Date) : Bool :=
  Date.le pidcPromulgationDate orderDate &&
    Date.le orderDate (Date.addYears pidcPromulgationDate 1)

/-- **PIDC ss. 6 & 12 rules:** project-employed staff appointed by third parties transfer alongside
direct Corporation staff; claims for transfer compensation and prior designation are both barred
while `not less favourable` terms remain protected; and `s. 12` expires right after `7 Nov 1985`. -/
theorem pidc_employee_claims_and_1_year_sunset :
    pidcEmployeeTransfers false true = true ∧
    pidcEmployeeTransfers true false = true ∧
    pidcEmployeeClaimEntertainable .notLessFavourableTerms = true ∧
    pidcEmployeeClaimEntertainable .transferCompensation = false ∧
    pidcEmployeeClaimEntertainable .priorDesignation = false ∧
    pidcRemovalOfDifficultiesTimely ⟨1984, 11, 6⟩ = false ∧
    pidcRemovalOfDifficultiesTimely ⟨1984, 11, 7⟩ = true ∧
    pidcRemovalOfDifficultiesTimely ⟨1985, 11, 7⟩ = true ∧
    pidcRemovalOfDifficultiesTimely ⟨1985, 11, 8⟩ = false := by
  decide +kernel

/-! ## 9. Banks (Transfer of Assets and Liabilities) Act, 1974 (PDF: Act No. XI of 1974) & Cross-Reorganization Comparison

Primary-source note: the official Pakistan Code PDF prints **`ACT NO. XI OF 1974`** (`[1st March,
1974]`), not `XXI of 1974`. It vests specified West Pakistan offices/branches of Eastern
Mercantile Bank Limited and Eastern Banking Corporation Limited in the National Bank of Pakistan. -/

def banks74ScopeText : StatutoryText :=
  { act := "Banks (Transfer of Assets and Liabilities) Act, 1974 (PDF: Act No. XI of 1974)"
    citation := "Preamble, Section 1 & Section 2(iii)"
    pdfFile := banks74Pdf
    pdfPage := 2
    verbatim := "THE BANKS (TRANSFER OF ASSETS AND LIABILITIES) ACT, 1974 | ACT NO. XI | 1st March, 1974 | 1. Short title, extent and commencement.___ (1) This Act may be called the Banks (Transfer of Assets and Liabilities) Act, 1974. (2) It extends to the whole of Pakistan. (3) It shall come into force at once. | (iii) “undertaking of a specified office or branch” includes subject to an order under section 6, all assets, rights, powers, authorities and privileges and all property, movable and immovable, cash balances, reserve funds, investments and all other rights and interests in, or arising out of, such property as were immediately before the commencement of this Act in the possession, ownership, power or control of the specified office or branch in relation to the undertaking within Pakistan, or in relation to the business of such undertaking outside Pakistan, and all books of accounts, registers, records, and all other documents of whatever nature relating thereto, and also includes, except as hereinafter provided, all borrowings, liabilities and obligations of whatever kind then subsisting of the specified office or branch in relation to the undertaking within the Federal Capital and the Provinces of the Punjab and Sind." }

def banks74CommencementDate : Date := ⟨1974, 3, 1⟩
def banks74ExclusionStartDate : Date := ⟨1971, 12, 16⟩

/-- Geographic location of an asset or liability under s. 2(iii). -/
inductive Banks74Region where
  | federalCapital
  | punjab
  | sind
  | otherPakistanProvince
  | outsidePakistanRelatedToUndertaking
  deriving DecidableEq, Repr

/-- Banks 1974 `s. 2(iii)` & `s. 6` **qualifying prerequisites & asymmetric geographic transfer rule**:
An item transfers to NBP ONLY IF:
1. it belongs to a **specified office or branch** listed in the Schedule (`isSpecifiedOfficeOrBranch`);
2. it was in possession/ownership/power/control (assets) or subsisting (liabilities) **immediately
   before commencement** (`heldOrSubsistingImmediatelyBeforeCommencement`);
3. it stood **in relation to the undertaking/business** of that specified office or branch
   (`relatedToUndertaking`); and
4. geographic & exception asymmetry:
   * **Assets** transfer whether located anywhere in Pakistan OR outside Pakistan in relation to
     the undertaking;
   * **Liabilities** transfer ONLY if subsisting in relation to the undertaking within the
     **Federal Capital, Punjab, or Sind** AND NOT excluded by a Federal Government **`s. 6`
     excepted-liabilities order**! -/
def banks74ItemTransfersToNBP (isSpecifiedOfficeOrBranch : Bool)
    (heldOrSubsistingImmediatelyBeforeCommencement : Bool)
    (relatedToUndertaking : Bool)
    (isLiability : Bool) (region : Banks74Region)
    (exceptedUnderS6 : Bool) : Bool :=
  if !(isSpecifiedOfficeOrBranch && heldOrSubsistingImmediatelyBeforeCommencement && relatedToUndertaking) then
    false
  else if !isLiability then true
  else if exceptedUnderS6 then false
  else
    match region with
    | .federalCapital | .punjab | .sind => true
    | .otherPakistanProvince | .outsidePakistanRelatedToUndertaking => false

def banks74ScheduleText : StatutoryText :=
  { act := "Banks (Transfer of Assets and Liabilities) Act, 1974 (PDF: Act No. XI of 1974)"
    citation := "The Schedule"
    pdfFile := banks74Pdf
    pdfPage := 5
    verbatim := "1. All offices, and branches of the Eastern Mercantile Bank Limited located at Karachi, Lahore, Gujranwala, Islamabad, Hyderabad, Sialkot and Faisalabad. 2. All offices and branches of the Eastern Banking Corporation Limited located at Karachi, Lahore, Islamabad and Faisalabad." }

inductive Banks74SourceBank where
  | easternMercantileBank
  | easternBankingCorporation
  deriving DecidableEq, Repr

inductive Banks74City where
  | karachi
  | lahore
  | gujranwala
  | islamabad
  | hyderabad
  | sialkot
  | faisalabad
  | otherCity
  deriving DecidableEq, Repr

/-- Exact Schedule city coverage under Banks (Transfer of Assets and Liabilities) Act, 1974:
Eastern Mercantile Bank Ltd. has 7 listed cities; Eastern Banking Corporation Ltd. has 4 listed
cities (omitting Gujranwala, Hyderabad, and Sialkot). -/
def banks74IsSpecifiedOffice (bank : Banks74SourceBank) (city : Banks74City) : Bool :=
  match bank, city with
  | .easternMercantileBank, .otherCity => false
  | .easternMercantileBank, _ => true
  | .easternBankingCorporation, .karachi => true
  | .easternBankingCorporation, .lahore => true
  | .easternBankingCorporation, .islamabad => true
  | .easternBankingCorporation, .faisalabad => true
  | .easternBankingCorporation, _ => false

/-- **Banks 1974 Schedule city asymmetry:** every city listed for Eastern Banking Corporation Ltd.
is also listed for Eastern Mercantile Bank Ltd., whereas Gujranwala, Hyderabad, and Sialkot are
scheduled ONLY for Eastern Mercantile Bank Ltd., and unscheduled cities (`otherCity`) are outside
both. -/
theorem banks74_schedule_city_coverage (c : Banks74City) :
    (banks74IsSpecifiedOffice .easternBankingCorporation c = true →
      banks74IsSpecifiedOffice .easternMercantileBank c = true) ∧
    banks74IsSpecifiedOffice .easternMercantileBank .gujranwala = true ∧
    banks74IsSpecifiedOffice .easternBankingCorporation .gujranwala = false ∧
    banks74IsSpecifiedOffice .easternMercantileBank .otherCity = false ∧
    banks74IsSpecifiedOffice .easternBankingCorporation .otherCity = false := by
  cases c <;> decide +kernel

def banks74DeliveryPoliceEvalText : StatutoryText :=
  { act := "Banks (Transfer of Assets and Liabilities) Act, 1974 (PDF: Act No. XI of 1974)"
    citation := "Sections 4, 6, 7, 8 & 9(1)–(2)"
    pdfFile := banks74Pdf
    pdfPage := 3
    verbatim := "4. Vesting of specified offices and branches.-On the commencement of this Act, the undertakings of each of the specified offices and branches shall stand transferred to, and vest in, the National Bank of Pakistan. | 6. Excepted liabilities.-Notwithstanding anything contained in this Act, the Federal Government may by order direct that any borrowings, liabilities or obligations specified in such order shall not form part of the undertaking of a specified office or branch transferred by virtue of section 4. 7. Delivery of undertaking.-Where any part of the undertaking of a specified office or branch is in the possession or under the control of any person, such person shall, within seven days of the commencement of this Act, deliver the same to a representative of the National Bank of Pakistan duly authorised in that behalf. 8. Police assistance.___ (1) A magistrate may, by warrant, authorise a police officer not below the rank of Inspector to enter upon and search for any property of the undertaking of a specified office or branch in any premises where it may reasonably be expected to be found and to seize such property. (2) Any property seized under sub-section (1) shall be delivered to the National Bank of Pakistan. 9. Evaluation.___ (1) The National Bank of Pakistan shall cause the assets and liabilities of the specified offices and branches to be evaluated and such evaluation to be duly audited by any auditor who is a chartered accountant within the meaning of the Chartered Accountants Ordinance, 1961 (X of 1961). (2) The report of an evaluation under sub-section (1), duly audited as required by that sub-section, shall disclose the financial status of each of the specified offices and branches as at the date of transfer under section 4, and shall be submitted to the Federal Government within three months of such date." }

/-- Banks 1974 s. 7: delivery of undertaking property within `7` calendar days of `1 March 1974`
(i.e., through `8 March 1974`). -/
def banks74DeliveryTimely (deliveryDate : Date) : Bool :=
  withinCalendarDays banks74CommencementDate deliveryDate 7

/-- Police rank hierarchy for Banks 1974 s. 8 (`"not below the rank of Inspector"`). Superior
ranks are NEVER excluded! -/
inductive PoliceRank where
  | constable
  | assistantSubInspector
  | subInspector
  | inspector
  | deputySuperintendent
  | superintendent
  | deputyInspectorGeneral
  | inspectorGeneral
  deriving DecidableEq, Repr

def policeRankLevel : PoliceRank → Nat
  | .constable => 1
  | .assistantSubInspector => 2
  | .subInspector => 3
  | .inspector => 4
  | .deputySuperintendent => 5
  | .superintendent => 6
  | .deputyInspectorGeneral => 7
  | .inspectorGeneral => 8

/-- Banks 1974 `s. 8(1)`: warrant search/seizure requires ALL FOUR statutory conditions:
(1) a Magistrate's warrant; (2) a police officer of rank Inspector (`level ≥ 4`) or ANY superior
rank; (3) the object sought is **property of the undertaking of a specified office or branch**
(`isCoveredUndertakingProperty`); and (4) the premises are a place **where it may reasonably be
expected to be found** (`premisesReasonablyExpectedToHoldProperty`). -/
def banks74PoliceSearchAuthorized (hasMagistrateWarrant : Bool) (rank : PoliceRank)
    (isCoveredUndertakingProperty : Bool)
    (premisesReasonablyExpectedToHoldProperty : Bool) : Bool :=
  hasMagistrateWarrant && decide (4 ≤ policeRankLevel rank) &&
    isCoveredUndertakingProperty && premisesReasonablyExpectedToHoldProperty

/-- Banks 1974 `s. 9(1)–(2)`: evaluation report must be (1) audited by a Chartered Accountant
(`auditedByCA`), (2) disclose the **financial status of each specified office/branch as at the date
of transfer** (`disclosesTransferDateStatusOfEachBranch`), (3) **submitted to the Federal
Government** (`submittedToFedGov`), and (4) submitted within `3` calendar months of transfer
(`1 March 1974` → `1 June 1974`). -/
def banks74EvalReportCompliant (auditedByCA : Bool)
    (disclosesTransferDateStatusOfEachBranch : Bool)
    (submittedToFedGov : Bool)
    (submissionDate : Date) : Bool :=
  auditedByCA && disclosesTransferDateStatusOfEachBranch && submittedToFedGov &&
    Date.le banks74CommencementDate submissionDate &&
    Date.le submissionDate (Date.addMonths banks74CommencementDate 3)

def banks74ValidationLimPenaltyText : StatutoryText :=
  { act := "Banks (Transfer of Assets and Liabilities) Act, 1974 (PDF: Act No. XI of 1974)"
    citation := "Sections 10, 11, 13, 14 & 17"
    pdfFile := banks74Pdf
    pdfPage := 4
    verbatim := "10. Validity of action of officers of specified offices and branches.-Notwithstanding any cancellation of powers delegated by the managements of the Eastern Bank Limited and the Eastern Banking Corporation Limited to the officers of the specified offices and branches, all actions taken by such officers in good faith between the 16th day of December, 1971, and the date of transfer of the undertakings of such offices and branches by virtue of section 4 shall be deemed to have been validly taken and shall have effect as if there had been no such cancellation of powers. 11. Extension of limitation.-For the purpose of computing the period of limitation for the recovery of any money due to or from any of the specified offices and branches the period between the 16th December, 1971, and the date of transfer of the undertakings of the specified offices and branches by virtue of section 4 shall be excluded. | 13. Penalties.- Any person who contravenes any of the provisions of this Act or of any rule or order made thereunder or wilfully obstructs any person in carrying out the purposes of this Act shall be punishable with imprisonment for a term which may extend to three years, or with fine, or with both. 14. Bar of Jurisdiction.___ (1) No court shall call in question, or permit to be called in question, anything done or action taken or purporting to be done or taken under this Act. (2) No court shall grant any injunction or make any order, nor shall any court entertain any proceedings, in relation to anything done or intended or purporting to be done under this Act. | 17. Removal of difficulties.- If any difficulty arises in giving effect to any provision of this Act, the Federal Government may make such order, not inconsistent with the provisions of this Act, as may appear to it to be necessary or expedient for the purpose of removing the difficulty." }

/-- Banks 1974 `s. 11` excluded day span (`16 December 1971` to `1 March 1974` = `806` days). -/
def banks74ExcludedDays : Nat :=
  Date.dayNumber banks74CommencementDate - Date.dayNumber banks74ExclusionStartDate

/-- Effective expiry day number under Banks 1974 `s. 11` read with the Limitation Act, 1908 (First
Schedule calendar-year limitation periods & `s. 12(1)` excluding the day of accrual) for a covered
money-recovery claim due to or from a specified office/branch:
* **Already expired before `16 Dec 1971`** (`accrualDate.addYears baseYears < 1971-12-16`): `s. 11`
  does **NOT** revive an already time-barred claim — expiry remains `(accrualDate.addYears
  baseYears).dayNumber`.
* **Accrued before `16 Dec 1971` and still alive entering the moratorium** (`accrualDate < 1971-12-16
  ≤ accrualDate.addYears baseYears`): the full `806`-day moratorium `[1971-12-16, 1974-03-01]` is
  excluded, shifting expiry to `(accrualDate.addYears baseYears).dayNumber + banks74ExcludedDays`.
* **Accrued during `[16 Dec 1971, 1 Mar 1974]`** (e.g., `1971-12-16` or `1973-01-01`): the entire
  overlapping portion `[accrualDate, 1974-03-01]` is excluded under `s. 11`, so the full `baseYears`
  calendar period runs from `1974-03-01`, expiring on `(banks74CommencementDate.addYears
  baseYears).dayNumber` (e.g., `1974-03-01` + `3` exact calendar years = **`1977-03-01`**, properly
  accounting for leap year `1976`!).
* **Accrued after `1 Mar 1974`**: no overlap with the exclusion window; normal expiry
  `(accrualDate.addYears baseYears).dayNumber`. -/
def banks74EffectiveExpiryDayNumber (accrualDate : Date) (baseYears : Nat) : Nat :=
  let normalExpiry := accrualDate.addYears baseYears
  if Date.lt normalExpiry banks74ExclusionStartDate then
    normalExpiry.dayNumber
  else if Date.lt accrualDate banks74ExclusionStartDate then
    normalExpiry.dayNumber + banks74ExcludedDays
  else if Date.le accrualDate banks74CommencementDate then
    (banks74CommencementDate.addYears baseYears).dayNumber
  else
    normalExpiry.dayNumber

/-- Banks 1974 `s. 11` + Limitation Act, 1908 (First Schedule calendar years, `s. 4` court-reopening
day, `s. 12(1)` accrual-day exclusion): whether a covered money-recovery suit with `baseYears`
calendar-year limitation is timely on `filingDate`.
* `courtReopenDayIfLastDayClosed = none`: Court open on computed expiry day `E`, so timely iff
  `accrualDate.dayNumber ≤ filingDate.dayNumber ≤ E`.
* `courtReopenDayIfLastDayClosed = some reopenDate`: Court closed on `E` and next re-opens on
  `reopenDate` (`E < reopenDate.dayNumber`), so under Limitation Act `s. 4`, timely iff
  `accrualDate.dayNumber ≤ filingDate.dayNumber` and either `filingDate.dayNumber < E` or
  `filingDate.dayNumber = reopenDate.dayNumber`. -/
def banks74RecoverySuitTimely (accrualDate filingDate : Date) (baseYears : Nat)
    (courtReopenDayIfLastDayClosed : Option Date) : Bool :=
  accrualDate.valid && filingDate.valid &&
    decide (accrualDate.dayNumber ≤ filingDate.dayNumber) &&
    let expiryDay := banks74EffectiveExpiryDayNumber accrualDate baseYears
    match courtReopenDayIfLastDayClosed with
    | none => decide (filingDate.dayNumber ≤ expiryDay)
    | some reopenDate =>
        reopenDate.valid && decide (expiryDay < reopenDate.dayNumber) &&
          (decide (filingDate.dayNumber < expiryDay) ||
           decide (filingDate.dayNumber = reopenDate.dayNumber))

/-- Banks 1974 s. 13 punishment band: up to `36` months (`3 years`) imprisonment (description
unstated), OR uncapped fine (PPC s. 63 / GCA s. 25), OR both. -/
def banks74PenaltyBand : SentenceBand :=
  { maxMonths := 36
    maxFine := none
    description := .unstated
    mode := .eitherOrBoth }

/-- **Banks (Transfer of Assets and Liabilities) Act, 1974 (Act XI of 1974) comprehensive rules:**
1. `s. 2(iii)` prerequisites & asymmetric scope: items must belong to a specified office/branch,
   exist immediately before commencement, and relate to the undertaking; outside-Pakistan /
   other-province assets transfer while liabilities there (or excepted under `s. 6`) do NOT;
2. `7-day` delivery clock (`1974-03-08` timely, `1974-03-09` late) and `3-month` CA-audited
   evaluation clock requiring transfer-date status disclosure & submission to FG (`1974-06-01`
   timely, `1974-06-02` late);
3. `s. 8(1)` police search: requires warrant, Inspector or superior rank (DSP/SP/DIG/IG), covered
   undertaking property, AND premises where reasonably expected to be found;
4. `s. 11` excludes `806` days (`16 Dec 1971`–`1 Mar 1974`);
5. `s. 13` rejects `(0, 0)`, caps imprisonment at `36` months, and enforces PPC s. 63 on fines. -/
theorem banks74_core_rules :
    (banks74ItemTransfersToNBP true true true false .otherPakistanProvince true = true ∧
     banks74ItemTransfersToNBP false true true false .punjab false = false ∧
     banks74ItemTransfersToNBP true false true false .punjab false = false ∧
     banks74ItemTransfersToNBP true true false false .punjab false = false ∧
     banks74ItemTransfersToNBP true true true true .otherPakistanProvince false = false ∧
     banks74ItemTransfersToNBP true true true true .punjab false = true ∧
     banks74ItemTransfersToNBP true true true true .punjab true = false) ∧
    (banks74DeliveryTimely ⟨1974, 3, 8⟩ = true ∧
     banks74DeliveryTimely ⟨1974, 3, 9⟩ = false ∧
     banks74EvalReportCompliant true true true ⟨1974, 6, 1⟩ = true ∧
     banks74EvalReportCompliant true true true ⟨1974, 6, 2⟩ = false ∧
     banks74EvalReportCompliant false true true ⟨1974, 4, 1⟩ = false ∧
     banks74EvalReportCompliant true false true ⟨1974, 4, 1⟩ = false ∧
     banks74EvalReportCompliant true true false ⟨1974, 4, 1⟩ = false) ∧
    (banks74PoliceSearchAuthorized true .subInspector true true = false ∧
     banks74PoliceSearchAuthorized true .inspector true true = true ∧
     banks74PoliceSearchAuthorized true .deputySuperintendent true true = true ∧
     banks74PoliceSearchAuthorized true .inspectorGeneral true true = true ∧
     banks74PoliceSearchAuthorized false .inspectorGeneral true true = false ∧
     banks74PoliceSearchAuthorized true .inspector false true = false ∧
     banks74PoliceSearchAuthorized true .inspector true false = false) ∧
    (banks74ExcludedDays = 806) ∧
    (sentenceLawful banks74PenaltyBand 0 .simple 0 true = false ∧
     sentenceLawful banks74PenaltyBand 36 .rigorous 50000 true = true ∧
     sentenceLawful banks74PenaltyBand 37 .simple 0 true = false ∧
     sentenceLawful banks74PenaltyBand 0 .simple 50000 false = false) := by
  decide +kernel

/-- **Banks 1974 `s. 8` superior-rank non-exclusion & `s. 11` exact calendar-year limitation rules:**
(1) For EVERY `r : PoliceRank`, `"not below the rank of Inspector"` (`4 ≤ policeRankLevel r`)
    authorizes search/seizure when Magistrate warrant, covered property, and reasonable premises
    all hold (no superior rank is ever excluded!), while any rank strictly below Inspector fails;
(2) Under `s. 11` read with Limitation Act, 1908 (First Schedule exact calendar years & `s. 4`):
    * **No revival:** a 3-year claim accruing `1968-12-15` (already expired `1971-12-15`) is NOT
      revived by `s. 11` (late on `1971-12-16` and `1974-03-01`);
    * **Pre-moratorium alive:** a 3-year claim accruing `1970-12-16` gets `+ 806` excluded days
      (timely `1976-03-01`, late `1976-03-02`);
    * **Moratorium-start & mid-moratorium overlap:** BOTH `1971-12-16` AND `1973-01-01` (overlap
      `[1973-01-01, 1974-03-01]` excluded!) get exact 3 calendar years from `1974-03-01` → timely
      on **`1977-03-01`** (respecting leap year `1976`), late on `1977-03-02` when Court is open;
    * **Limitation Act `s. 4` court-reopening:** if Court is closed on `1977-03-01` and re-opens
      `1977-03-02`, filing on `1977-03-02` IS timely (`true`), while `1977-03-03` is late! -/
theorem banks74_police_hierarchy_and_s11_limitation (r : PoliceRank) :
    (banks74PoliceSearchAuthorized true r true true = true ↔ 4 ≤ policeRankLevel r) ∧
    (banks74RecoverySuitTimely ⟨1968, 12, 15⟩ ⟨1971, 12, 15⟩ 3 none = true ∧
     banks74RecoverySuitTimely ⟨1968, 12, 15⟩ ⟨1971, 12, 16⟩ 3 none = false ∧
     banks74RecoverySuitTimely ⟨1968, 12, 15⟩ ⟨1974, 3, 1⟩ 3 none = false) ∧
    (banks74RecoverySuitTimely ⟨1970, 12, 16⟩ ⟨1976, 3, 1⟩ 3 none = true ∧
     banks74RecoverySuitTimely ⟨1970, 12, 16⟩ ⟨1976, 3, 2⟩ 3 none = false) ∧
    (banks74RecoverySuitTimely ⟨1971, 12, 16⟩ ⟨1977, 3, 1⟩ 3 none = true ∧
     banks74RecoverySuitTimely ⟨1971, 12, 16⟩ ⟨1977, 3, 2⟩ 3 none = false ∧
     banks74RecoverySuitTimely ⟨1973, 1, 1⟩ ⟨1977, 3, 1⟩ 3 none = true ∧
     banks74RecoverySuitTimely ⟨1973, 1, 1⟩ ⟨1977, 3, 2⟩ 3 none = false) ∧
    (banks74RecoverySuitTimely ⟨1973, 1, 1⟩ ⟨1977, 3, 2⟩ 3 (some ⟨1977, 3, 2⟩) = true ∧
     banks74RecoverySuitTimely ⟨1973, 1, 1⟩ ⟨1977, 3, 3⟩ 3 (some ⟨1977, 3, 2⟩) = false) ∧
    (banks74RecoverySuitTimely ⟨1974, 6, 1⟩ ⟨1977, 6, 1⟩ 3 none = true ∧
     banks74RecoverySuitTimely ⟨1974, 6, 1⟩ ⟨1977, 6, 2⟩ 3 none = false) := by
  cases r <;> decide +kernel

/-! ### 9.1 Cross-Reorganization Comparison Matrix (IDBP vs. RDFC/SBFC vs. ADBP vs. PIC/PRCL vs. PIDC vs. Banks 1974) -/

inductive ReorgStatute where
  | idbp2011
  | rdfcSbfc2001
  | adbp2002
  | picPrcl2000
  | pidc1984
  | banksTransfer1974
  deriving DecidableEq, Repr

/-- Employee-transfer eligibility rule across all 6 reorganization statutes. -/
inductive ReorgEmployeeRule where
  | permanentAndOneYear
  | allInService
  | orderSpecified
  | allCorporationAndProjectStaff
  | noEmployeeTransferClause
  deriving DecidableEq, Repr

def reorgEmployeeRule : ReorgStatute → ReorgEmployeeRule
  | .idbp2011 => .permanentAndOneYear
  | .rdfcSbfc2001 => .permanentAndOneYear
  | .adbp2002 => .allInService
  | .picPrcl2000 => .orderSpecified
  | .pidc1984 => .allCorporationAndProjectStaff
  | .banksTransfer1974 => .noEmployeeTransferClause

def reorgStampDutyExempt : ReorgStatute → Bool
  | .idbp2011 => true        -- s. 3(2)
  | .rdfcSbfc2001 => true    -- s. 4(4)
  | .adbp2002 => true        -- s. 4(4)
  | .picPrcl2000 => true     -- s. 3(7)
  | .pidc1984 => false
  | .banksTransfer1974 => false

def reorgRegistrationFeeExempt : ReorgStatute → Bool
  | .idbp2011 => false
  | .rdfcSbfc2001 => true    -- s. 4(2)
  | .adbp2002 => false
  | .picPrcl2000 => true     -- s. 5
  | .pidc1984 => false
  | .banksTransfer1974 => false

def reorgOusterScope : ReorgStatute → OusterScope
  | .idbp2011 => .unqualifiedOnFace      -- s. 9
  | .rdfcSbfc2001 => .unqualifiedOnFace  -- s. 9
  | .adbp2002 => .goodFaithQualified     -- s. 8(1)
  | .picPrcl2000 => .none                -- no separate ouster clause
  | .pidc1984 => .unqualifiedOnFace      -- s. 9(1)
  | .banksTransfer1974 => .unqualifiedOnFace -- s. 14

/-- Effective removal-of-difficulties **order** sunset in calendar months (`none` = no statutory
sunset). Note:
* `IDBP`: `some 18` reflects `s. 14(2)`'s 18-month automatic repeal cutting off prospective new
  `s. 13` orders (subject to GCA `s. 6` savings for prior orders/accrued rights);
* `PIDC`: `some 12` reflects `s. 12` proviso's `"no such order"` 1-year sunset (without repeating
  `"directives"` from the main clause). -/
def reorgEffectiveRemovalSunsetMonths : ReorgStatute → Option Nat
  | .pidc1984 => some 12         -- s. 12 proviso ("no such order"): 1 year
  | .idbp2011 => some 18         -- s. 13 nominal 24 mo, cut to 18 mo for new orders by s. 14(2)!
  | .rdfcSbfc2001 => some 24     -- s. 13: 2 years
  | .adbp2002 => none            -- s. 11: unbounded
  | .picPrcl2000 => none         -- s. 6: unbounded
  | .banksTransfer1974 => none   -- s. 17: unbounded

/-- Trigger event for repeal of the predecessor statute across the conversion/dissolution laws. -/
inductive PredecessorRepealTrigger where
  | uponIncorporationAndRegistration  -- PIC s. 7 (distinct from dissolution/effective-date triggers; does not rule out same-day vesting)
  | onEffectiveDate                   -- RDFC/SBFC s. 14
  | uponDissolution                   -- IDBP s. 14(1), ADBP s. 12, PIDC s. 7(2)
  | noPredecessorRepealed             -- Banks 1974 (only transfers West Pakistan branches)
  deriving DecidableEq, Repr

def reorgRepealTrigger : ReorgStatute → PredecessorRepealTrigger
  | .picPrcl2000 => .uponIncorporationAndRegistration
  | .rdfcSbfc2001 => .onEffectiveDate
  | .idbp2011 => .uponDissolution
  | .adbp2002 => .uponDissolution
  | .pidc1984 => .uponDissolution
  | .banksTransfer1974 => .noPredecessorRepealed

/-- Relationship to Companies Ordinance, 1984 s. 146 (commencement-of-business certificate):
IDBP s. 5(4) and ADBP s. 4(5) say **`Notwithstanding`** s. 146, whereas RDFC/SBFC s. 5(3) says
**`Without prejudice to`** s. 146! -/
inductive CompaniesOrdS146Relation where
  | notwithstandingS146
  | withoutPrejudiceToS146
  | notMentioned
  deriving DecidableEq, Repr

def reorgS146Relation : ReorgStatute → CompaniesOrdS146Relation
  | .idbp2011 => .notwithstandingS146
  | .adbp2002 => .notwithstandingS146
  | .rdfcSbfc2001 => .withoutPrejudiceToS146
  | .picPrcl2000 => .notMentioned
  | .pidc1984 => .notMentioned
  | .banksTransfer1974 => .notMentioned

/-- **Cross-Reorganization Theorem:** directly contrasts all six reorganization statutes on
employee eligibility, dual stamp-duty vs. registration-fee exemptions, `Notwithstanding` vs.
`Without prejudice to` Companies Ordinance s. 146, good-faith vs. unqualified statutory ousters
(with Constitution Art. 199 surviving all six), effective removal-of-difficulties sunset ordering
(`PIDC 12m < IDBP effective 18m < RDFC 24m < unbounded ADBP/PIC/Banks 1974`), and predecessor
repeal triggers (highlighting PIC s. 7's early repeal upon incorporation). -/
theorem reorg_six_statute_comparison_matrix (s : ReorgStatute) :
    (reorgEmployeeRule .idbp2011 = .permanentAndOneYear ∧
     reorgEmployeeRule .rdfcSbfc2001 = .permanentAndOneYear ∧
     reorgEmployeeRule .adbp2002 = .allInService ∧
     reorgEmployeeRule .picPrcl2000 = .orderSpecified ∧
     reorgEmployeeRule .pidc1984 = .allCorporationAndProjectStaff ∧
     reorgEmployeeRule .banksTransfer1974 = .noEmployeeTransferClause) ∧
    (reorgStampDutyExempt .rdfcSbfc2001 = true ∧ reorgRegistrationFeeExempt .rdfcSbfc2001 = true ∧
     reorgStampDutyExempt .picPrcl2000 = true ∧ reorgRegistrationFeeExempt .picPrcl2000 = true ∧
     reorgStampDutyExempt .idbp2011 = true ∧ reorgRegistrationFeeExempt .idbp2011 = false ∧
     reorgStampDutyExempt .adbp2002 = true ∧ reorgRegistrationFeeExempt .adbp2002 = false ∧
     reorgStampDutyExempt .pidc1984 = false ∧ reorgRegistrationFeeExempt .pidc1984 = false) ∧
    (reorgS146Relation .idbp2011 = .notwithstandingS146 ∧
     reorgS146Relation .adbp2002 = .notwithstandingS146 ∧
     reorgS146Relation .rdfcSbfc2001 = .withoutPrejudiceToS146) ∧
    (reorgOusterScope .adbp2002 = .goodFaithQualified ∧
     reorgOusterScope .picPrcl2000 = .none ∧
     art199ReviewSurvivesOuster (reorgOusterScope s) true true true true true = true) ∧
    (reorgEffectiveRemovalSunsetMonths .pidc1984 = some 12 ∧
     reorgEffectiveRemovalSunsetMonths .idbp2011 = some 18 ∧
     reorgEffectiveRemovalSunsetMonths .rdfcSbfc2001 = some 24 ∧
     reorgEffectiveRemovalSunsetMonths .adbp2002 = none ∧
     reorgRepealTrigger .picPrcl2000 = .uponIncorporationAndRegistration) := by
  cases s <;> decide +kernel

/-! ## 10. Pakistan Banking (Prevention of Default and Evasion of Liabilities) Ordinance, 1947 (Ordinance No. V of 1947) -/

def bd47DefForeignBarText : StatutoryText :=
  { act := "Pakistan Banking (Prevention of Default and Evasion of Liabilities) Ordinance, 1947 (Ordinance No. V of 1947)"
    citation := "Preamble & Section 2(b)"
    pdfFile := bd47Pdf
    pdfPage := 2
    verbatim := "THE PAKISTAN BANKING (PREVENTION OF DEFAULT AND EVASION OF LIABILITIES) ORDINANCE, 1947 | ORDINANCE NO. V | 15th December, 1947 | (b) “Manager” includes the term Agent or Sub-Agent and any other officer having charge of any branch or agency of any bank in Pakistan." }

def bd47ForeignInstructionSearchText : StatutoryText :=
  { act := "Pakistan Banking (Prevention of Default and Evasion of Liabilities) Ordinance, 1947 (Ordinance No. V of 1947)"
    citation := "Sections 3, 4 & 5"
    pdfFile := bd47Pdf
    pdfPage := 3
    verbatim := "3. No Bank to Stop payment of cheques or delivery of deposits under instructions from any Government authority outside Pakistan. No Bank operating in Pakistan shall act on the instructions of a Government or authority other than the Government of Pakistan issued to it direct or through its Head Office outside Pakistan, in regard to stopping of payment of cheques, delivery of securities or things held in safe custody, or in regard to any other banking business in Pakistan, without obtaining the prior approval in writing of an officer appointed by the Federal Government in this behalf. 4. Procedure for demanding explanations and search.___(1) On receiving a complaint that a Bank is wrongfully withholding the payment of a cheque or the delivery of anything held in deposit or safe custody, the Federal Government may by order require the Bank to explain the grounds on which it has withheld or delayed payment of the cheque or delivery of the thing held in deposit or safe custody and to furnish by a date to be specified a true statement of all the assets at the credit of or held in safe custody on behalf of the person concerned. (2) If the Bank refuses or fails to comply with an order made under sub-section (1) of this Section by the date specified or if the Federal Government is not satisfied with the correctness or completeness of the statement submitted thereunder, the Federal Government may authorise any officer of the Federal Government or of a Provincial Government to inspect the books, accounts and other documents of the Bank and to conduct a search of its vaults, coffers and premises which the officer may consider necessary to inspect or search in order to obtain the information required or to verify the statement furnished. (3) An officer authorised in this behalf may enter any premises at any time and if necessary break open any door or lock for the purpose of carrying out the order made under this section. 5. Order to prohibit removal of assets outside Pakistan. While ordering a Bank to furnish a statement under Section 4, the Federal Government may order the Bank not to remove out of * * * Pakistan any thing held in safe custody on behalf of the person referred to in sub-section (1) of section 4 or any documents related thereto." }

/-- Banking Default 1947 s. 3: acting on instructions of a Government or authority other than
the Government of Pakistan (direct or via Head Office outside Pakistan) is lawful ONLY with prior
approval in writing of an officer appointed by the Federal Government. -/
def bd47ActingOnExternalInstructionLawful (isGovtOfPakistanInstruction : Bool)
    (hasPriorWrittenApproval : Bool) : Bool :=
  isGovtOfPakistanInstruction || hasPriorWrittenApproval

/-- Banking Default 1947 `s. 4(1)–(2)`: Federal Government's discretionary power to authorize a
Federal or Provincial officer to inspect books and search vaults/premises is unlocked ONLY IF
(a) a valid prior `s. 4(1)` order was made upon receiving a complaint of wrongful withholding AND
(b) the Bank refused/failed to comply by the specified date OR the Federal Government is not
satisfied with the correctness or completeness of the statement submitted. -/
def bd47SearchAuthorizationTriggered (hasPriorValidS4_1OrderFromComplaint : Bool)
    (compliedBySpecifiedDate : Bool) (fgSatisfiedWithStatement : Bool) : Bool :=
  hasPriorValidS4_1OrderFromComplaint && (!compliedBySpecifiedDate || !fgSatisfiedWithStatement)

/-- Banking Default 1947 `s. 4(1)–(3)`: forced break-open entry of any door or lock requires ALL
of: (1) the `s. 4(1)–(2)` trigger (prior complaint-based `s. 4(1)` order + default/dissatisfaction),
(2) discretionary authorization of an officer by the **Federal Government** under `s. 4(2)`
(`"may authorise"`, NOT a Magistrate — contrast Banks 1974 `s. 8(1)`), AND (3) necessity
(`"if necessary"`) under `s. 4(3)`. -/
def bd47BreakOpenEntryAuthorized (hasPriorValidS4_1OrderFromComplaint : Bool)
    (compliedBySpecifiedDate : Bool) (fgSatisfiedWithStatement : Bool)
    (fgDiscretionaryOfficerAuthorization : Bool) (breakOpenNecessary : Bool) : Bool :=
  bd47SearchAuthorizationTriggered hasPriorValidS4_1OrderFromComplaint compliedBySpecifiedDate
      fgSatisfiedWithStatement &&
    fgDiscretionaryOfficerAuthorization && breakOpenNecessary

/-- Order section under Banking Default 1947 (`ss. 4, 5, 6`) for testing `s. 9` withdrawal or
amendment power. -/
inductive Bd47OrderSection where
  | s4ExplanationOrSearch
  | s5AssetRemovalFreeze
  | s6PaymentOrSeizure
  deriving DecidableEq, Repr

/-- Banking Default 1947 `s. 9`: on sufficient cause being shown, the Federal Government may
withdraw or amend orders made under **`ss. 5 and 6` ONLY** (NOT `s. 4`!). -/
def bd47S9WithdrawalOrAmendmentApplies (sec : Bd47OrderSection)
    (sufficientCauseShown : Bool) : Bool :=
  match sec with
  | .s4ExplanationOrSearch => false
  | .s5AssetRemovalFreeze | .s6PaymentOrSeizure => sufficientCauseShown

/-- Banking Default 1947 `s. 10` literal face scope: bars proceedings `"for anything done or in
good faith intended to be done under this Ordinance"` — notice that on its literal syntax,
`"in good faith"` qualifies *intended* acts (`isCompletedAct = false`), whereas completed acts
(`isCompletedAct = true`) carry no express good-faith qualifier on `s. 10`'s face (subject always
to constitutional writ review under Constitution Art. 199). -/
def bd47S10BarAppliesOnFace (isCompletedAct : Bool) (inGoodFaith : Bool) : Bool :=
  isCompletedAct || inGoodFaith

def bd47SeizureSurplusText : StatutoryText :=
  { act := "Pakistan Banking (Prevention of Default and Evasion of Liabilities) Ordinance, 1947 (Ordinance No. V of 1947)"
    citation := "Section 6(2)(b)–(3)"
    pdfFile := bd47Pdf
    pdfPage := 4
    verbatim := "(b) the seizing of assets of the Bank sufficient to cover the amount of the Bank’s liability as determined under sub-section (1) and the transfer to the person named in the order under sub-section (1) of such part of these assets or so much of their value on realization as will discharge the Bank’s liability to him. (3) If after discharging the liability of the Bank referred to in sub-section (2) above there is a surplus it shall be returned to the Bank after deducting such incidental expenses as may have been incurred by the Federal Government." }

/-- Banking Default 1947 s. 6(3): exact surplus returned to the Bank after realization of seized
assets, discharging `liability`, and deducting Federal Government `incidentalExpenses`. -/
def bd47ReturnedSurplus (realized liability incidentalExpenses : Nat) : Nat :=
  (realized - liability) - incidentalExpenses

/-- Amount actually deducted from the post-liability surplus to cover FG incidental expenses. -/
def bd47DeductedExpenses (realized liability incidentalExpenses : Nat) : Nat :=
  min (realized - liability) incidentalExpenses

/-- **Banking Default 1947 s. 6(3) exact surplus conservation & exhaustion:**
(1) For ALL `expenses`, whenever `liability ≤ realized`, the realized proceeds satisfy exact
    three-way conservation:
    `liability + bd47DeductedExpenses realized liability expenses + bd47ReturnedSurplus realized liability expenses = realized`;
(2) Whenever `liability + expenses ≤ realized`, `liability + expenses + returnedSurplus = realized`;
(3) Whenever `realized ≤ liability + expenses`, `returnedSurplus = 0`. -/
theorem bd47_s6_surplus_conservation (realized liability expenses : Nat) :
    (liability ≤ realized →
      liability + bd47DeductedExpenses realized liability expenses +
        bd47ReturnedSurplus realized liability expenses = realized) ∧
    (liability + expenses ≤ realized →
      liability + expenses + bd47ReturnedSurplus realized liability expenses = realized) ∧
    (realized ≤ liability + expenses →
      bd47ReturnedSurplus realized liability expenses = 0) := by
  have hcase2 : liability + expenses ≤ realized →
      liability + expenses + bd47ReturnedSurplus realized liability expenses = realized := by
    intro hle
    have hli : liability ≤ realized := Nat.le_trans (z_le_add_right liability expenses) hle
    have hsub1 : realized - liability + liability = realized := z_sub_add_cancel hli
    have hexp : expenses ≤ realized - liability := by
      apply z_le_of_add_le_add_right (c := liability)
      rw [hsub1, Nat.add_comm expenses liability]
      exact hle
    have hsub2 : (realized - liability) - expenses + expenses = realized - liability :=
      z_sub_add_cancel hexp
    show liability + expenses + ((realized - liability) - expenses) = realized
    rw [Nat.add_comm (liability + expenses) ((realized - liability) - expenses)]
    rw [Nat.add_comm liability expenses]
    rw [← z_add_assoc ((realized - liability) - expenses) expenses liability]
    rw [hsub2, hsub1]
  have hcase3 : realized ≤ liability + expenses →
      bd47ReturnedSurplus realized liability expenses = 0 := by
    intro hle
    show (realized - liability) - expenses = 0
    by_cases hli : liability ≤ realized
    · have hexp : realized - liability ≤ expenses := by
        apply z_le_of_add_le_add_right (c := liability)
        rw [z_sub_add_cancel hli, Nat.add_comm expenses liability]
        exact hle
      exact z_sub_eq_zero_of_le hexp
    · have hlt : realized < liability := Nat.lt_of_not_ge hli
      rw [z_sub_eq_zero_of_le (Nat.le_of_lt hlt)]
      exact Nat.zero_sub expenses
  refine ⟨?_, hcase2, hcase3⟩
  intro hli
  show liability + min (realized - liability) expenses + ((realized - liability) - expenses) = realized
  rw [Nat.min_def]
  by_cases hrem : realized - liability ≤ expenses
  · rw [if_pos hrem, z_sub_eq_zero_of_le hrem, Nat.add_zero, Nat.add_comm liability (realized - liability)]
    exact z_sub_add_cancel hli
  · rw [if_neg hrem]
    have hexp : expenses ≤ realized - liability := Nat.le_of_lt (Nat.lt_of_not_ge hrem)
    have hle : liability + expenses ≤ realized := by
      have h1 : expenses + liability ≤ realized - liability + liability :=
        Nat.add_le_add_right hexp liability
      rw [z_sub_add_cancel hli, Nat.add_comm expenses liability] at h1
      exact h1
    exact hcase2 hle

def bd47ServicePenaltyBarText : StatutoryText :=
  { act := "Pakistan Banking (Prevention of Default and Evasion of Liabilities) Ordinance, 1947 (Ordinance No. V of 1947)"
    citation := "Sections 7, 8, 9 & 10"
    pdfFile := bd47Pdf
    pdfPage := 4
    verbatim := "7. Service of Orders under Section 4, 5 or 6. An order under Sections 4, 5 or 6 may be served on the Manager by delivery at the office of the Bank. If service of the order is refused or any attempt is made to avoid it, the order may be affixed on the premises of the Bank in the presence of two witnesses and the order shall then be deemed to have been duly served. 8. Penalties. If the Manager of a Bank: (a) fails to comply with an order to furnish a statement under Section 4 or if he furnishes a statement which he knows to be false in any material particular; or (b) refuses to allow, or fails to afford, reasonable facilities to an Officer authorised under Section 4; or (c) having been served with or having knowledge or information of an order under Section 5 conceals, removes or allows to be removed out of * * * Pakistan in contravention of that order anything held in deposit or safe custody; or (d) fails to make payment or effect delivery by the specified date in compliance with an order issued under Section 6 ; he shall be punishable with imprisonment which may extend to three years or with fine or with both. 9. Withdrawal or amendment of orders under Sections 5 and 6. On sufficient cause being shown the Federal Government may withdraw or amend all or any of the orders made under Sections 5 and 6 of this Ordinance. 10. Bar of legal proceedings. No suit, prosecution or other legal proceedings shall lie against any person or against the Federal Government for anything done or in good faith intended to be done under this Ordinance." }

/-- Banking Default 1947 s. 7: personal delivery to the Manager at the Bank office constitutes
valid service; substituted affixation on Bank premises is valid ONLY if delivery was refused or
avoided AND affixation occurs in the presence of at least `2` witnesses. -/
def bd47OrderDulyServed (deliveredToManagerAtOffice : Bool) (serviceRefusedOrAvoided : Bool)
    (affixedOnPremises : Bool) (witnessCount : Nat) : Bool :=
  deliveredToManagerAtOffice ||
    (serviceRefusedOrAvoided && affixedOnPremises && decide (2 ≤ witnessCount))

/-- Predicate breach kind tested under Banking Default 1947 s. 8 (highlighting the genuine
statutory gap: a bare `s. 3` violation is NOT among clauses (a)–(d) of `s. 8`!). -/
inductive Bd47BreachKind where
  | s3ForeignInstructionOnly
  | s4StatementDefaultOrKnownFalse
  | s4RefuseInspectionFacilities
  | s5RemovalWithServiceOrKnowledge
  | s6PaymentOrDeliveryDefault
  deriving DecidableEq, Repr

/-- Banking Default 1947 s. 8: criminal liability attaches ONLY to `"the Manager of a Bank"` and
ONLY for breaches (a)–(d) of ss. 4, 5, or 6 (NOT a bare breach of s. 3!). -/
def bd47ManagerCriminalLiability (isManagerOfBank : Bool) (breach : Bd47BreachKind) : Bool :=
  if !isManagerOfBank then false
  else
    match breach with
    | .s3ForeignInstructionOnly => false
    | .s4StatementDefaultOrKnownFalse
    | .s4RefuseInspectionFacilities
    | .s5RemovalWithServiceOrKnowledge
    | .s6PaymentOrDeliveryDefault => true

/-- Banking Default 1947 s. 8 punishment band: up to `36` months (`3 years`) imprisonment
(description unstated), OR uncapped fine (PPC s. 63 / GCA s. 25), OR both. -/
def bd47PenaltyBand : SentenceBand :=
  { maxMonths := 36
    maxFine := none
    description := .unstated
    mode := .eitherOrBoth }

/-- **Banking Default 1947 `ss. 3, 4, 7, 8, 9 & 10` rules (including the proven `s. 3` penalty gap):**
1. External foreign instructions require prior written FG-officer approval (`s. 3`);
2. `s. 4(1)–(3)` search/break-open cascade requires a prior complaint-based `s. 4(1)` order,
   default/dissatisfaction, discretionary FG officer authorization (`s. 4(2)`), AND necessity for
   forced entry (`s. 4(3)`);
3. `s. 7` substituted affixation requires refusal/avoidance AND `≥ 2` witnesses (`1` witness fails);
4. `s. 8` reaches ONLY the Manager on clauses (a)–(d) (leaving bare `s. 3` unpenalized by `s. 8`),
   rejects `(0, 0)`, caps imprisonment at `36` months, and enforces PPC `s. 63` on uncapped fines;
5. `s. 9` withdrawal/amendment covers `ss. 5 and 6` orders ONLY (NOT `s. 4`), and `s. 10` qualifies
   intended acts by `"in good faith"` on its face. -/
theorem bd47_service_search_and_s8_penalty_rules :
    (bd47ActingOnExternalInstructionLawful false false = false ∧
     bd47ActingOnExternalInstructionLawful false true = true ∧
     bd47SearchAuthorizationTriggered false false false = false ∧
     bd47SearchAuthorizationTriggered true true true = false ∧
     bd47SearchAuthorizationTriggered true true false = true ∧
     bd47SearchAuthorizationTriggered true false true = true ∧
     bd47BreakOpenEntryAuthorized true false true false true = false ∧
     bd47BreakOpenEntryAuthorized true false true true false = false ∧
     bd47BreakOpenEntryAuthorized true false true true true = true) ∧
    (bd47S9WithdrawalOrAmendmentApplies .s4ExplanationOrSearch true = false ∧
     bd47S9WithdrawalOrAmendmentApplies .s5AssetRemovalFreeze true = true ∧
     bd47S9WithdrawalOrAmendmentApplies .s6PaymentOrSeizure true = true ∧
     bd47S9WithdrawalOrAmendmentApplies .s6PaymentOrSeizure false = false ∧
     bd47S10BarAppliesOnFace false false = false ∧
     bd47S10BarAppliesOnFace false true = true ∧
     bd47S10BarAppliesOnFace true false = true) ∧
    (bd47OrderDulyServed true false false 0 = true ∧
     bd47OrderDulyServed false true true 1 = false ∧
     bd47OrderDulyServed false true true 2 = true ∧
     bd47OrderDulyServed false false true 5 = false) ∧
    (bd47ManagerCriminalLiability true .s3ForeignInstructionOnly = false ∧
     bd47ManagerCriminalLiability true .s6PaymentOrDeliveryDefault = true ∧
     bd47ManagerCriminalLiability false .s6PaymentOrDeliveryDefault = false) ∧
    (sentenceLawful bd47PenaltyBand 0 .simple 0 true = false ∧
     sentenceLawful bd47PenaltyBand 36 .rigorous 10000 true = true ∧
     sentenceLawful bd47PenaltyBand 37 .simple 0 true = false ∧
     sentenceLawful bd47PenaltyBand 0 .simple 10000 false = false) := by
  decide +kernel

/-- **Banking Default 1947 s. 7 parametric two-witness substituted-service threshold:**
whenever delivery is refused/avoided and the order is affixed on Bank premises, service is
deemed due iff `2 ≤ witnessCount`. -/
theorem bd47_s7_two_witness_threshold (w : Nat) :
    (2 ≤ w → bd47OrderDulyServed false true true w = true) ∧
    (w < 2 → bd47OrderDulyServed false true true w = false) := by
  refine ⟨?_, ?_⟩
  · intro hw
    show (false || (true && true && decide (2 ≤ w))) = true
    rw [decide_eq_true hw]
    rfl
  · intro hw
    show (false || (true && true && decide (2 ≤ w))) = false
    rw [decide_eq_false (Nat.not_le_of_gt hw)]
    rfl

/-! ## 11. West Pakistan Undesirable Companies Ordinance, 1959 (PDF: W.P. Ordinance No. XXII of 1959)

Primary-source note: the official Pakistan Code PDF prints **`WEST PAKISTAN ORDINANCE No. XXII OF
1959`** (`[22nd April, 1959]`), not `W.P. Ord. X of 1959`. Notice `s. 12`'s strictly disjunctive
rule-breach penalty (`≤ 3 months` OR `≤ Rs. 1,000`, NO `"or with both"`). -/

def uc59DefText : StatutoryText :=
  { act := "West Pakistan Undesirable Companies Ordinance, 1959 (PDF: W.P. Ordinance No. XXII of 1959)"
    citation := "Preamble, Section 1 & Section 2(1)(b)"
    pdfFile := uc59Pdf
    pdfPage := 2
    verbatim := "WEST PAKISTAN ORDINANCE No. XXII OF 1959. | 22nd April, 1959 | 1. Short Title, and extent. (1) This Ordinance may be called the West Pakistan Undesirable Companies Ordinance, 1959. (2) It extends to the whole of the Province of Wes Pakistan, except the Tribal Areas. | (b) “specified purpose” means the promotion or the carrying on of any scheme or business except the business authorised and carried on under the provisions of the Insurance Act, 1938 (V of 1938), by whatever name called, whereby, in return for a deposit or contribution, whether periodically or otherwise, of a sum of money in cash or by means of coupons, certificates, tickets or other documents, payment, at future date or dates of money or grant of property, right or benefit, directly or indirectly, and whether with or without any other right or benefit, determined by chance or lottery or any other like manner, is assured or promised;" }

def uc59CommencementDate : Date := ⟨1959, 4, 22⟩

/-- W.P. Undesirable Companies Ord. 1959 s. 2(1)(b): a scheme falls within `"specified purpose"`
iff in return for a deposit/contribution it promises a future monetary/property/benefit return
determined by chance, lottery, or like manner, AND is NOT business authorized and carried on
under the Insurance Act, 1938. -/
def uc59IsSpecifiedPurpose (depositOrContribution : Bool)
    (futureBenefitByChanceOrLottery : Bool) (authorizedInsuranceActBusiness : Bool) : Bool :=
  depositOrContribution && futureBenefitByChanceOrLottery && !authorizedInsuranceActBusiness

def uc59ProhibitionExistingText : StatutoryText :=
  { act := "West Pakistan Undesirable Companies Ordinance, 1959 (PDF: W.P. Ordinance No. XXII of 1959)"
    citation := "Section 2(1)(c), Section 3 & Section 4"
    pdfFile := uc59Pdf
    pdfPage := 3
    verbatim := "(c) “undesirable company” means a company, which, with objects and business confined to the Province of West Pakistan, is registered under the Companies Act, 1913 (VII of 1913), and carries on business for a specified purpose or for purposes which, among others, include a specified purpose and includes a company, association or other body of individuals which carries on business for a specified purpose or for purposes which, among others, include a specified purpose. | 3. Registration of undesirable companies prohibited. (1) Notwithstanding anything in the Companies Act, 1913 (VII of 1913), or in any other law for the time being in force, no association or other body of individuals which, with objects and business confined to the Province of West Pakistan, carries or intends to carry on business for a specified purpose or for purposes which, among others, include a specified purpose, shall on and after the commencement of this Ordinance, be registered under the Companies Act, 1913 (VII of 1913). (2) Registration in contravention of sub-section (1) shall be void. (3) Notwithstanding anything contained in any other law for the time being in force, no company, association or other body of individuals, with objects and business confined to the Province of West Pakistan, shall carry on, or shall be formed to carry on, business for a specified purpose or for purposes which, among others, include a specified purpose. (4) Any person who forms or associates himself in the formation of, a company, association or other body of individuals in contravention of sub-section (3) and every officer or agent of a company, association or other body of individuals which carries on business in contravention of the said subsection shall be punished with imprisonment for a term which may extend to three years or with fine or with both. 4. Existing undesirable Companies to cease functioning. (1) Every undesirable company existing immediately before the commencement of this Ordinance shall, on such commencement, cease to function and, notwithstanding anything in the Companies Act, 1913 (VII of 1913) or in any other law for the time being in force, shall be wound up and dissolved in the manner provided in this Ordinance. (2) Any transaction with an undesirable company or with any officer or agent acting for or on behalf of such company shall be void. (3) Any officer or agent acting for or on behalf of any such company who, on or after the commencement of this Ordinance, carries on or attempts to carry on the business of the company shall be punished with imprisonment for a term which may extend to three years or with fine or with both." }

/-- W.P. Ord. XXII of 1959 `s. 1(2)` & `s. 2(1)(c)`: an entity is an **`"undesirable company"`**
ONLY IF it operates within the territorial extent of the Ordinance (**West Pakistan excluding the
Tribal Areas**, `s. 1(2)`), **actually carries on business** (`"carries on business"` — distinct
from an association that merely intends to do so!), AND its business is for a specified purpose or
for purposes which include even ONE specified purpose (mixed-purpose capture). -/
def uc59IsUndesirableCompany (inWestPakistanExcludingTribalAreas : Bool)
    (actuallyCarriesOnBusiness : Bool) (includesAnySpecifiedPurpose : Bool) : Bool :=
  inWestPakistanExcludingTribalAreas && actuallyCarriesOnBusiness && includesAnySpecifiedPurpose

/-- W.P. Ord. XXII of 1959 `s. 1(2)` & `s. 3(1)–(2)`: post-commencement registration under the
Companies Act, 1913 is prohibited (and void under `s. 3(2)`) for any association/body within West
Pakistan (excluding Tribal Areas) whose objects and business are confined to West Pakistan and
which **carries OR intends to carry on** business for purposes including a specified purpose.
Critically, an association that merely *intends* (not yet carrying on business) is barred from
registering under `s. 3(1)` without yet being an `"undesirable company"` under `s. 2(1)(c)`! -/
def uc59RegistrationBarredUnderS3 (inWestPakistanExcludingTribalAreas : Bool)
    (objectsAndBusinessConfinedToWestPakistan : Bool)
    (carriesOrIntendsToCarryOnBusiness : Bool)
    (includesAnySpecifiedPurpose : Bool) : Bool :=
  inWestPakistanExcludingTribalAreas && objectsAndBusinessConfinedToWestPakistan &&
    carriesOrIntendsToCarryOnBusiness && includesAnySpecifiedPurpose

/-- W.P. Ord. XXII of 1959 `s. 4(2)`: whether a transaction is **voided by `s. 4(2)`** — true iff
entered directly with an undesirable company OR with an officer/agent of an undesirable company
**acting in a representative capacity** (`"acting for or on behalf of such company"`). Purely
personal transactions of an officer do NOT trigger `s. 4(2)`. -/
def uc59TransactionVoidUnderS4_2 (counterpartyIsUndesirableCompany : Bool)
    (counterpartyIsOfficerOrAgentOfUndesirableCompany : Bool)
    (officerActingInRepresentativeCapacity : Bool) : Bool :=
  counterpartyIsUndesirableCompany ||
    (counterpartyIsOfficerOrAgentOfUndesirableCompany && officerActingInRepresentativeCapacity)

/-- W.P. Ord. XXII of 1959 `s. 4(2)` non-voidance check: returns `true` ONLY to indicate that
`s. 4(2)` does **not** void the transaction (NOT claiming validity under unrelated statutes such as
the Contract Act, 1872!). -/
def uc59TransactionNotVoidedByS4_2 (counterpartyIsUndesirableCompany : Bool)
    (counterpartyIsOfficerOrAgentOfUndesirableCompany : Bool)
    (officerActingInRepresentativeCapacity : Bool) : Bool :=
  !(uc59TransactionVoidUnderS4_2 counterpartyIsUndesirableCompany
      counterpartyIsOfficerOrAgentOfUndesirableCompany officerActingInRepresentativeCapacity)

def uc59PreservationStatementText : StatutoryText :=
  { act := "West Pakistan Undesirable Companies Ordinance, 1959 (PDF: W.P. Ordinance No. XXII of 1959)"
    citation := "Sections 5(2)–(3), 6 & 7"
    pdfFile := uc59Pdf
    pdfPage := 4
    verbatim := "(2) Until such time as the official liquidator appointed under section 7 takes into his custody or under his control all the books, documents and assets of the company, including actionable claims to which the company is or appears to be entitled, every officer and agent acting for or on behalf of the company shall preserve all such books, documents, assets, property, effects and claims and shall be jointly and severally liable for any loss or damage. (3) Any person who, with intent to evade the provisions of this Ordinance, conceals, destroys, mutilates or defaces any books, documents, assets, property, effects or claims or knowingly allows such concealment, destruction, mutilation or defacement to be caused, shall, without prejudice to any liability to which he may be subject under sub-section (2), be punished with imprisonment for a term which may extend to three years or with fine or with both. 6. Statement of assets, etc., to be submitted to registrar. (1) Within three days of the commencement of this Ordinance, or within such period as the registrar may allow, the manager of an undesirable company shall submit to the registrar a statement showing the assets and liabilities of the company. (2) Any one who contravenes the provisions of sub-section (1) shall be punished with imprisonment for a term which may extend to one year or with fine or with both. 7. Winding up undesirable companies. (1) As soon as may be after receipt of the statement submitted under sub-section (1) of section 6, the registrar shall make a petition to the court for winding up the company, and thereupon the court shall make an order for the winding up of the company and shall appoint an official liquidator for such winding up." }

/-- W.P. Ord. XXII of 1959 `s. 6(1)`: statement of assets and liabilities must be submitted within
`3` calendar days of commencement (`22 April 1959` → `25 April 1959`), OR within such period as
the registrar may allow (`max 3 d` days from commencement, preserving the statutory 3-day floor;
assumes the registrar's office is open on the final day, as provincial General Clauses office-
closure rules lie outside the Central GCA 1897 overlay). -/
def uc59StatementTimely (submissionDate : Date) (registrarAllowedDays : Option Nat) : Bool :=
  let limit := match registrarAllowedDays with
    | none => 3
    | some d => max 3 d
  withinCalendarDays uc59CommencementDate submissionDate limit

def uc59SearchCognizanceRulesText : StatutoryText :=
  { act := "West Pakistan Undesirable Companies Ordinance, 1959 (PDF: W.P. Ordinance No. XXII of 1959)"
    citation := "Sections 9(4), 10, 11 & 12"
    pdfFile := uc59Pdf
    pdfPage := 5
    verbatim := "(4) Whoever fails to comply with any direction given under sub-section (1) or sub-section (2) shall be punished with imprisonment for a term which may extend to six months or with fine or with both. 10. Offence to be cognizable. Notwithstanding anything contained in the Code of Criminal Procedure, 1898 (V of 1898), any offence under this Ordinance shall be cognizable. 11. Cognizance by court with the consent of registrar. No court shall take cognizance of any offence under this Ordinance except with the previous consent in writing of the registrar. 12. Power to make rules. The Provincial Government may make rules to carry out the purposes of this Ordinance, and such rules may provide that the breach of any of them shall be punishable with imprisonment for a term not exceeding three months or with fine not exceeding one thousand rupees." }

/-- W.P. Ord. XXII of 1959 ss. 10–11 **cognizability vs. court-cognizance split**:
* Every offence is **cognizable** by police (`true`, overriding CrPC 1898);
* Yet **no court may take cognizance** without the **previous consent in writing of the
  registrar** (`hasPriorWrittenRegistrarConsent = true`). -/
def uc59OffenceCognizableByPolice : Bool := true

def uc59CourtMayTakeCognizance (hasPriorWrittenRegistrarConsent : Bool) : Bool :=
  hasPriorWrittenRegistrarConsent

/-- Four-tier **primary / substantive** punishment ladder of W.P. Ordinance XXII of 1959:
1. `ss. 3(4), 4(3), 5(3)`: `≤ 36` months (`3 years`), OR uncapped fine (PPC s. 63), OR both;
2. `s. 6(2)`: `≤ 12` months (`1 year`), OR uncapped fine (PPC s. 63), OR both;
3. `s. 9(4)`: `≤ 6` months, OR uncapped fine (PPC s. 63), OR both;
4. `s. 12` (rule-making **enabling ceiling**): `≤ 3` months OR `≤ Rs. 1,000` — **`eitherOnly` for
   primary/substantive sentences (NO `"or with both"`!)**, operative ONLY where a Provincial
   Government penal rule actually prescribes punishment for breaching the rule (contingent
   imprisonment in default of fine payment under PPC `s. 64` is separate). -/
def uc59BandMajor : SentenceBand :=
  { maxMonths := 36, maxFine := none, description := .unstated, mode := .eitherOrBoth }

def uc59BandStatement : SentenceBand :=
  { maxMonths := 12, maxFine := none, description := .unstated, mode := .eitherOrBoth }

def uc59BandDirection : SentenceBand :=
  { maxMonths := 6, maxFine := none, description := .unstated, mode := .eitherOrBoth }

def uc59BandRuleBreach : SentenceBand :=
  { maxMonths := 3, maxFine := some 1000, description := .unstated, mode := .eitherOnly }

/-- W.P. Ord. XXII of 1959 `s. 12`: `s. 12` is a **rule-making enabling ceiling**, NOT a direct
self-executing offence penalty! A substantive sentence for a rule breach is authorized ONLY IF
(a) Provincial Government rules actually prescribe a penalty for breaching that rule
(`penalRulePrescribed = true`) AND (b) the substantive sentence falls within `uc59BandRuleBreach`
(`≤ 3` months OR `≤ Rs. 1,000`, strictly `eitherOnly`). -/
def uc59RuleBreachSentenceAuthorized (penalRulePrescribed : Bool)
    (months : Nat) (k : ImprisonmentKind) (fine : Nat) (fineNotExcessive : Bool) : Bool :=
  penalRulePrescribed && sentenceLawful uc59BandRuleBreach months k fine fineNotExcessive

/-- **W.P. Undesirable Companies Ordinance, 1959 (W.P. Ord. XXII of 1959) comprehensive rules:**
1. Insurance Act, 1938 business is carved out from `"specified purpose"`, while non-insurance
   lottery/chance deposit schemes are captured;
2. Territorial extent (`s. 1(2)`, excluding Tribal Areas) & `s. 3(1)` vs. `s. 2(1)(c)` distinction:
   an association merely intending to carry on a specified purpose is barred from registering under
   `s. 3(1)` yet is NOT yet an `"undesirable company"` under `s. 2(1)(c)`; under `s. 4(2)`, a
   transaction with an officer in a representative capacity is void, while a purely personal-
   capacity transaction is NOT voided by `s. 4(2)`;
3. `s. 6(1)` 3-day statement clock closes on `25 April 1959` (`26 April` late unless registrar
   allows a longer period; `some 1` cannot shorten the statutory 3-day floor);
4. `ss. 10–11` split: police arrest is cognizable, yet court cognizance fails without registrar's
   previous written consent;
5. **Four-tier substantive-penalty ladder & `s. 12` rule-making enabling ceiling:** `36 > 12 > 6 > 3`
   months; `s. 12` authorizes NO punishment without an actual penal rule (`penalRulePrescribed`),
   and even with a penal rule, cumulative **substantive** imprisonment + fine is STRICTLY UNLAWFUL
   (`1 month` + `Rs. 1` fails), while `3 months` alone or `Rs. 1,000` alone is within the ceiling. -/
theorem uc59_prohibition_clock_cognizance_and_penalty_ladder :
    (uc59IsSpecifiedPurpose true true true = false ∧
     uc59IsSpecifiedPurpose true true false = true ∧
     uc59IsUndesirableCompany false true true = false ∧
     uc59IsUndesirableCompany true false true = false ∧
     uc59RegistrationBarredUnderS3 true true true true = true ∧
     uc59RegistrationBarredUnderS3 false true true true = false ∧
     uc59IsUndesirableCompany true true true = true ∧
     uc59TransactionVoidUnderS4_2 (uc59IsUndesirableCompany true true true) false false = true ∧
     uc59TransactionNotVoidedByS4_2 false true true = false ∧
     uc59TransactionNotVoidedByS4_2 false true false = true) ∧
    (uc59StatementTimely ⟨1959, 4, 21⟩ none = false ∧
     uc59StatementTimely ⟨1959, 4, 25⟩ none = true ∧
     uc59StatementTimely ⟨1959, 4, 25⟩ (some 1) = true ∧
     uc59StatementTimely ⟨1959, 4, 26⟩ none = false ∧
     uc59StatementTimely ⟨1959, 4, 29⟩ (some 7) = true) ∧
    (uc59OffenceCognizableByPolice = true ∧
     uc59CourtMayTakeCognizance false = false ∧
     uc59CourtMayTakeCognizance true = true) ∧
    (sentenceLawful uc59BandMajor 36 .simple 50000 true = true ∧
     sentenceLawful uc59BandStatement 12 .simple 5000 true = true ∧
     sentenceLawful uc59BandStatement 13 .simple 0 true = false ∧
     sentenceLawful uc59BandDirection 6 .simple 1000 true = true ∧
     sentenceLawful uc59BandDirection 7 .simple 0 true = false ∧
     uc59RuleBreachSentenceAuthorized false 1 .simple 0 true = false ∧
     uc59RuleBreachSentenceAuthorized false 0 .simple 500 true = false ∧
     uc59RuleBreachSentenceAuthorized true 3 .simple 0 true = true ∧
     uc59RuleBreachSentenceAuthorized true 0 .simple 1000 true = true ∧
     uc59RuleBreachSentenceAuthorized true 0 .simple 1001 true = false ∧
     uc59RuleBreachSentenceAuthorized true 1 .simple 1 true = false ∧
     uc59RuleBreachSentenceAuthorized true 0 .simple 0 true = false) := by
  decide +kernel

/-- **W.P. Ord. XXII of 1959 `s. 12` parametric disjunctive-only substantive-sentence rule:** for
ANY positive substantive imprisonment term `m > 0` and ANY positive fine `f > 0`, a cumulative
primary/substantive sentence is unlawful under `s. 12` (`eitherOnly` — no `"or with both"`, even
when a penal rule is prescribed; contingent imprisonment in default of fine payment under PPC
`s. 64` is separate). -/
theorem uc59_s12_never_cumulative (prescribed : Bool) (m f : Nat) (hm : 0 < m) (hf : 0 < f)
    (k : ImprisonmentKind) (ne : Bool) :
    uc59RuleBreachSentenceAuthorized prescribed m k f ne = false := by
  show (prescribed && sentenceLawful uc59BandRuleBreach m k f ne) = false
  rw [(sentenceMode_separation uc59BandRuleBreach m f hm hf k ne).1 rfl, z_and_false_right]

/-! ## 12. Multi-unit Co-operative Societies Act, 1942 (Act No. VI of 1942) & Cross-Regulatory Synthesis

Primary-source note: the official Pakistan Code PDF of Act VI of 1942 contains **only sections
1, 2, 3, 3A (added by Ord. V of 1979), 4, 5, and 6** — Pakistan's Act does NOT contain the
post-1956 Indian States-Reorganisation reconstitution/amalgamation scheme sections (`ss. 5A–5D`).
All rules below formalize the exact Pakistani statutory text, including the proven `s. 5`/`s. 3A(2)`
drafting gap. -/

def mucs42ScopeAndS2Text : StatutoryText :=
  { act := "Multi-unit Co-operative Societies Act, 1942 (Act No. VI of 1942)"
    citation := "Preamble, Section 1 & Section 2(1)–(2)"
    pdfFile := mucs42Pdf
    pdfPage := 2
    verbatim := "THE MULTI-UNIT CO-OPERATIVE SOCIETIES ACT, 1942 | ACT NO. VI | 2nd March, 1942 | (3) It applies to all co-operative societies with objects not confined to one Province incorporated before the commencement of this Act under the Co-operative Societies Act, 1912, (II of 1912), or under any Act relating to co-operative societies in force in any Province, and to all co-operative societies with objects not confined to one Province to be incorporated after the commencement of this Act. 2. Co-operative societies to which this Act applies registered before commencement of this Act.-(1) A co-operative society to which this Act applies which has been registered in any Province under the law relating to co-operative societies in force in that Province shall be deemed in any other Province to which its objects extend to be duly registered in that other Province under the law there in force relating to co-operative societies, but shall, save as provided in sub-sections (2) and (3), be subject for all the purposes of registration, control and dissolution to the law relating to co-operative societies in force for the time being in the Province in which it is actually registered. (2) Where any such co-operative society has established before the commencement of this Act or establishes after the commencement of this Act a branch or place of business in a Province other than that in which it is actually registered, it shall, within six months from the commencement of this Act or the date of establishment of the branch or place of business, as the case may be, furnish the Registrar of Co-operative Societies of the Province in which such branch or place of business is situated a copy of its registered bye-laws, and shall at any time it is required to do so by the said Registrar submit any returns and supply any information which the said Registrar might require to be submitted or supplied to him by a co-operative society actually registered in that Province." }

def mucs42CommencementDate : Date := ⟨1942, 3, 2⟩

/-- Multi-unit Co-operative Societies Act 1942 `ss. 1(3)` & `3A(1)`: applies to co-operative
societies with objects **not confined to one Province** — namely either (a) objects extending to
`2` or more Provinces, OR (b) objects extending to the **Federal Capital** and at least `1`
Province (a society confined solely to 1 Province, or solely to the Federal Capital with `0`
Provinces, falls outside the Act). -/
def mucs42ActApplies (inFederalCapital : Bool) (provincesOfObjects : Nat) : Bool :=
  decide (2 ≤ provincesOfObjects) || (inFederalCapital && decide (1 ≤ provincesOfObjects))

def mucs42PostAndFedCapText : StatutoryText :=
  { act := "Multi-unit Co-operative Societies Act, 1942 (Act No. VI of 1942)"
    citation := "Sections 2(3), 3(1)–(3) & 3A(1)"
    pdfFile := mucs42Pdf
    pdfPage := 3
    verbatim := "(3) The Registrar of Co-operative Societies of the Province in which a branch or place of business such as is referred to in sub-section (2) is situated may exercise in respect of that branch or place of business any powers of audit and of inspection which he might exercise in respect of a co-operative society actually registered in the Province. 3. Co-operative societies to which this Act applies registered after commencement of this Act.-(1) A society which might, if its objects were confined to one Province, be registered as a co-operative society in any Province under the law relating to co-operative societies in force in that Province, shall, notwithstanding that its objects are not confined to the Province in which its principal place of business is to be situated, be deemed for the purposes of registration as a co-operative society to be situated wholly in that Province, and may be registered by the Registrar of Co-operative Societies of that Province in accordance with the law relating to co-operative societies for the time being in force in that Province, and if so registered shall be deemed in any other Province to which its objects extend to be duly registered in that other Province under the law there in force relating to co-operative societies but shall, save as provided in sub-sections (2) and (3), be subject for all the purposes of registration, control and dissolution to the law relating to co-operative societies in force for the time being in the Province in which it is actually registered. | 3A. Co-operative Societies to which this Act applies registered in the Federal Capital.-(1) A society which might, if its objects were confined to the Federal Capital, be registered as a co-operative society in the Federal Capital under the law relating to co-operative societies in force therein, shall, notwithstanding that its objects are not confined to the Federal Capital, be deemed for the purpose of registration as a co-operative society to be situated wholly in the Federal Capital, and may be registered, in accordance with the law relating to co-operative societies for the time being in force in the Federal Capital, by the Registrar of Co-operative Societies of the Federal Capital appointed by the Federal Government, and if so registered shall be deemed in any Province to which its objects extend to be duly registered in that Province under the law there in force relating to co-operative societies but shall, save as provided in sub-sections (2) and (3), be subject for all the purposes of registration, control and dissolution to the law relating to co-operative societies in force for the time being in the Federal Capital, reference in that law to “Registrar” being construed as a reference to the said Registrar of Co-operative Societies appointed by the Federal Government." }

/-- Regulatory power exercised over a multi-unit co-operative society. -/
inductive CoopRegulatoryPower where
  | registrationControlOrDissolution
  | branchAuditOrInspection
  | branchReturnsAndInformationDemand
  deriving DecidableEq, Repr

/-- Whether a **host-Province Registrar** (where a branch exists, not the home jurisdiction of
actual registration) may exercise `power` under `ss. 2(1)–(3), 3(1)–(3), and 3A(1)–(3)`:
authorized to **audit and inspect** the branch (`sub-s. (3)`) AND to **demand returns and
information at any time** (`sub-s. (2)`), but NEVER general `registrationControlOrDissolution`
(`sub-s. (1)`). -/
def mucs42HostRegistrarAuthorized : CoopRegulatoryPower → Bool
  | .branchAuditOrInspection => true
  | .branchReturnsAndInformationDemand => true
  | .registrationControlOrDissolution => false

/-- Branch bye-laws filing clock under `ss. 2(2), 3(2), and 3A(2)`: `within six months` from
commencement (`2 March 1942` for pre-existing branches under `s. 2(2)`) or from branch
establishment date, overlaid with **General Clauses Act, 1897 `s. 10(1)`**:
* `nextOpenDayIfLastDayClosed = none` (Registrar's office open on the final day): timely iff
  `triggerDate ≤ filingDate ≤ triggerDate.addMonths 6`;
* `nextOpenDayIfLastDayClosed = some reopenDate` (Registrar's office closed on the final day and
  next open on `reopenDate`): filing on `reopenDate` is timely under GCA `s. 10(1)`! -/
def mucs42ByeLawsFilingTimely (triggerDate filingDate : Date)
    (nextOpenDayIfLastDayClosed : Option Date) : Bool :=
  timelyWithReopen triggerDate (Date.addMonths triggerDate 6) filingDate nextOpenDayIfLastDayClosed

def mucs42CentralRegPenaltyText : StatutoryText :=
  { act := "Multi-unit Co-operative Societies Act, 1942 (Act No. VI of 1942)"
    citation := "Sections 3A(2)–(3), 4 & 5"
    pdfFile := mucs42Pdf
    pdfPage := 4
    verbatim := "(2) Where any such co-operative society establishes a branch or place of business in any Province, it shall within six months from the date of establishment of the branch or place of business furnish to the Registrar of Co-operative Societies of the Province in which such branch or place of business is situated a copy of its registered bye-laws, and shall at any time it is required to do so by the said Registrar submit any returns and supply any information which the said Registrar might require to be submitted or supplied to him by a co-operative society actually registered in that Province. | 4. Appointment and powers of Central Registrar of Co-operative Societies.-(1) The Central Government may, if it thinks fit, appoint a Central Registrar of Co-operative Societies. (2) The Central Registrar of Co-operative Societies, if appointed, shall exercise in respect of any co-operative society to which this Act applies, to the exclusion of Provincial Registrars, the powers and functions exercisable by the Registrar of Co-operative Societies of the Province in which such society is actually registered. 5. Penalty for failure to furnish information required under this Act. If any co-operative society fails to furnish the information which it is required to furnish by or under sub-section (2) of section 2 or sub-section (2) of section 3, or to submit any return required to be submitted under either of those sub-sections, the society, and any officer or member of the society responsible for the failure, shall each be liable to fine which may extend to fifty rupees, and the registration of the society may, at the discretion of the Registrar of Co-operative Societies of the Province in which the society is actually registered, be cancelled." }

/-- Registration origin of a multi-unit co-operative society under `ss. 2, 3, or 3A`. -/
inductive MucsRegistrationOrigin where
  | preCommencementProvincialS2
  | postCommencementProvincialS3
  | federalCapitalS3A
  deriving DecidableEq, Repr

/-- Authority holding the home-jurisdiction registration/control/dissolution powers under
`ss. 2(1), 3(1), 3A(1), and 4(2)`:
* For a **provincially registered** society (`s. 2` or `s. 3`), appointing a Central Registrar
  under `s. 4(1)–(2)` vests the home Provincial Registrar's powers in the **Central Registrar**
  `to the exclusion of Provincial Registrars`; otherwise the **home Provincial Registrar** acts.
* For a **Federal Capital** society registered under `s. 3A(1)`, the home authority is the
  federally appointed **Federal Capital Registrar** — `s. 4(2)` expressly displaces only
  *Provincial Registrars* (exercising the powers of the Registrar of the *Province* in which such
  society is actually registered), NOT the Federal Capital Registrar! -/
inductive CoopHomeAuthority where
  | centralRegistrar
  | homeProvincialRegistrar
  | federalCapitalRegistrar
  deriving DecidableEq, Repr

def mucs42HomeControlAuthority (origin : MucsRegistrationOrigin)
    (centralRegistrarAppointed : Bool) : CoopHomeAuthority :=
  match origin with
  | .preCommencementProvincialS2 | .postCommencementProvincialS3 =>
      if centralRegistrarAppointed then .centralRegistrar else .homeProvincialRegistrar
  | .federalCapitalS3A => .federalCapitalRegistrar

/-- Multi-unit Co-operative Societies Act 1942 s. 5 statutory coverage of branch-information /
return defaults: textually cites ONLY `sub-section (2) of section 2` and `sub-section (2) of
section 3` — omitting `sub-section (2) of section 3A` (inserted in 1979 without a conforming
amendment to s. 5)! -/
def mucs42S5PenaltyAndCancellationCovers : MucsRegistrationOrigin → Bool
  | .preCommencementProvincialS2 => true
  | .postCommencementProvincialS3 => true
  | .federalCapitalS3A => false

/-- Multi-unit Co-operative Societies Act 1942 `s. 5` **primary / substantive** punishment band:
**`fineOnly`** up to `Rs. 50` (per society and per responsible officer/member; NO substantive
imprisonment authorized for the offence itself — contingent simple imprisonment in default of
payment of a fine up to `2` months under GCA `s. 25` + PPC `ss. 64, 67` is separate). -/
def mucs42S5PenaltyBand : SentenceBand :=
  { maxMonths := 0
    maxFine := some 50
    description := .unstated
    mode := .fineOnly }

/-- **Multi-unit Co-operative Societies Act, 1942 (Act VI of 1942) rules & PROVEN `s. 3A` / `s. 4(2)` /
`s. 5` GAPS:**
1. Scope (`ss. 1(3), 3A`): single-province (`false, 1`) and Federal-Capital-only (`true, 0`)
   societies are outside the Act, while multi-province (`false, 2`) AND **Federal Capital + 1
   Province (`true, 1`)** societies ARE covered;
2. Host-Province Registrars may audit, inspect, AND demand returns/information at any time
   (`sub-ss. (2)–(3)`), but NEVER exercise registration/control/dissolution (`sub-s. (1)`);
3. `6-month` bye-laws filing clock from commencement (`2 Mar 1942` → `2 Sep 1942` timely, `3 Sep`
   late when office open), overlaid with **GCA `s. 10(1)`**: if office is closed on `2 Sep 1942`
   and re-opens `3 Sep 1942`, filing on `3 Sep 1942` IS timely (`4 Sep` late);
4. Central Registrar (`s. 4(2)`) displaces Provincial Registrars for `s. 2`/`s. 3` provincial
   societies, while `s. 3A(1)` Federal Capital societies remain under the federally appointed
   **Federal Capital Registrar** (not displaced by `s. 4(2)`);
5. `s. 5` is strictly `fineOnly` capped at `Rs. 50` for **primary/substantive** sentences (while
   contingent simple imprisonment in default of fine payment up to `2` months remains governed by
   GCA `s. 25` + PPC `ss. 64, 67`), AND leaves `s. 3A(2)` defaults outside `s. 5`'s text! -/
theorem mucs42_jurisdiction_central_registrar_and_s5_s3A_gap :
    (mucs42ActApplies false 1 = false ∧
     mucs42ActApplies true 0 = false ∧
     mucs42ActApplies true 1 = true ∧
     mucs42ActApplies false 2 = true) ∧
    (mucs42HostRegistrarAuthorized .branchAuditOrInspection = true ∧
     mucs42HostRegistrarAuthorized .branchReturnsAndInformationDemand = true ∧
     mucs42HostRegistrarAuthorized .registrationControlOrDissolution = false) ∧
    (mucs42ByeLawsFilingTimely mucs42CommencementDate ⟨1942, 9, 2⟩ none = true ∧
     mucs42ByeLawsFilingTimely mucs42CommencementDate ⟨1942, 9, 3⟩ none = false ∧
     mucs42ByeLawsFilingTimely mucs42CommencementDate ⟨1942, 9, 3⟩ (some ⟨1942, 9, 3⟩) = true ∧
     mucs42ByeLawsFilingTimely mucs42CommencementDate ⟨1942, 9, 4⟩ (some ⟨1942, 9, 3⟩) = false) ∧
    (mucs42HomeControlAuthority .preCommencementProvincialS2 true = .centralRegistrar ∧
     mucs42HomeControlAuthority .preCommencementProvincialS2 false = .homeProvincialRegistrar ∧
     mucs42HomeControlAuthority .federalCapitalS3A false = .federalCapitalRegistrar ∧
     mucs42HomeControlAuthority .federalCapitalS3A true = .federalCapitalRegistrar) ∧
    (mucs42S5PenaltyAndCancellationCovers .preCommencementProvincialS2 = true ∧
     mucs42S5PenaltyAndCancellationCovers .postCommencementProvincialS3 = true ∧
     mucs42S5PenaltyAndCancellationCovers .federalCapitalS3A = false) ∧
    (sentenceLawful mucs42S5PenaltyBand 0 .simple 50 true = true ∧
     sentenceLawful mucs42S5PenaltyBand 0 .simple 51 true = false ∧
     sentenceLawful mucs42S5PenaltyBand 1 .simple 0 true = false ∧
     sentenceLawful mucs42S5PenaltyBand 1 .simple 50 true = false ∧
     sentenceLawful mucs42S5PenaltyBand 0 .simple 0 true = false ∧
     ppcS67FineOnlyDefaultMaxMonths 50 = 2) := by
  decide +kernel

/-- **Multi-unit Co-operative Societies Act, 1942 `ss. 1(3), 3A` parametric scope threshold & `s. 5`
parametric no-substantive-imprisonment rule:**
(1) outside the Federal Capital, the Act applies iff objects span `2` or more Provinces (`n < 2`
    excluded); with objects in the Federal Capital, even `1` Province triggers coverage (`n = 0`
    excluded);
(2) no positive **substantive** imprisonment term `m > 0` is ever lawful under `s. 5` (whether
    alone or with a fine; contingent simple imprisonment in default of payment of a fine under
    GCA `s. 25` + PPC `ss. 64, 67` is capped at `2` months for fines `≤ Rs. 50`). -/
theorem mucs42_scope_and_s5_no_imprisonment (n m f : Nat) (hm : 0 < m)
    (k : ImprisonmentKind) (ne : Bool) :
    (2 ≤ n → mucs42ActApplies false n = true) ∧
    (n < 2 → mucs42ActApplies false n = false) ∧
    (1 ≤ n → mucs42ActApplies true n = true) ∧
    mucs42ActApplies true 0 = false ∧
    sentenceLawful mucs42S5PenaltyBand m k f ne = false ∧
    ppcS67FineOnlyDefaultMaxMonths 50 = 2 := by
  refine ⟨?_, ?_, ?_, rfl, ?_, rfl⟩
  · intro hn
    show (decide (2 ≤ n) || (false && decide (1 ≤ n))) = true
    rw [decide_eq_true hn]; rfl
  · intro hn
    show (decide (2 ≤ n) || (false && decide (1 ≤ n))) = false
    rw [decide_eq_false (Nat.not_le_of_gt hn)]; rfl
  · intro hn
    show (decide (2 ≤ n) || (true && decide (1 ≤ n))) = true
    rw [decide_eq_true hn]
    cases decide (2 ≤ n) <;> rfl
  · show (decide (m = 0) && fineOk mucs42S5PenaltyBand f ne) = false
    have hnm : m ≠ 0 := fun h => Nat.lt_irrefl 0 (h ▸ hm)
    rw [decide_eq_false hnm]
    rfl

/-! ### 12.1 Cross-Regulatory Penalty-Mode Synthesis (Banks 1974 vs. Banking Default 1947 vs. Undesirable Companies 1959 vs. Multi-unit Co-op 1942) -/

/-- **Cross-Regulatory Substantive Penalty-Mode Theorem:** directly separates the three distinct
**primary / substantive** sentencing architectures across the four penal/regulatory statutes in
this module (distinct from contingent imprisonment in default of fine payment under GCA `s. 25` +
PPC `ss. 64, 67`):
* `eitherOrBoth` + uncapped PPC s. 63 fine (`Banks 1974 s. 13`, `Banking Default 1947 s. 8`,
  `Undesirable Companies 1959 ss. 3(4), 4(3), 5(3), 6(2), 9(4)`): permits cumulative `1 month` +
  `Rs. 50` when judged not excessive, rejects excessive fines, rejects `(0, 0)`;
* `eitherOnly` + capped `Rs. 1,000` fine (`Undesirable Companies 1959 s. 12` enabling ceiling when
  a penal rule is prescribed): permits `1 month` alone OR `Rs. 50` alone, but REJECTS cumulative
  substantive `1 month` + `Rs. 50`;
* `fineOnly` + capped `Rs. 50` fine (`Multi-unit Co-operative Societies 1942 s. 5`): permits
  `Rs. 50` alone, but REJECTS substantive `1 month` alone AND cumulative substantive `1 month` +
  `Rs. 50`. -/
theorem cross_regulatory_penalty_mode_matrix :
    (sentenceLawful banks74PenaltyBand 1 .simple 50 true = true ∧
     sentenceLawful bd47PenaltyBand 1 .simple 50 true = true ∧
     sentenceLawful uc59BandMajor 1 .simple 50 true = true ∧
     uc59RuleBreachSentenceAuthorized true 1 .simple 50 true = false ∧
     sentenceLawful mucs42S5PenaltyBand 1 .simple 50 true = false) ∧
    (uc59RuleBreachSentenceAuthorized true 1 .simple 0 true = true ∧
     sentenceLawful mucs42S5PenaltyBand 1 .simple 0 true = false) ∧
    (uc59RuleBreachSentenceAuthorized true 0 .simple 50 true = true ∧
     sentenceLawful mucs42S5PenaltyBand 0 .simple 50 true = true) ∧
    (sentenceLawful banks74PenaltyBand 0 .simple 50 false = false ∧
     sentenceLawful bd47PenaltyBand 0 .simple 50 false = false ∧
     sentenceLawful uc59BandMajor 0 .simple 50 false = false) := by
  decide +kernel

end Statutes.DevelopmentBanksAndPublicReorganization
