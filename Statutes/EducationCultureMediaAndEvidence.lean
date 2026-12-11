import Statutes.Source

open Statutes

/-!
# Education, Culture, Media, Evidence, and Telecommunications Statutes

Formalizes exact statutory rules, academic-centre board / meeting / academic-committee /
fund-and-audit frameworks (with an explicit cross-statute comparative theorem across the
1974, 1975, and 1976 study-centre Acts), Quran-printing registration / error-correction /
disposal / penalty-floor rules, foreign-cultural-association registration / foreign-funding /
dissolution / propaganda-filing / ouster rules, educational-institution registration /
inspection / schedule-ratio / Board-of-Governors rules, Junior Cadet Corps age / officer /
discipline / non-service rules, Religious Societies trustee / vesting / dissolution rules,
Oaths Act judicial-oath / affirmation / child-witness / special-oath / saving rules,
Commercial Documents Evidence Act Schedule Part I (`SHALL presume`) vs. Part II
(`MAY presume`) classifications, and Wireless Telegraphy licensing / fine-only penalty /
daylight search-warrant / confiscation rules across **12 federal statutes**, each read
directly from its official primary-source PDF in `src-data/pdfs/`:

1. **Publication of the Holy Quran (Elimination of Printing [and Recording] Errors) Act,
   1973 (Act No. LIV of 1973)** (as amended by Act XXXVIII of 1976, Act X of 1987, and
   Act II of 2024): ICT territorial scope (`s. 1(2)`), exclusion of extracts from the
   `s. 2(e)` definition of `"Holy Quran"` (note printed typo `"religious treaties"` vs.
   `"religious treatise"` in `ss. 5A–5B`, the orphaned `s. 2(b)` definition of `"Committee"`
   — retained and re-numbered by Act II of 2024 although `s. 4` now constitutes the
   `"Quran Board"` and no other provision uses the term — and printed typo `"demaged"` in
   `s. 2(d)`), mandatory publisher / recording-company registration with Auqaf Directorate,
   ICT (`s. 3`), Quran Board standard-copy authentication and archival/online custody (`s. 4`),
   litho-process ban and four statutory specimen-certifier qualifications (`s. 5(1)–(3)`),
   leaf replacement (`s. 5(4)(d)`), negligence proviso (`s. 5(4)` proviso), disposable-form
   Arabic-text ban (`s. 5(5a)`), sanctity bar (`s. 5(6)`, printed `"injuries"`), literal
   distortion & non-Muslim contrary-translation offences with reverse-burden printing /
   mechanical-error defence even for unregistered publishers and extracts (`ss. 5A, 5B`),
   damaged/Shaheed copy disposal (`s. 2(d)` `"means"` collection and storage `"and includes"`
   burial / sea-or-river / sanctity-conforming re-cycling; `s. 5C` suitable arrangements in
   the prescribed manner), **`s. 6(1)` penalty band (`≤ 3` years
   OR minimum-only uncapped fine `≥ Rs. 20,000` governed by PPC `s. 63` via General Clauses
   Act `s. 25` OR both)**, discretionary registration cancellation (`s. 6(2)`), and corporate
   officer deemed liability with dual defence (`s. 7`).
2. **Foreign Cultural Associations (Regulation of Functioning) Act, 1975 (Act No. LXXIX of
   1975)**: single head-office rule and Provincial-seat branch permission (`s. 3(2)`),
   President approval (`s. 3(3)`), pre-registration ban for new associations and a
   **one-calendar-month** application window for existing associations, reckoned on validated
   calendar dates from the coming into force of the rules to the corresponding date of the
   next month (General Clauses Act `s. 3(33)`; `s. 3(4)–(5)`),
   audited accounts and scheduled-bank deposit (`s. 4`), **`≥ 60%` (`3/5`)** member
   dissolution application threshold (`s. 5(2)`), hearing requirement and review ouster
   clause (`s. 5(3)–(4)` — subject to Constitution Art. 199 constitutional judicial review;
   no statutory suspension power and no fixed statutory review deadline in the text),
   winding-up-only post-dissolution limit (`s. 6`), Government-servant bar (`s. 7`),
   foreign-assistance prior written approval (`s. 9`), election-contribution bar (`s. 10`),
   political propaganda attribution & **48-hour / 2-copy** filing clock for propaganda
   transmitted in the form of prints, or in any other form reasonably adapted to being /
   believed to be / intended to be disseminated among `≥ 2` persons (`s. 12`), penalty
   (`≤ 2` years OR `≤ Rs. 10,000` OR both, `s. 13(1)`),
   Federal-Government written-complaint cognizance bar (`s. 13(2)`), and indemnity (`s. 14`).
3. **West Pakistan Registration of Unrecognized Educational Institutions Ordinance, 1962
   (W.P. Ord. No. XI of 1962)**: `≥ 50`-student threshold (`s. 2(f)`; no minimum student
   age rule in this Ordinance; **printed drafting anomaly** — `"has not been recognized ...
   or which has not been affiliated to or is a constituent of"` a University — resolved
   purposively as *neither* recognized *nor* affiliated *nor* a constituent, and flagged as
   such), 5-way Registering Authority routing (`s. 2(e)`), asymmetric
   **60-day** application window (`s. 4(1)` proviso) vs. **90-day** unregistered-operation
   grace period (`s. 3` proviso, extended until rejection where an application has been made
   `"under"` `s. 4` — read as one made within the `s. 4(1)` proviso's 60 days), Schedule
   Part A / Part B compliance & undertaking distinction (`s. 4(2)`), 5 cancellation grounds +
   mandatory hearing (`s. 5`), **30-day** appeal to a Government-notified officer or
   authority (`s. 6`, printed typo `"Any parson"`; the Limitation Act, 1908 `ss. 4, 12, 29(2)`
   overlay is kept separate because it governs proceedings before a *Court*), **60-day**
   inspection-note compliance (`s. 7(2)`), `s. 8(1)` penalty (`≤ 1` year OR `≤ Rs. 1,000` OR
   both) & `s. 8(2)` post-conviction continuing fine (`≤ Rs. 50/day`), Registering Authority
   cognizance (`s. 9`), and Schedule Part B(viii) **≥ 1 whole-time teacher per 40 pupils**
   in average attendance for primary/elementary schools.
4. **West Pakistan Government Educational and Training Institutions Ordinance, 1960
   (W.P. Ord. No. XI of 1960)**: Board of Governors size `1 ≤ size ≤ 9` (`s. 4(1)–(2)`),
   **3-year** term for non-official Members with re-appointment eligibility (`s. 4(4)`),
   at-pleasure removal (`s. 5`), Principal as Secretary (`s. 6`), **absence of any statutory
   numeric quorum** (`s. 7` delegates procedure to rules/regulations), transferred-staff
   service safeguards (`s. 9`), property vesting & reversion (`s. 10`), Board Fund & sanction
   rules (`s. 11`), annual report deadline **not later than the last day of September next
   following the close of the financial year** (derived from the close date, `s. 14(1)`),
   audit-objection compliance (`s. 15`), and PPC `s. 21` public-servant deeming (`s. 16`).
5. **Pakistan Study Centres Act, 1976 (Act No. XXVII of 1976)** (as amended by Ord. LVIII
   of 2002): dual Centre + National Institute of Pakistan Studies (`ss. 2(b), (e), 3–5`),
   11-member Board (`s. 6(1)`), no statutory numeric quorum, Federal-Govt-determined term
   only for clause `(g)` (`s. 6(3)`), **`≥ 2` meetings/year AND `≤ 12`-month inter-meeting
   gap** (`s. 6(4)` proviso), Director appointment after UGC & University consultation
   (`s. 7(1)`), Academic Committee (`3 + profs + assocProfs`, `s. 8(1)`), Fund, annual audit,
   and 2002 transfer power (`ss. 9–10A`).
6. **Centres of Excellence Act, 1974 (Act No. XXIV of 1974)** (as amended by Act IX of 1976
   and Ord. LVIII of 2002): 11-member Board with **Pakistan Science Foundation** & National
   Education Council seats (`s. 5(1)`), no statutory numeric quorum, Federal-Govt-determined
   term only for clause `(f)` (`s. 5(3)`), `≥ 2` meetings/year with **no 12-month gap cap**
   (`s. 5(4)` proviso), Director appointment after UGC & Vice-Chancellor consultation
   (`s. 6(1)`), Academic Committee (`3 + profs + assocProfs`, `s. 7(1)`), Fund, annual audit,
   and 2002 transfer power (`ss. 8–9A`).
7. **Area Study Centres Act, 1975 (Act No. XLV of 1975)** (as amended by Ord. LVIII of
   2002): 11-member Board with **Pakistan History Commission** & **Ministry of Foreign
   Affairs** seats and no NEC seat (`s. 5(1)`), no statutory numeric quorum, Federal-Govt-
   determined term only for clause `(g)` (`s. 5(3)`), `≥ 2` meetings/year with **no 12-month
   gap cap** (`s. 5(4)` proviso), Director appointment **on UGC recommendation** (`s. 6(1)`),
   Academic Committee (`3 + profs + assocProfs`, `s. 7(1)`), Fund, annual audit, and 2002
   transfer power (`ss. 8–9A`) — followed by an explicit **cross-statute comparative theorem**
   across all three Acts (1974, 1975, and 1976).
8. **Pakistan Junior Cadet Corps Act, 1953 (Act No. XXXVI of 1953)**: two separate companies
   for the two final classes of a boys' school & district battalion (`s. 4`), deemed cadet
   enrolment requiring the boy to be **`"above thirteen years of age"`** — past his 13th
   birthday, modelled with sub-year precision so 13 years 1 day qualifies while the exact
   13th birthday does not — at academic-year start OR by **1 April** (with **no statutory
   upper age cap of 16**) plus PAMC physical-fitness certification (`s. 5`),
   officer appointment age **`23 ≤ age ≤ 35`** on Headmaster / DPI / `≥ Brigadier` support
   (`s. 6(1)`), regular-unit training under `≥ Brigadier` (`s. 7`), Pakistan Army Act 1952
   subjection **only during `s. 7` training** (`s. 8`), commission cessation on leaving school
   staff (with immediate-re-employment proviso) or **attaining age 45** (`s. 10(2)`),
   mandatory **20-minute extra drill** in cadet discipline rules (`s. 12(3)`), and complete
   immunity from military service of any kind (`s. 13`).
9. **Religious Societies Act, 1880 (Act No. I of 1880)**: statutory exclusion of Hindus,
   Muslims, Buddhists, and notified persons (`s. 1`), **`≥ 2/3` of members actually present**
   for new trustee appointment when instrument is silent/unworkable (`s. 2`), memorandum
   attested by `≥ 2` credible witnesses & compulsorily registrable under Registration Act
   1908 `s. 17` (`s. 3`), automatic property vesting without conveyance (`s. 4`), **`≥ 3/5`
   of total members** for dissolution taking effect **forthwith or at agreed time** (**no
   3-month notice/publication clock in this Act**, `s. 6`), non-profit bar on surplus
   distribution & **`≥ 3/5` of members present** for charitable transfer (`s. 7`), with
   `ss. 6–7` yielding to any provision of the body's instrument for its dissolution or for
   payment / distribution of the property (`s. 8` saving), High Court declaratory opinion
   (`s. 9`), and a cross-statute proof that
   RSA `s. 6` (`3/5`) equals FCA `s. 5(2)` (`60%`) for all member counts.
10. **Oaths Act, 1873 (Act No. X of 1873)**: Court-Martial & special-law exclusion (`s. 3`),
    authority to administer (`s. 4`, noting the 1981 `"or on the ship"` vs. proviso (1)
    `"within the limits of the station"` drafting asymmetry), mandatory witnesses /
    interpreters with **`age < 12`** child-witness exemption and criminal-accused bar unless
    defence witness (`s. 5`, noting the printed `"Jurors."` remnant), **Muslim oath-only vs.
    non-Muslim oath-or-affirmation** (`s. 6`, printed heading `"abjection"`), special-oath
    validity, personal-attendance bar, conclusive-proof-against-offeror-only, and refusal
    non-compulsion + 4-item record rules (`ss. 8–12`), universal omission/irregularity saving
    (`s. 13`), universal duty to state truth (`s. 14`), and abolition of official oaths
    (`s. 16`).
11. **Commercial Documents Evidence Act, 1939 (Act No. XXX of 1939)**: `s. 2` relevancy,
    `s. 3(a)` **`SHALL presume`** (Schedule Part I: **23 operative items**, numbered 1–24 with
    **Item 22 omitted** by Order No. 4 of 1949) vs. `s. 3(b)` **`MAY presume`** (Schedule
    Part II: **21 operative items**, numbered 1–21; **44 operative items total**), `s. 4`
    recognised Chamber of Commerce definition, Item 18 `"issued (but not merely attested)"`
    guard, and cross-part contrast proofs (noting that Pakistan's Qanun-e-Shahadat Order,
    1984 replaced the Evidence Act, 1872 cited in the 1939 text).
12. **Wireless Telegraphy Act, 1933 (Act No. XVII of 1933)**: apparatus definition including
    VCRs (1984) and TV broadcast receiving satellite antennas (1990 — note printed footnote
    typo `"Act VII of 1940"` on p. 2 vs. `"Act No. VII of 1990"` on p. 3) and excluding
    unadapted common electrical apparatus (`s. 2(2)`), licence prohibition & exemption
    (`ss. 3–4`), DG Pakistan Post Office vs. PTV Chairman agency split (`s. 5(1)` proviso),
    Telegraph Act 1885 `s. 4` carve-out (`ss. 5(2), 11`), **`s. 6(1)` fine-only penalties
    (`≤ Rs. 100` first offence, `≤ Rs. 250` second/subsequent offence — NO imprisonment and NO
    wireless-transmitter `s. 6(1A)` aggravation in Pakistan's text!)**, permissive possession
    presumption (`s. 6(2)`), conviction-gated confiscation (`s. 6(3)`), **daylight-only
    (`sunrise` to `sunset`) search warrant** restricted to a First Class Magistrate or
    specially empowered Second Class Magistrate (`s. 7`), Federal Government title in
    confiscated or ownerless apparatus (`s. 8`), and `s. 10(3)` rule-breach fine (`≤ Rs. 100`).

Conventions. Every timeliness predicate guards chronological order (`trigger ≤ action`),
every sentencing band rejects `(0, 0)` and enforces conjunctive vs. disjunctive modes and
imprisonment description (`General Clauses Act, 1897 s. 3(26)`), uncapped fines carry the
PPC `s. 63` / GCA `s. 25` non-excessiveness guard, fractional thresholds use exact
cross-multiplication paired with ceiling rounding, valid Gregorian calendar dates are
checked explicitly, calendar-month periods run to the corresponding date of the next month
(clamped to month end), every rule sits immediately beneath its verbatim `StatutoryText`, and
every public and private theorem is verified axiom-free (`does not depend on any axioms`).
-/

namespace Statutes.EducationCultureMediaAndEvidence

/-! ### Primary-Source and Cross-Statute Overlay PDF Paths -/

private def quranPdf : String :=
  "pdfs/administratorc94aeb8ee3e750bf2775495293a4972b-4641848a81f6.pdf"

private def fcaPdf : String :=
  "pdfs/administrator9b5baa0f444db1de5db2e5787e9d1237-6f1111d26d88.pdf"

private def wpUnrecogPdf : String :=
  "pdfs/administratordefb8e40f4f708eee2ed1f46bc7de792-143bf704b34f.pdf"

private def wpGovtEduPdf : String :=
  "pdfs/administrator1b3bf32de34385ef70587f5b9f9f373c-6128afe7bc81.pdf"

private def pscPdf : String :=
  "pdfs/administrator00607dfddff08b6d0a71b341f1667f23-ec825c372b24.pdf"

private def coePdf : String :=
  "pdfs/administrator357cb59b2de5ea3eef36e4379060a4eb-af807cd1e44a.pdf"

private def ascPdf : String :=
  "pdfs/administrator74d0868b0cdc48e6a2fe409986af7653-4657b9d90c78.pdf"

private def jccPdf : String :=
  "pdfs/administrator398ab6a39b232bd13fbc7ccc0becdef0-9fdec1c53c38.pdf"

private def rsaPdf : String :=
  "pdfs/administrator2fab6f668b15763f8585280329f26b37-f56624a81074.pdf"

private def oathsPdf : String :=
  "pdfs/administrator0158e1a02138a940073e102386a7525a-fdd1983bce31.pdf"

private def cdePdf : String :=
  "pdfs/administrator561273680f95a0a19cf38cacc5ee4ea9-3b57f6675ee4.pdf"

private def wtaPdf : String :=
  "pdfs/administrator4c2a19956bf97c1840d56886347d5385-f192391d0079.pdf"

/-- Cross-statute overlays: Pakistan Penal Code s. 63, General Clauses Act ss. 3, 25,
and Limitation Act, 1908 ss. 4, 12, 29(2). -/
private def ppcPdf : String :=
  "pdfs/administratord5622ea3f15bfa00b17d2cf7770a8434-2e8ffbdbe21c.pdf"

private def gcaPdf : String :=
  "pdfs/administratore8a332cad1093952d0ecb86288b38c75-ded5b433181b.pdf"

private def limPdf : String :=
  "pdfs/administrator3294e35255f255ea96b3356091fb4844-99f2a0fee4ac.pdf"

/-! ## 0. Shared Zero-Axiom Primitives & Cross-Statute Legal Overlays

Modelling infrastructure only; every statutory rule in Sections 1–12 sits immediately
beneath its own verbatim `StatutoryText`. -/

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

private theorem z_or_false_left (a : Bool) : (false || a) = a := rfl

private theorem z_or_false_right (a : Bool) : (a || false) = a := by
  cases a <;> rfl

private theorem z_or_elim {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a
  · exact Or.inr h
  · exact Or.inl rfl

private theorem z_or_intro_left {a : Bool} (b : Bool) (h : a = true) : (a || b) = true := by
  rw [h]; rfl

private theorem z_or_intro_right (a : Bool) {b : Bool} (h : b = true) : (a || b) = true := by
  rw [h]; cases a <;> rfl

private theorem z_eq_false_of_not {b : Bool} (h : b = true → False) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

private theorem z_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ b ih => exact Nat.le_trans ih (Nat.le_succ (a + b))

private theorem z_add_le_add_left {a b : Nat} (c : Nat) (h : a ≤ b) : c + a ≤ c + b := by
  induction c with
  | zero => rw [Nat.zero_add, Nat.zero_add]; exact h
  | succ c ih =>
    rw [Nat.succ_add, Nat.succ_add]
    exact Nat.succ_le_succ ih

private theorem z_mul_le_mul_left (c : Nat) {a b : Nat} (h : a ≤ b) : c * a ≤ c * b := by
  induction c with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | succ c ih =>
    rw [z_add_mul c 1 a, z_add_mul c 1 b, Nat.one_mul, Nat.one_mul]
    exact Nat.le_trans (Nat.add_le_add_right ih a) (z_add_le_add_left (c * b) h)

private theorem z_le_of_mul_le_mul_left {c a b : Nat} (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := Nat.lt_of_not_ge hab
    have hsucc : b + 1 ≤ a := hlt
    have hmul : c * (b + 1) ≤ c * a := z_mul_le_mul_left c hsucc
    have hlt2 : c * b < c * (b + 1) := by
      rw [Nat.mul_succ]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc (c * b)) (Nat.le_refl _)
    exact absurd (Nat.lt_of_lt_of_le hlt2 (Nat.le_trans hmul h)) (Nat.lt_irrefl _)

/-- Inclusive timeliness predicate in the statute's own unit (hours, days, months, years):
requires `trigger ≤ action ≤ trigger + limit`. -/
def withinWindow (trigger action limit : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + limit)

/-- **Chronological lower bound:** an action strictly before its trigger is never timely. -/
theorem withinWindow_before_trigger {t a limit : Nat} (hlt : a < t) :
    withinWindow t a limit = false := by
  show (decide (t ≤ a) && decide (a ≤ t + limit)) = false
  rw [decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

/-- **Inclusive clock boundary:** `trigger + limit` is timely; `trigger + limit + 1` is late. -/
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

/-- Minimum-gap predicate: `action` satisfies a statutory `"at least minGap"` interval
after `trigger` iff `trigger + minGap ≤ action`. -/
def atLeastAfter (trigger action minGap : Nat) : Bool :=
  decide (trigger + minGap ≤ action)

/-- **Minimum-gap boundary:** `trigger + minGap` passes; one unit earlier fails when
`0 < minGap`. -/
theorem atLeastAfter_boundary (t g : Nat) :
    atLeastAfter t (t + g) g = true ∧ atLeastAfter t (t + g + 1) g = true ∧
    (0 < g → atLeastAfter t (t + g - 1) g = false) := by
  refine ⟨decide_eq_true (Nat.le_refl (t + g)), decide_eq_true (Nat.le_succ (t + g)), ?_⟩
  intro hg
  apply decide_eq_false
  intro hle
  have hpos : 0 < t + g := Nat.lt_of_lt_of_le hg (Nat.le_add_left g t)
  have hlt : t + g - 1 < t + g := Nat.sub_lt hpos Nat.zero_lt_one
  exact Nat.lt_irrefl (t + g) (Nat.lt_of_le_of_lt hle hlt)

/-- Gregorian calendar date for statutes fixing exact calendar deadlines (e.g. `"last day of
September"`, `"first day of April"`). -/
structure CalendarDate where
  year  : Nat
  month : Nat
  day   : Nat
  deriving DecidableEq, Repr

/-- Proleptic Gregorian leap-year rule (divisible by 4, excluding centuries unless divisible
by 400). -/
def isLeapYear (y : Nat) : Bool :=
  (decide (y % 4 = 0) && !decide (y % 100 = 0)) || decide (y % 400 = 0)

/-- Number of calendar days in Gregorian month `m` of year `y` (`0` for invalid months). -/
def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if isLeapYear y then 29 else 28
  | _ => 0

/-- Valid Gregorian date guard: `1 ≤ year`, `1 ≤ month ≤ 12`, `1 ≤ day ≤ daysInMonth`. -/
def validGregorianDate (d : CalendarDate) : Bool :=
  decide (1 ≤ d.year) && decide (1 ≤ d.month) && decide (d.month ≤ 12) &&
    decide (1 ≤ d.day) && decide (d.day ≤ daysInMonth d.year d.month)

/-- Lexicographic chronological order `d₁ ≤ d₂` on Gregorian dates (assuming valid dates). -/
def dateLE (d₁ d₂ : CalendarDate) : Bool :=
  decide (d₁.year < d₂.year) ||
    (decide (d₁.year = d₂.year) &&
      (decide (d₁.month < d₂.month) ||
        (decide (d₁.month = d₂.month) && decide (d₁.day ≤ d₂.day))))

/-- Strict lexicographic chronological order `d₁ < d₂` on Gregorian dates (assuming valid
dates). -/
def dateLT (d₁ d₂ : CalendarDate) : Bool :=
  decide (d₁.year < d₂.year) ||
    (decide (d₁.year = d₂.year) &&
      (decide (d₁.month < d₂.month) ||
        (decide (d₁.month = d₂.month) && decide (d₁.day < d₂.day))))

/-- The date one calendar month after `d`. A statutory `"month"` is `"a month reckoned
according to the British calendar"` (General Clauses Act, 1897 `s. 3(33)`, anchored below as
`gcaS3MonthText`), so a period of one month from a date ends on the **corresponding date of
the next month** (December rolls into January of the next year); where the next month has no
such date the period ends on its last day (31 January → 28 or 29 February). The clamping to
month end is the modelling convention adopted here for the corresponding-date rule; the
statutes themselves do not spell it out. -/
def CalendarDate.addOneMonth (d : CalendarDate) : CalendarDate :=
  let y := if d.month = 12 then d.year + 1 else d.year
  let m := if d.month = 12 then 1 else d.month + 1
  ⟨y, m, min d.day (daysInMonth y m)⟩

/-- **Gregorian calendar date validation:** verifies leap years, September 30 vs. invalid
September 31, February 29 in leap vs. common years, and rejection of month 0 / day 0. -/
theorem calendarDate_validation :
    validGregorianDate ⟨2024, 2, 29⟩ = true ∧
    validGregorianDate ⟨2025, 2, 29⟩ = false ∧
    validGregorianDate ⟨1900, 2, 29⟩ = false ∧
    validGregorianDate ⟨2000, 2, 29⟩ = true ∧
    validGregorianDate ⟨2025, 9, 30⟩ = true ∧
    validGregorianDate ⟨2025, 9, 31⟩ = false ∧
    validGregorianDate ⟨2025, 0, 1⟩ = false ∧
    validGregorianDate ⟨2025, 4, 0⟩ = false := by
  decide +kernel

/-- **Calendar-month and strict-order arithmetic:** one month from 1 May is 1 June; 31 January
clamps to 28 February (29 in a leap year) and 31 March to 30 April; 15 December rolls into
15 January of the next year; and `dateLT` is strict (a date is not before itself). -/
theorem calendarDate_month_and_strict_order :
    CalendarDate.addOneMonth ⟨2025, 5, 1⟩ = ⟨2025, 6, 1⟩ ∧
    CalendarDate.addOneMonth ⟨2025, 1, 31⟩ = ⟨2025, 2, 28⟩ ∧
    CalendarDate.addOneMonth ⟨2024, 1, 31⟩ = ⟨2024, 2, 29⟩ ∧
    CalendarDate.addOneMonth ⟨2025, 3, 31⟩ = ⟨2025, 4, 30⟩ ∧
    CalendarDate.addOneMonth ⟨2025, 12, 15⟩ = ⟨2026, 1, 15⟩ ∧
    dateLT ⟨2025, 9, 29⟩ ⟨2025, 9, 30⟩ = true ∧
    dateLT ⟨2025, 9, 30⟩ ⟨2025, 9, 30⟩ = false ∧
    dateLT ⟨2025, 12, 31⟩ ⟨2025, 9, 30⟩ = false ∧
    dateLT ⟨2025, 12, 31⟩ ⟨2026, 9, 30⟩ = true := by
  decide +kernel

/-- Exact fractional floor test `part / whole ≥ num / den`, cross-multiplied as
`num * whole ≤ den * part`, with positivity guards `0 < whole` and `0 < den` so an empty
body can never satisfy a supermajority / quorum threshold vacuously. -/
def fractionAtLeast (part whole num den : Nat) : Bool :=
  decide (0 < whole) && decide (0 < den) && decide (num * whole ≤ den * part)

/-- Ceiling-rounded minimum integer count `⌈(num * whole) / den⌉` for fractional quorums,
supermajorities, and teacher-to-pupil ratios (returns `0` if `den = 0`). -/
def ceilFraction (num den whole : Nat) : Nat :=
  if den = 0 then 0 else (num * whole + den - 1) / den

/-- **Fractional threshold guards and monotonicity:** a `0`-member body never satisfies a
fractional requirement, increasing `part` preserves satisfaction, and concrete ceiling
boundaries hold for `3/5` (`60%`), `2/3`, and `1/40`. -/
theorem fractionAtLeast_guards_and_ceil :
    (∀ part num den, fractionAtLeast part 0 num den = false) ∧
    (∀ part₁ part₂ whole num den, part₁ ≤ part₂ →
      fractionAtLeast part₁ whole num den = true →
      fractionAtLeast part₂ whole num den = true) ∧
    ceilFraction 3 5 6 = 4 ∧ fractionAtLeast 3 6 3 5 = false ∧ fractionAtLeast 4 6 3 5 = true ∧
    ceilFraction 2 3 4 = 3 ∧ fractionAtLeast 2 4 2 3 = false ∧ fractionAtLeast 3 4 2 3 = true ∧
    ceilFraction 1 40 41 = 2 ∧ fractionAtLeast 1 41 1 40 = false ∧ fractionAtLeast 2 41 1 40 = true := by
  refine ⟨fun _ _ _ => rfl, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro p₁ p₂ w num den hle h
  have h1 := z_and_left h
  have h2 := of_decide_eq_true (z_and_right h)
  exact z_and_intro h1 (decide_eq_true (Nat.le_trans h2 (z_mul_le_mul_left den hle)))

/-- Description of imprisonment imposed. -/
inductive ImprisonmentKind where
  | simple
  | rigorous
  deriving DecidableEq, Repr

/-- Description of imprisonment required or permitted by an offence section. Under General
Clauses Act, 1897 s. 3(26), statutory `"imprisonment"` without qualification means
imprisonment of either description (`.eitherDescription`). -/
inductive RequiredImprisonmentKind where
  | eitherDescription
  | simpleOnly
  | rigorousOnly
  deriving DecidableEq, Repr

/-- How imprisonment and fine combine under an offence section. -/
inductive SentenceMode where
  | both
  | eitherOrBoth
  | eitherOnly
  | imprisonmentOnly
  | fineOnly
  deriving DecidableEq, Repr

/-- Unit in which a statute expresses an imprisonment term. -/
inductive TermUnit where
  | days
  | months
  | years
  deriving DecidableEq, Repr

/-- Statutory sentencing band. `maxFineRs = none` records that the statute fixes no numeric
upper ceiling on the fine; PPC `s. 63` (unlimited, but shall not be excessive) then governs
via General Clauses Act, 1897 `s. 25`. -/
structure SentenceBand where
  termUnit  : TermUnit
  minTerm   : Nat
  maxTerm   : Nat
  minFineRs : Nat
  maxFineRs : Option Nat
  reqKind   : RequiredImprisonmentKind
  mode      : SentenceMode
  deriving DecidableEq, Repr

def kindAllowed (req : RequiredImprisonmentKind) (actual : ImprisonmentKind) : Bool :=
  match req with
  | .eitherDescription => true
  | .simpleOnly        => actual == .simple
  | .rigorousOnly      => actual == .rigorous

def termWithinBand (b : SentenceBand) (term : Nat) (kind : ImprisonmentKind) : Bool :=
  decide (0 < term) && decide (b.minTerm ≤ term) && decide (term ≤ b.maxTerm) &&
    kindAllowed b.reqKind kind

/-- Whether `fineRs` satisfies `b`'s fine floor and ceiling. When `b.maxFineRs = none`,
`fineNotExcessive` models the mandatory PPC `s. 63` / GCA `s. 25` non-excessiveness
restraint; when `b.maxFineRs = some cap`, `fineRs ≤ cap` is enforced directly. -/
def fineWithinBand (b : SentenceBand) (fineRs : Nat) (fineNotExcessive : Bool := true) : Bool :=
  decide (0 < fineRs) && decide (b.minFineRs ≤ fineRs) &&
    match b.maxFineRs with
    | none       => fineNotExcessive
    | some maxRs => decide (fineRs ≤ maxRs)

/-- Whether a concrete sentence `(term in b.termUnit, kind, fineRs)` falls within `b`.
A `0` entry signifies that that component is omitted; `(0, 0)` is always rejected. -/
def sentenceWithinBand (b : SentenceBand) (term : Nat) (kind : ImprisonmentKind)
    (fineRs : Nat) (fineNotExcessive : Bool := true) : Bool :=
  match b.mode with
  | .both =>
      termWithinBand b term kind && fineWithinBand b fineRs fineNotExcessive
  | .eitherOrBoth =>
      (termWithinBand b term kind && decide (fineRs = 0)) ||
      (decide (term = 0) && fineWithinBand b fineRs fineNotExcessive) ||
      (termWithinBand b term kind && fineWithinBand b fineRs fineNotExcessive)
  | .eitherOnly =>
      (termWithinBand b term kind && decide (fineRs = 0)) ||
      (decide (term = 0) && fineWithinBand b fineRs fineNotExcessive)
  | .imprisonmentOnly =>
      termWithinBand b term kind && decide (fineRs = 0)
  | .fineOnly =>
      decide (term = 0) && fineWithinBand b fineRs fineNotExcessive

/-- **Zero-sentence guard:** `(term = 0, fineRs = 0)` is rejected under every `SentenceBand`
and every `SentenceMode`. -/
theorem sentenceWithinBand_rejects_zero_zero (b : SentenceBand) (k : ImprisonmentKind)
    (ne : Bool) :
    sentenceWithinBand b 0 k 0 ne = false := by
  dsimp only [sentenceWithinBand, termWithinBand, fineWithinBand]
  cases b.mode <;> rfl

/-- **Mode guards:** `fineOnly` never admits positive imprisonment, `both` never permits
omitting either component, and `eitherOnly` never permits combining positive imprisonment
with a positive fine. -/
theorem sentenceWithinBand_mode_guards (b : SentenceBand) (t f : Nat) (k : ImprisonmentKind)
    (ne : Bool) (ht : 0 < t) (hf : 0 < f) :
    (b.mode = .fineOnly → sentenceWithinBand b t k f ne = false) ∧
    (b.mode = .both →
      sentenceWithinBand b 0 k f ne = false ∧ sentenceWithinBand b t k 0 ne = false) ∧
    (b.mode = .eitherOnly → sentenceWithinBand b t k f ne = false) := by
  have ht0 : ¬ (t = 0) := fun h => Nat.lt_irrefl 0 (h ▸ ht)
  have hf0 : ¬ (f = 0) := fun h => Nat.lt_irrefl 0 (h ▸ hf)
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    dsimp only [sentenceWithinBand]; rw [hm]
    show (decide (t = 0) && fineWithinBand b f ne) = false
    rw [decide_eq_false ht0]; rfl
  · intro hm
    refine ⟨?_, ?_⟩
    · dsimp only [sentenceWithinBand]; rw [hm]
      dsimp only [termWithinBand]; rfl
    · dsimp only [sentenceWithinBand]; rw [hm]
      dsimp only [fineWithinBand]; exact z_and_false_right _
  · intro hm
    dsimp only [sentenceWithinBand]; rw [hm]
    show ((termWithinBand b t k && decide (f = 0)) ||
          (decide (t = 0) && fineWithinBand b f ne)) = false
    rw [decide_eq_false hf0, decide_eq_false ht0, z_and_false_right]; rfl

/-- Per-day continuing fine ceiling (`perDayRs * days` for `"for each day during which the
offence continues"`). -/
def continuingFineCap (perDayRs days : Nat) : Nat :=
  perDayRs * days

/-! ### Cross-Statute Overlay Verbatim Anchors (PPC s. 63, GCA ss. 3 & 25, Limitation Act ss. 4, 12, 29(2)) -/

def ppcS63Text : StatutoryText :=
  { act := "Pakistan Penal Code, 1860 (Act XLV of 1860)"
    citation := "s. 63"
    pdfFile := ppcPdf
    pdfPage := 41
    verbatim := "63. Amount of fine. Where no sum is expressed to which a fine may extend, the amount of fine to which the offender is liable is unlimited, but shall not be excessive." }

def gcaS3AndS25Text : StatutoryText :=
  { act := "General Clauses Act, 1897 (X of 1897)"
    citation := "s. 25"
    pdfFile := gcaPdf
    pdfPage := 22
    verbatim := "25. Recovery of fines. Sections 63 to 70 of the Pakistan Penal Code and the | provisions of the Code of Criminal Procedure for the time being in force in relation to the issue and the execution of warrants for the levy of fines shall apply to all fines imposed under any Act Regulation, rule or bye-law unless the Act, Regulation, rule or bye-law contains an express provision to the" }

def gcaS3DefsText : StatutoryText :=
  { act := "General Clauses Act, 1897 (X of 1897)"
    citation := "s. 3(26)"
    pdfFile := gcaPdf
    pdfPage := 8
    verbatim := "(26) “Imprisonment.” “imprisonment” shall mean imprisonment of either description as defined in the Pakistan Penal Code (Act XLV of 1860):" }

def gcaS3MonthText : StatutoryText :=
  { act := "General Clauses Act, 1897 (X of 1897)"
    citation := "s. 3(33)"
    pdfFile := gcaPdf
    pdfPage := 9
    verbatim := "(33) “Month.” “month” shall mean a month reckoned according to the British calendar:" }

/-- **Uncapped-fine PPC s. 63 / GCA s. 25 guard:** whenever a `SentenceBand` carries no
express numeric upper rupee ceiling (`maxFineRs = none`), any fine judged excessive
(`fineNotExcessive = false`) is unlawful regardless of amount. -/
theorem fineWithinBand_uncapped_rejects_excessive (b : SentenceBand)
    (hcap : b.maxFineRs = none) (f : Nat) :
    fineWithinBand b f false = false := by
  dsimp only [fineWithinBand]
  rw [hcap]
  exact z_and_false_right _

def limS4Text : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "s. 4"
    pdfFile := limPdf
    pdfPage := 4
    verbatim := "4. Where Court is closed when period expires. Where the period of limitation prescribed for any suit, appeal or application expires on a day when the Court is closed, the suit, appeal or application may be instituted, preferred or made on the day that the Court re-opens." }

def limS12Text : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "s. 12(1)–(2)"
    pdfFile := limPdf
    pdfPage := 7
    verbatim := "12. Exclusion of time in legal proceedings. (1) In computing the period of limitation prescribed for any suit, appeal or application, the day from which such period is to be reckoned shall be excluded. | (2) In computing the period of limitation prescribed for an appeal, an application for leave to appeal and an application for a review of judgment, the day on which the judgment complained of was pronounced, and the time requisite for obtaining a copy of the decree, sentence or order appealed from or sought to be reviewed, shall be excluded." }

def limS29Text : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "s. 29(2)"
    pdfFile := limPdf
    pdfPage := 13
    verbatim := "(2) Where any special or local law prescribes for any suit, appeal or application a period of limitation different from the period prescribed therefor by the first schedule, the provisions of section 3 shall apply, as if such period were prescribed therefor in that schedule, and for the purpose of determining any period of limitation prescribed for any suit, appeal or application by any special or local law | (a) the provisions contained in section 4, sections 9 to 18, and section 22 shall apply only in so far as, and to the extent to which, they are not expressly excluded by such special or local law; and | (b) the remaining provisions of this Act shall not apply." }

/-- Limitation Act, 1908 computation for a special-law suit, appeal or application **before a
Court**, with base period `limitDays` from `triggerDay`. The Limitation Act regulates
proceedings in Courts: `s. 29(2)` carries `ss. 4, 9–18, 22` into a special or local law's
period for such proceedings, and it does **not** of its own force extend a period fixed for
an appeal to an executive officer or authority (such as the W.P. Ord. XI of 1962 `s. 6`
appeal, which is modelled separately and solely by `wpuAppealTimely`). The computation:
* Under `s. 12(1)–(2)`, `triggerDay` is already excluded by taking `triggerDay + limitDays`
  as the base expiry day; `additionalExcludedDays` counts additional excluded days such as
  the time requisite for obtaining a certified copy of the order (`s. 12(2)`).
* Under `s. 4`, if `expiryDay = triggerDay + limitDays + additionalExcludedDays` falls when
  the Court is closed and it reopens on `r > expiryDay`, filing on `r` is timely as of right.
* Under `s. 29(2)(b)`, `s. 5` condonation does **not** apply to a special law unless
  expressly extended by that special law (`s5Applicable = true`). -/
def withinLimitationPeriod (triggerDay filingDay limitDays additionalExcludedDays : Nat)
    (reopeningDayIfClosed : Option Nat) (s5Applicable condoned : Bool) : Bool :=
  let expiryDay := triggerDay + limitDays + additionalExcludedDays
  decide (triggerDay ≤ filingDay) &&
    (decide (filingDay ≤ expiryDay) ||
     (match reopeningDayIfClosed with
      | some r => decide (expiryDay < r) && decide (filingDay = r)
      | none => false) ||
     (s5Applicable && condoned))

/-- **Limitation Act s. 29(2) invariants:** pre-trigger filing is never timely; s. 4 extends
filing to reopening day `r > expiryDay` without s. 5; and where s. 5 is not made applicable
by the special law (`s5Applicable = false`), condonation cannot save a late filing on `r + 1`. -/
theorem withinLimitationPeriod_invariants (t limit excl r : Nat)
    (hr : t + limit + excl < r) :
    (∀ f, f < t → withinLimitationPeriod t f limit excl (some r) true true = false) ∧
    withinLimitationPeriod t r limit excl (some r) false false = true ∧
    withinLimitationPeriod t (r + 1) limit excl (some r) false true = false := by
  have htr : t ≤ r :=
    Nat.le_trans (z_le_add_right t limit)
      (Nat.le_trans (z_le_add_right (t + limit) excl) (Nat.le_of_lt hr))
  refine ⟨?_, ?_, ?_⟩
  · intro f hft
    dsimp only [withinLimitationPeriod]
    rw [decide_eq_false (Nat.not_le_of_gt hft)]; rfl
  · dsimp only [withinLimitationPeriod]
    rw [decide_eq_true htr, decide_eq_true hr, decide_eq_true rfl]
    cases decide (r ≤ t + limit + excl) <;> rfl
  · dsimp only [withinLimitationPeriod]
    have hnotle : ¬ (r + 1 ≤ t + limit + excl) :=
      Nat.not_le_of_gt (Nat.lt_trans hr (Nat.lt_succ_self r))
    have hneq : ¬ (r + 1 = r) := fun h => by
      have hlt : r < r + 1 := Nat.lt_succ_self r
      rw [h] at hlt
      exact Nat.lt_irrefl r hlt
    rw [decide_eq_false hnotle, decide_eq_false hneq, z_and_false_right]
    cases decide (t ≤ r + 1) <;> rfl

/-- **Limitation Act court-proceeding illustration (NOT the W.P. Ord. XI of 1962 `s. 6`
executive appeal):** for a 30-day special-law period in a proceeding before a *Court*, with
5 days requisite for obtaining a copy excluded under `s. 12(2)`, filing on day 45 is timely
and on day 46 is late even if `"condoned"` (`s. 29(2)(b)` excludes `s. 5` unless the special
law extends it), while `s. 4` admits filing on the day the Court re-opens. -/
theorem limitation_act_court_proceeding_illustration :
    withinLimitationPeriod 10 45 30 5 none false false = true ∧
    withinLimitationPeriod 10 46 30 5 none false true = false ∧
    withinLimitationPeriod 10 47 30 5 (some 47) false false = true := by
  decide +kernel

/-- Statutory finality / court-ouster overlay reflecting settled Pakistani constitutional law:
an ordinary federal or provincial statutory ouster clause (`"shall be final and shall not be
questioned by or before any court"`) bars ordinary civil-court challenges, **but does not
oust the High Court's constitutional judicial review jurisdiction under Article 199 of the
Constitution of Pakistan, 1973** for acts without jurisdiction, *coram non judice*, or *mala
fide*. -/
inductive ReviewForum where
  | ordinaryCivilCourt
  | highCourtArt199JurisdictionalReview
  deriving DecidableEq, Repr

def ousterPermitsChallenge (forum : ReviewForum) (withoutJurisdictionOrMalaFide : Bool) : Bool :=
  match forum with
  | .ordinaryCivilCourt => false
  | .highCourtArt199JurisdictionalReview => withoutJurisdictionOrMalaFide

/-! ## 1. Publication of the Holy Quran (Elimination of Printing and Recording Errors) Act, 1973
       (Act No. LIV of 1973, as amended by Acts XXXVIII of 1976, X of 1987, and II of 2024)

**Primary-source drafting notes discovered in the official PDF:**
* By Act No. II of 2024 (`ss. 2–5`), territorial extent in `s. 1(2)` was substituted to
  `"Islamabad Capital Territory"` and registration in `s. 3` to the `"Auqaf Directorate,
  Islamabad Capital Territory"`.
* Act No. II of 2024 replaced the `"Committee of Ulema"` in `s. 4` with the `"Quran Board"`
  and inserted `s. 2(g)` defining `"Quran Board"`. The printed `s. 2(b)` (`"Committee" means
  the Committee of Ulema appointed under section 4`) is still in the text: footnote 2 on p. 2
  (`"Subs., re-numbered and ins. by Act No. II of 2024, ss. 2-3"`) marks its clause letter as
  re-numbered by the 2024 Act, so the definition was **retained and re-numbered**, not
  overlooked. It is nonetheless an **orphaned / unused definition**: `s. 4` no longer
  appoints a Committee of Ulema and no other provision of the printed Act uses `"Committee"`.
* Printed spelling typos in the official PDF: `s. 2(d)` `"demaged"` (for `"damaged"`),
  `s. 2(e)` `"religious treaties"` (for `"religious treatises"`, contrast `ss. 5A–5B`), and
  `s. 5(6)` `"which injuries its sanctity"` (for `"injures"`).
* Crucially, `s. 6(1)` fixes a **minimum fine floor of Rs. 20,000 (`not less than twenty
  thousand rupees`) with NO express upper fine ceiling** — so PPC `s. 63` / GCA `s. 25`
  non-excessiveness governs the upper bound! -/

def quranExtentAndDefsText : StatutoryText :=
  { act := "Publication of the Holy Quran (Elimination of Printing and Recording Errors) Act, 1973 (LIV of 1973)"
    citation := "ss. 1(1)–(2), 2(b), (c)–(e), (g)–(j)"
    pdfFile := quranPdf
    pdfPage := 2
    verbatim := "(1) This Act may be called the Publication of the Holy Quran (Elimination of Printing and Recording Errors) Act, 1973. (2) It extends to the whole of Islamabad Capital Territory. | (b) “Committee” means the Committee of Ulema appointed under section 4; (c) “damaged or Shaheed copy of the Holy Quran” includes: (i) a sub-standard copy of the Quran, damaged or worn-out pages of the Holy Quran; (ii) any other material in the form of book, magazine, card, bill, flex etc. that contains Arabic Text of the Holy Quran; (d) “disposal” means collection and storage of demaged or shaheed copy of the Holy Quran and includes its burial under the ground or its disposal in the sea or river or re-cycling it in such manner as conforms to its holiness and sanctity; (e) “Holy Quran” means the Holy Quran in the Arabic text, published in complete form, or in the form of parts (Paras) or Chapters (Surahs), but does not include extracts published in text-books or prayer-books or religious treaties; | (g) “Quran Board” means the Board constituted under section 4; | (j) “standard copy” means a copy of the Holy Quran authenticated by the Quran Board as correct and free from errors of printing." }

/-- Statutory publication forms for testing `s. 2(e)` scope of `"Holy Quran"`. -/
inductive QuranPublicationForm where
  | completeArabicText
  | paraPartsArabicText
  | surahChaptersArabicText
  | textbookExtract
  | prayerBookExtract
  | religiousTreatiseExtract
  deriving DecidableEq, Repr

/-- Section 2(e): `"Holy Quran"` covers the Arabic text in complete form, Paras, or Surahs,
and excludes extracts published in text-books, prayer-books, or religious treatises.
(Note: `ss. 5A` and `5B` separately extend to such extracts!) -/
def quranInS2eScope : QuranPublicationForm → Bool
  | .completeArabicText       => true
  | .paraPartsArabicText      => true
  | .surahChaptersArabicText  => true
  | .textbookExtract          => false
  | .prayerBookExtract        => false
  | .religiousTreatiseExtract => false

/-- Ways of dealing with a damaged or Shaheed copy, classified against `s. 2(d)`:
`"disposal" means collection and storage of demaged or shaheed copy of the Holy Quran and
includes its burial under the ground or its disposal in the sea or river or re-cycling it in
such manner as conforms to its holiness and sanctity`. Collection and storage is the core
(`"means"`) limb; burial, sea-or-river disposal, and sanctity-conforming re-cycling are the
`"includes"` limbs. `methodNotNamedInS2d` is a **modelling bucket, not statutory text**: the
Act names no prohibited method, so anything else (ordinary waste disposal, burning,
re-cycling that does not conform to holiness and sanctity) simply falls outside the
definition. -/
inductive QuranDisposalMethod where
  | collectionAndStorage
  | burialUnderGround
  | seaOrRiver
  | sanctityConformingRecycling
  | methodNotNamedInS2d
  deriving DecidableEq, Repr

/-- Section 2(d): whether a method falls within the statutory definition of `"disposal"`.
The definition is read as exhaustive (`"means ... and includes"`), which is a construction of
the text rather than an express prohibition of any other named method. -/
def quranDisposalWithinS2dDefinition : QuranDisposalMethod → Bool
  | .collectionAndStorage        => true
  | .burialUnderGround           => true
  | .seaOrRiver                  => true
  | .sanctityConformingRecycling => true
  | .methodNotNamedInS2d         => false

/-- Section 5C (quoted in `quranS5ProvisoAndSubsText` below): `A publisher or a recording
company shall make suitable arrangements in the prescribed manner for disposal of damaged or
shaheed copy of the Holy Quran`. The duty is met only by arrangements for `"disposal"` as
defined in `s. 2(d)` that are also made in the manner prescribed by rules (`s. 2(f)`, `s. 8`);
the detailed manner is left to those rules and is not fixed by the Act itself. -/
def quranS5CDisposalArrangementCompliant (method : QuranDisposalMethod)
    (arrangedInPrescribedManner : Bool) : Bool :=
  quranDisposalWithinS2dDefinition method && arrangedInPrescribedManner

def quranRegAndBoardText : StatutoryText :=
  { act := "Publication of the Holy Quran (Elimination of Printing and Recording Errors) Act, 1973 (LIV of 1973)"
    citation := "ss. 3, 4(1)–(4)"
    pdfFile := quranPdf
    pdfPage := 3
    verbatim := "3. Registration of publishers and recording companies.___Any publisher who intends to publish , and any recording company which intends to record, the Holy Qur’an shall get himself or itself registered with the Auqaf Directorate, Islamabad Capital Territory, ***, on payment of such fee and on such terms and conditions as may be prescribed. 4. Quran Board.___(1) The Federal Government shall constitute a Quran Board comprising prominent Ulema, Huffaz and Qaris of all schools of thought amongst Muslims. (2) The Federal Government shall in the prescribed manner cause a copy of the Holy Quran to be prepared and shall forward it to the Quran Board for authentication as a standard copy. (3) The Federal Government shall in the prescribed manner keep the standard copy in the Government archives for safe custody including to upload it on website of the Division to which business of religious affairs stands allocated. (4) The Quran Board shall recommend steps for error-free printing and publication or recording of the Holy Quran and shall, subject to the direction of the Government, supervise the work of error-free printing and publication and recording of the Holy Quran including uploading the copies on the Internet." }

/-- Section 3: a publisher or recording company may lawfully publish or record the Holy
Quran only if registered with the Auqaf Directorate, Islamabad Capital Territory. -/
def quranRegistrationCompliant (registeredWithAuqafICT : Bool) : Bool :=
  registeredWithAuqafICT

def quranPublishingText : StatutoryText :=
  { act := "Publication of the Holy Quran (Elimination of Printing and Recording Errors) Act, 1973 (LIV of 1973)"
    citation := "s. 5(1)–(4)"
    pdfFile := quranPdf
    pdfPage := 3
    verbatim := "5. Publishing of the Holy Quran.___(1) A publisher may print the Holy Quran in off-set, photostate, photo-block or any other modern system of printing but he shall not print it in litho process. (2) In printing the Holy Quran, a publisher shall use paper the use of which is not prohibited by the Federal Government. (3) Every publisher shall get his specimen copy , and every recording company shall get its specimen record, of the Holy Quran compared with the text of the standard copy by a person holding a diploma from a religious institution or a certificate of Moulvi Fazil or a qualified Qari who is also a Hafiz or a person trained in the job of proof reading in Arabic and have a certificate recorded by such person at the end to the effect that the text and references do not contain any error. (4) The publisher shall ensure— (a) that the serial number of every Chapter (Surah) is printed on every page and the serial number of every Ayah is inserted within the sign of conclusion (o) of every Ayah; (b) that the cover page of every edition of the Holy Quran clearly bears the name of the publisher, the name of the printing press, and the year of publication; (c) that every page of the Holy Quran bears the indication given in the illustration in the Schedule; and (d) that on detection of any error or omission in the printed Holy Quran the leaf on which it occurs is replaced by a fresh leaf free from such error and omission in each copy:" }

/-- Printing process categories under `s. 5(1)`. -/
inductive QuranPrintingProcess where
  | offset
  | photostate
  | photoBlock
  | otherModern
  | litho
  deriving DecidableEq, Repr

/-- Section 5(1)–(2): printing method and paper legality. Litho process is prohibited. -/
def quranPrintProcessAndPaperLawful (proc : QuranPrintingProcess)
    (paperProhibitedByFedGovt : Bool) : Bool :=
  (match proc with
   | .litho => false
   | _      => true) && !paperProhibitedByFedGovt

/-- Section 5(3): statutory qualifications for a person competent to compare a specimen copy
or specimen record with the standard copy and record the error-free certificate. Note that a
Qari qualifies under the third limb only if **also a Hafiz**. -/
structure QuranCertifierCreds where
  religiousInstitutionDiploma : Bool
  moulviFazilCertificate      : Bool
  qualifiedQari               : Bool
  hafiz                       : Bool
  trainedArabicProofReader    : Bool
  deriving DecidableEq, Repr

def quranCertifierQualified (c : QuranCertifierCreds) : Bool :=
  c.religiousInstitutionDiploma || c.moulviFazilCertificate ||
    (c.qualifiedQari && c.hafiz) || c.trainedArabicProofReader

/-- Section 5(4)(b): cover page of every edition of the Holy Quran must bear all three
mandatory particulars — publisher name, printing press name, and year of publication. -/
def quranCoverPageCompliant (hasPublisherName hasPressName hasPublicationYear : Bool) : Bool :=
  hasPublisherName && hasPressName && hasPublicationYear

def quranS5ProvisoAndSubsText : StatutoryText :=
  { act := "Publication of the Holy Quran (Elimination of Printing and Recording Errors) Act, 1973 (LIV of 1973)"
    citation := "ss. 5(4) proviso, 5(5), 5(5a), 5(6), 5A, 5B, 5C"
    pdfFile := quranPdf
    pdfPage := 4
    verbatim := "Provided that he shall not be penalized for non-compliance with the provisions of paragraphs (a) and (c) unless he is found negligent in the performance of his duty. (5) No translation of the Holy Quran shall be published or recorded without its Arabic text. (5a) Arabic text of the Holy Quran shall not be printed on newspapers, flexes, cards, hand bills, brochures or on any other such disposable forms, and only its translation shall be printed in such forms where required. (6) No record of the Holy Qur’an which injuries its sanctity in any form shall be prepared. 5A. Literal distortion of the text of Ayah.—Where, in a copy or record of the Holy Quran or in any extract thereof published in a text-book, prayerbook, religious treatise or otherwise, an Ayah has been so literally distorted, either by change of a word, or of sequence, or of Aarab, as to alter its meaning, the printer or publisher thereof or, as the case may be, recording company, whether registered under this Act or not, shall, unless he or it can prove that such distortion occurred only due to a printing or mechanical error, be liable to the punishment provided for in section 6. 5B. Translation or interpretation of the Holy Qur’an contrary to belief of Muslims.— Where, in a copy or record of the Holy Qur’an, or in any extract thereof published in a text book, prayer book, religious treatise or other book, an Ayah of the Holy Qur’an is translated, interpreted or commented upon by a non Muslim contrary to the belief of Muslims, the author, printer or publisher, or the person who prepared the record, whether registered under this Act or not, shall, unless he can prove that such translation, interpretation or commentary occurred only due to a printing or mechanical error, be liable to the punishment provided for in section 6. 5C. Disposal of damaged or shaheed copies. ___A publisher or a recording company shall make suitable arrangements in the prescribed manner for disposal of damaged or shaheed copy of the Holy Quran." }

/-- Section 5(4) & proviso: penalty exposure for `s. 5(4)(a)–(d)` non-compliance.
Non-compliance with `(b)` (cover details) or `(d)` (fresh-leaf replacement of detected error)
is unconditionally penalizable; non-compliance with `(a)` (Surah/Ayah serial numbers) or
`(c)` (Schedule page illustration) is penalizable **only if** the publisher is found
negligent in the performance of duty. -/
def quranS5Sub4Penalizable (aOk bOk cOk dOk foundNegligent : Bool) : Bool :=
  !bOk || !dOk || ((!aOk || !cOk) && foundNegligent)

/-- Section 5(5) & 5(5a): translation publication legality.
* On ordinary copies/records (`isDisposableForm = false`): translation requires Arabic text.
* On disposable forms (newspapers, flexes, cards, hand bills, brochures; `isDisposableForm =
  true`): Arabic text is prohibited, and only translation may be printed where required. -/
def quranTranslationFormLawful (isDisposableForm includesArabicText : Bool) : Bool :=
  if isDisposableForm then !includesArabicText else includesArabicText

/-- Section 5A: liability for literal distortion of an Ayah (by word, sequence, or Aarab
altering meaning), whether in a full copy, record, or extract, and **whether registered or
not**, unless the accused proves it occurred **only** due to a printing or mechanical error. -/
def quranS5ALiable (ayahMeaningAltered provedOnlyPrintingOrMechError : Bool) : Bool :=
  ayahMeaningAltered && !provedOnlyPrintingOrMechError

/-- Section 5B: liability where a non-Muslim translates, interprets, or comments upon an
Ayah contrary to Muslim belief (whether registered or not), subject to the same
printing/mechanical-error defence. -/
def quranS5BLiable (byNonMuslim contraryToMuslimBelief
    provedOnlyPrintingOrMechError : Bool) : Bool :=
  byNonMuslim && contraryToMuslimBelief && !provedOnlyPrintingOrMechError

def quranScheduleText : StatutoryText :=
  { act := "Publication of the Holy Quran (Elimination of Printing and Recording Errors) Act, 1973 (LIV of 1973)"
    citation := "The Schedule [See s. 5(4)(c)]"
    pdfFile := quranPdf
    pdfPage := 5
    verbatim := "THE SCHEDULE See section 5(4) (c) Illustration Upper side of the page Serial number of Surah with caption as Page number Serial number of Para with opening words as Lower side of the page Serial number of Surah with serial number of the concluding Ayah on the page as Manzil Serial Number of Surah with opening Ayah on the page as" }

/-- Schedule (`s. 5(4)(c)`): all six statutory page-header / page-footer indications
(upper side: Surah number+caption, page number, Para number+opening words; lower side:
Surah+concluding Ayah, Manzil, Surah+opening Ayah). -/
def quranSchedulePageIndicationsComplete (upperSurahCaption upperPageNo upperParaOpening
    lowerConcludingAyah lowerManzil lowerOpeningAyah : Bool) : Bool :=
  upperSurahCaption && upperPageNo && upperParaOpening &&
    lowerConcludingAyah && lowerManzil && lowerOpeningAyah

/-- **Logical inversion between `s. 5(5)` and `s. 5(5a)`:** ordinary publications/records of
a translation MUST include the Arabic text, whereas disposable forms (newspapers, flexes,
cards, hand bills, brochures) MUST exclude it — exact Boolean negation for every input. -/
theorem quran_s5_s5a_arabic_text_inversion (includesArabic : Bool) :
    quranTranslationFormLawful false includesArabic =
      !quranTranslationFormLawful true includesArabic := by
  cases includesArabic <;> rfl

/-- **Holy Quran printing, certification, cover/Schedule, disposable-form & distortion rules:** -/
theorem quran_printing_certifier_and_distortion_rules :
    quranRegistrationCompliant true = true ∧
    quranRegistrationCompliant false = false ∧
    quranInS2eScope .completeArabicText = true ∧
    quranInS2eScope .textbookExtract = false ∧
    quranDisposalWithinS2dDefinition .collectionAndStorage = true ∧
    quranDisposalWithinS2dDefinition .burialUnderGround = true ∧
    quranDisposalWithinS2dDefinition .seaOrRiver = true ∧
    quranDisposalWithinS2dDefinition .sanctityConformingRecycling = true ∧
    quranDisposalWithinS2dDefinition .methodNotNamedInS2d = false ∧
    quranS5CDisposalArrangementCompliant .collectionAndStorage true = true ∧
    quranS5CDisposalArrangementCompliant .burialUnderGround false = false ∧
    quranS5CDisposalArrangementCompliant .methodNotNamedInS2d true = false ∧
    quranPrintProcessAndPaperLawful .offset false = true ∧
    quranPrintProcessAndPaperLawful .litho false = false ∧
    quranPrintProcessAndPaperLawful .offset true = false ∧
    quranCertifierQualified ⟨false, false, true, false, false⟩ = false ∧
    quranCertifierQualified ⟨false, false, true, true, false⟩ = true ∧
    quranCoverPageCompliant true true true = true ∧
    quranCoverPageCompliant true false true = false ∧
    quranSchedulePageIndicationsComplete true true true true true true = true ∧
    quranSchedulePageIndicationsComplete true true true true false true = false ∧
    quranS5Sub4Penalizable false true false true false = false ∧
    quranS5Sub4Penalizable false true true true true = true ∧
    quranS5Sub4Penalizable true true true false false = true ∧
    quranTranslationFormLawful false true = true ∧
    quranTranslationFormLawful false false = false ∧
    quranTranslationFormLawful true false = true ∧
    quranTranslationFormLawful true true = false ∧
    quranS5ALiable true false = true ∧
    quranS5ALiable true true = false ∧
    quranS5BLiable true true false = true ∧
    quranS5BLiable false true false = false := by
  decide +kernel

def quranPenaltyAndCorpText : StatutoryText :=
  { act := "Publication of the Holy Quran (Elimination of Printing and Recording Errors) Act, 1973 (LIV of 1973)"
    citation := "ss. 6(1)–(2), 7"
    pdfFile := quranPdf
    pdfPage := 4
    verbatim := "(1) A printer or publisher who, or a recording company which, contravenes any provision of this Act or the rules made thereunder, or a person in whose voice a record is prepared, or a person who has certified, under sub-section (3) of section 5, a specimen copy, or record, of the Holy Qur’an which is not in conformity with the provisions of this Act shall be liable to imprisonment for a term which may extend to three years, or with fine amounting to not less than twenty thousand rupees, or with both. (2) The registration under section 3 of a publisher who , or recording company which, is convicted of an offence under sub-section (1) may be cancelled. 7. Offences by corporations.—If the person guilty of an offence under sub-section (1) of section 6 is a company or other body corporate, every director, manager, secretary or other officer thereof shall, unless he proves that the offence was committed without his knowledge or that he exercised all due diligence to prevent the commission thereof, be deemed to be guilty of such offence." }

/-- Five statutory actor classes exposed to `s. 6(1)` liability; only `s. 3`-registrable
publishers and recording companies are exposed to `s. 6(2)` registration cancellation. -/
inductive QuranS6Actor where
  | printer
  | publisher
  | recordingCompany
  | reciterVoiceArtist
  | specimenCertifier
  deriving DecidableEq, Repr

def quranS6Sub2RegistrationCancellable (actor : QuranS6Actor) (convictedUnderS6Sub1 : Bool) : Bool :=
  convictedUnderS6Sub1 &&
    match actor with
    | .publisher | .recordingCompany => true
    | _                              => false

/-- Section 6(1) sentencing band (as amended by Act II of 2024): imprisonment up to **3 years**
(either description via GCA `s. 3(26)`), **OR** fine **not less than Rs. 20,000** (no express
upper rupee cap — PPC `s. 63` / GCA `s. 25` non-excessiveness governs!), **OR both**. -/
def quranS6Band : SentenceBand :=
  { termUnit  := .years
    minTerm   := 0
    maxTerm   := 3
    minFineRs := 20000
    maxFineRs := none
    reqKind   := .eitherDescription
    mode      := .eitherOrBoth }

/-- Section 7: corporate officer deemed guilty of a company's `s. 6(1)` offence unless the
officer proves lack of knowledge **or** exercise of all due diligence. -/
def quranCorporateOfficerGuilty (companyGuilty provedWithoutKnowledge
    provedDueDiligence : Bool) : Bool :=
  companyGuilty && !provedWithoutKnowledge && !provedDueDiligence

/-- **Universal s. 6(1) fine-floor & PPC s. 63 non-excessiveness theorem:**
(1) ANY fine-only sentence strictly below Rs. 20,000 is unlawful regardless of excessiveness;
(2) ANY fine-only sentence `≥ Rs. 20,000` is lawful iff judged not excessive under PPC `s. 63`
via General Clauses Act, 1897 `s. 25`. -/
theorem quran_s6_fine_floor_and_ppc63_universal (f : Nat) (k : ImprisonmentKind) :
    (f < 20000 → ∀ ne, sentenceWithinBand quranS6Band 0 k f ne = false) ∧
    (20000 ≤ f →
      sentenceWithinBand quranS6Band 0 k f true = true ∧
      sentenceWithinBand quranS6Band 0 k f false = false) := by
  refine ⟨?_, ?_⟩
  · intro hlt ne
    dsimp only [sentenceWithinBand, quranS6Band, termWithinBand, fineWithinBand]
    have hnot : ¬ (20000 ≤ f) := Nat.not_le_of_gt hlt
    rw [decide_eq_false hnot, z_and_false_right]
    rfl
  · intro hge
    have hpos : 0 < f := Nat.lt_of_lt_of_le (by decide +kernel : 0 < 20000) hge
    refine ⟨?_, ?_⟩
    · dsimp only [sentenceWithinBand, quranS6Band, termWithinBand, fineWithinBand]
      rw [decide_eq_true hpos, decide_eq_true hge]; rfl
    · dsimp only [sentenceWithinBand, quranS6Band, termWithinBand, fineWithinBand]
      rw [decide_eq_true hpos, decide_eq_true hge]; rfl

/-- **Holy Quran Act s. 6(1)–(2) concrete boundary checks & s. 7 corporate liability:** -/
theorem quran_penalty_floor_and_corporate_liability :
    sentenceWithinBand quranS6Band 0 .simple 0 true = false ∧
    sentenceWithinBand quranS6Band 0 .simple 19999 true = false ∧
    sentenceWithinBand quranS6Band 0 .simple 20000 true = true ∧
    sentenceWithinBand quranS6Band 0 .simple 500000 true = true ∧
    sentenceWithinBand quranS6Band 0 .simple 20000 false = false ∧
    sentenceWithinBand quranS6Band 3 .rigorous 0 true = true ∧
    sentenceWithinBand quranS6Band 4 .rigorous 0 true = false ∧
    sentenceWithinBand quranS6Band 3 .simple 25000 true = true ∧
    quranS6Sub2RegistrationCancellable .publisher true = true ∧
    quranS6Sub2RegistrationCancellable .recordingCompany true = true ∧
    quranS6Sub2RegistrationCancellable .specimenCertifier true = false ∧
    quranS6Sub2RegistrationCancellable .publisher false = false ∧
    quranCorporateOfficerGuilty true false false = true ∧
    quranCorporateOfficerGuilty true true false = false ∧
    quranCorporateOfficerGuilty true false true = false := by
  decide +kernel

/-! ## 2. Foreign Cultural Associations (Regulation of Functioning) Act, 1975
       (Act No. LXXIX of 1975)

**Primary-source notes:**
* The Act contains **no suspension power** (only conditional registration under `s. 3(4)–(5)`
  and dissolution under `s. 5`).
* Existing associations must apply for registration within **one month of the coming into
  force of the rules** (`s. 3(5)`), not one month of commencement of the Act. `"Month"` is a
  British-calendar month (General Clauses Act, 1897 `s. 3(33)`), so the window is computed on
  validated calendar dates and closes on the corresponding date of the next month — rules in
  force on 1 May admit an application up to 1 June, **not** up to 30 June.
* `s. 5(2)` fixes a **60% (`3/5`)** member threshold to apply for dissolution; `s. 5(4)` sets
  no fixed statutory deadline for applying for review and includes a statutory finality and
  court-ouster clause (subject to High Court judicial review under Constitution Art. 199). -/

def fcaFormationText : StatutoryText :=
  { act := "Foreign Cultural Associations (Regulation of Functioning) Act, 1975 (LXXIX of 1975)"
    citation := "ss. 3(2)–(5)"
    pdfFile := fcaPdf
    pdfPage := 2
    verbatim := "(2) A foreign cultural association shall have only one head office, but may, with the prior permission in writing of the Federal Government, set up a branch at the principal seat of a Provincial Government. (3) Every foreign cultural association shall appoint its President with the approval of the Federal Government in the prescribed manner. (4) No new foreign cultural association shall be set up or shall start functioning unless registered by the Federal Government and such registration may be granted subject to such conditions as the Federal Government may specify. (5) An existing foreign cultural association shall apply in the prescribed manner for registration within one month of the coming into force of the rules to be made under this Act and the Federal Government may grant registration subject to such conditions as it may specify." }

/-- Section 3(2): lawful office/branch structure — exactly one head office, and any branch
requires both (i) location at the principal seat of a Provincial Government and (ii) prior
written permission of the Federal Government. -/
def fcaOfficeStructureLawful (headOfficeCount : Nat) (hasBranch branchAtProvincialSeat
    priorWrittenFedPerm : Bool) : Bool :=
  decide (headOfficeCount = 1) &&
    (!hasBranch || (branchAtProvincialSeat && priorWrittenFedPerm))

/-- Section 3(5): an existing association `shall apply in the prescribed manner for
registration within one month of the coming into force of the rules`. Both dates must be
valid Gregorian dates; the application must not precede the coming into force of the rules
and must be made **not later than the corresponding date of the next calendar month**
(`CalendarDate.addOneMonth`, General Clauses Act `s. 3(33)`). Month numbers alone are never
compared, so 1 May → 30 June is out of time. (`s. 3(4)`, the separate pre-registration ban
on new associations, has no clock.) -/
def fcaExistingRegistrationTimely (rulesInForceDate applicationDate : CalendarDate) : Bool :=
  validGregorianDate rulesInForceDate && validGregorianDate applicationDate &&
    dateLE rulesInForceDate applicationDate &&
    dateLE applicationDate rulesInForceDate.addOneMonth

def fcaAccountsAndDissolutionText : StatutoryText :=
  { act := "Foreign Cultural Associations (Regulation of Functioning) Act, 1975 (LXXIX of 1975)"
    citation := "ss. 4(1), 5(2)–(4), 6"
    pdfFile := fcaPdf
    pdfPage := 3
    verbatim := "(1) Every foreign cultural association shall___ (a) maintain audited accounts in the prescribed manner; (b) pay all moneys received by it into a separate account kept in its name at a bank which is a scheduled bank within the meaning of the State Bank of Pakistan Act, 1956 (XXXIII of 1956); | (2) Not less than sixty per cent of the members of a foreign cultural association may make an application to the Federal Government in the prescribed manner for making an order for the dissolution of the association. (3) If an application is made to it under sub-section (2), or if it has reason to believe that a foreign cultural association has acted or is acting in contravention of its constitution or of the provisions of section 3, the Federal Government may, by order in writing after giving the association an opportunity of being heard, direct that the association shall stand dissolved on and from such date as may be specified in the order. (4) Where an order of dissolution has been made otherwise than on an application made under sub-section (2), the foreign cultural association to which the order relates or any member thereof aggrieved by the order may apply to the Federal Government for a review of the order; and the order of the Federal Government passed after giving the applicant an opportunity of being heard shall be final and shall not be questioned, or be permitted to be questioned, by or before any court. | 6. Consequences of dissolution.___ Where any foreign cultural association is dissolved, the association or any of its members shall not engage itself or himself in any activities other than such as may be necessary for the winding up of its affairs." }

/-- Section 5(2): valid member-initiated dissolution application requires **not less than 60%**
of the members (`60 * totalMembers ≤ 100 * applicants`, with `0 < totalMembers`). -/
def fcaDissolutionApplicationValid (applicants totalMembers : Nat) : Bool :=
  fractionAtLeast applicants totalMembers 60 100

/-- Section 5(3): dissolution order procedural legality — requires either a valid `s. 5(2)`
application OR Federal Government reason to believe contravention of constitution / `s. 3`,
AND **always** requires an opportunity of being heard plus a written order. -/
def fcaDissolutionOrderLawful (validS5Sub2App reasonToBelieveContravention
    opportunityOfHearingGiven writtenOrder : Bool) : Bool :=
  (validS5Sub2App || reasonToBelieveContravention) && opportunityOfHearingGiven && writtenOrder

/-- Section 5(4): review eligibility (only when dissolved *otherwise than* on a `s. 5(2)`
member application) and constitutional-review overlay (`ousterPermitsChallenge` bars ordinary
civil courts while preserving High Court Art. 199 review for lack of jurisdiction or
*mala fides*). -/
def fcaReviewAvailable (dissolvedOnMemberApp : Bool) : Bool := !dissolvedOnMemberApp

/-- Section 6: once dissolved, only winding-up activities are lawful. -/
def fcaPostDissolutionActivityLawful (isDissolved necessaryForWindingUp : Bool) : Bool :=
  !isDissolved || necessaryForWindingUp

/-- **Foreign Cultural Associations formation, calendar-month registration window, 60%
dissolution, hearing & ouster overlay:** rules in force on 1 May 2025 admit an application
on 1 May or 1 June but **not** on 2 June or 30 June (the old month-number subtraction wrongly
accepted 30 June), nor one made before the rules; 31 January clamps to 28 February (29 in
leap year 2024); 15 December runs to 15 January of the next year; an impossible date such as
31 June is rejected. -/
theorem fca_registration_dissolution_and_ouster :
    fcaOfficeStructureLawful 1 false false false = true ∧
    fcaOfficeStructureLawful 2 false false false = false ∧
    fcaOfficeStructureLawful 1 true true true = true ∧
    fcaOfficeStructureLawful 1 true false true = false ∧
    fcaOfficeStructureLawful 1 true true false = false ∧
    fcaExistingRegistrationTimely ⟨2025, 5, 1⟩ ⟨2025, 5, 1⟩ = true ∧
    fcaExistingRegistrationTimely ⟨2025, 5, 1⟩ ⟨2025, 6, 1⟩ = true ∧
    fcaExistingRegistrationTimely ⟨2025, 5, 1⟩ ⟨2025, 6, 2⟩ = false ∧
    fcaExistingRegistrationTimely ⟨2025, 5, 1⟩ ⟨2025, 6, 30⟩ = false ∧
    fcaExistingRegistrationTimely ⟨2025, 5, 1⟩ ⟨2025, 4, 30⟩ = false ∧
    fcaExistingRegistrationTimely ⟨2025, 5, 31⟩ ⟨2025, 6, 30⟩ = true ∧
    fcaExistingRegistrationTimely ⟨2025, 5, 31⟩ ⟨2025, 7, 1⟩ = false ∧
    fcaExistingRegistrationTimely ⟨2025, 1, 31⟩ ⟨2025, 2, 28⟩ = true ∧
    fcaExistingRegistrationTimely ⟨2025, 1, 31⟩ ⟨2025, 3, 1⟩ = false ∧
    fcaExistingRegistrationTimely ⟨2024, 1, 31⟩ ⟨2024, 2, 29⟩ = true ∧
    fcaExistingRegistrationTimely ⟨2025, 12, 15⟩ ⟨2026, 1, 15⟩ = true ∧
    fcaExistingRegistrationTimely ⟨2025, 12, 15⟩ ⟨2026, 1, 16⟩ = false ∧
    fcaExistingRegistrationTimely ⟨2025, 5, 1⟩ ⟨2025, 5, 32⟩ = false ∧
    fcaExistingRegistrationTimely ⟨2025, 6, 31⟩ ⟨2025, 7, 1⟩ = false ∧
    fcaDissolutionApplicationValid 6 10 = true ∧
    fcaDissolutionApplicationValid 5 10 = false ∧
    fcaDissolutionApplicationValid 3 5 = true ∧
    fcaDissolutionApplicationValid 0 0 = false ∧
    fcaDissolutionOrderLawful true false true true = true ∧
    fcaDissolutionOrderLawful true false false true = false ∧
    fcaReviewAvailable false = true ∧
    fcaReviewAvailable true = false ∧
    ousterPermitsChallenge .ordinaryCivilCourt true = false ∧
    ousterPermitsChallenge .highCourtArt199JurisdictionalReview true = true ∧
    fcaPostDissolutionActivityLawful true false = false ∧
    fcaPostDissolutionActivityLawful true true = true := by
  decide +kernel

def fcaGovtServantText : StatutoryText :=
  { act := "Foreign Cultural Associations (Regulation of Functioning) Act, 1975 (LXXIX of 1975)"
    citation := "s. 7"
    pdfFile := fcaPdf
    pdfPage := 3
    verbatim := "7. Government servant not to become member of a foreign cultural association.___ Without prejudice to the provisions of any law for the time being in force no person in the service of the Federal Government or a Provincial Government shall, without the prior permission in writing of such Government, become a member or office-bearer of any foreign cultural association." }

/-- Section 7: a Federal or Provincial Government servant may become a member or
office-bearer of a foreign cultural association only with prior written permission of such
Government. -/
def fcaGovtServantMembershipLawful (isFedOrProvGovtServant
    priorWrittenPermissionOfEmployerGovt : Bool) : Bool :=
  !isFedOrProvGovtServant || priorWrittenPermissionOfEmployerGovt

def fcaForeignAidAndPropagandaText : StatutoryText :=
  { act := "Foreign Cultural Associations (Regulation of Functioning) Act, 1975 (LXXIX of 1975)"
    citation := "ss. 8, 9, 10, 11, 12"
    pdfFile := fcaPdf
    pdfPage := 4
    verbatim := "8. Members not to obtain pecuniary advantage. ___ No member of a foreign cultural association shall, by virtue of being such member, obtain any pecuniary advantage for himself or any other person. 9. Acceptance of foreign assistance. ___ No foreign cultural association shall, without the previous permission in writing of the Federal Government accept any assistance or aid, in any form whatever, from the government or any other authority, body or organization of a foreign country or from a national thereof. 10. Financial assistance by foreign cultural association prohibited. ___ No foreign cultural association shall, directly or through any person or in any other manner make any contribution of money or other thing of value, or promise, expressly or impliedly, to make any such contribution in connection with an election to a political office or in connection with any election to the National Assembly, the Senate or a Provincial Assembly of Pakistan. 11. Destruction, etc. of books and records prohibited. ___ No person shall willfully conceal, destroy, obliterate or mutilate, or attempt to conceal, destroy, obliterate or mutilate, or cause to be concealed, destroyed, obliterated or mutilated, any books or records of any foreign cultural association required to be kept under this Act. 12. Filing of copies of political propaganda. ___ Every foreign cultural association which, and every member of such association who, transmits by post or otherwise any political propaganda for or in the interests of such association in the form of prints or in any other form which is reasonably adapted to being, or which it or he believes will be, or which it or he intends to be disseminated or circulated among two or more persons shall— (a) conspicuously mark such political propaganda at its beginning with, or preface it by or attach to it, a true and accurate statement, in the language used in such propaganda, setting forth the connection or relationship between the association or, as the case may be, such member and the political propaganda; and (b) not later than forty-eight hours after its transmission, file with the Federal Government two copies thereof and a statement, duly signed by a member on behalf of the association or by such member on his own behalf setting forth full information as to the places, times and extent of such transmission." }

/-- Section 9: accepting foreign assistance or aid in any form (from a foreign government,
authority, body, organization, or national) is lawful only with previous written permission
of the Federal Government. -/
def fcaForeignAssistanceLawful (fromForeignSource previousWrittenFedPerm : Bool) : Bool :=
  !fromForeignSource || previousWrittenFedPerm

/-- Section 10: any contribution or promise of money or anything of value in connection with
an election to a political office, the National Assembly, the Senate, or a Provincial Assembly
is strictly prohibited. -/
def fcaElectionContributionLawful (inConnectionWithElection : Bool) : Bool :=
  !inConnectionWithElection

/-- The form in which political propaganda is transmitted, one field per limb of `s. 12`:
`in the form of prints or in any other form which is reasonably adapted to being, or which it
or he believes will be, or which it or he intends to be disseminated or circulated among two
or more persons`. Each limb is a matter of the *form* of the propaganda or of the
transmitter's belief or intention; none depends on how many persons a particular item was
actually sent to. -/
structure FcaS12Form where
  inFormOfPrints                       : Bool
  otherFormReasonablyAdaptedForTwoPlus : Bool
  believedWillReachTwoPlus             : Bool
  intendedForTwoPlus                   : Bool
  deriving DecidableEq, Repr

/-- Section 12 trigger: transmission `by post or otherwise` of political propaganda for or in
the interests of the association in **any one** of the four statutory forms. The relative
clauses (`which is reasonably adapted ...`, `which it or he believes ...`, `which it or he
intends ...`) are read as attaching to their nearest antecedent `any other form`, so `prints`
is a limb on its own; on the narrower alternative reading (the three qualifiers also govern
`prints`) the result differs only for prints that are neither adapted, believed, nor intended
for two or more persons. Either way a printed leaflet reasonably adapted for circulation is
caught even if a given copy is posted to a single addressee. -/
def fcaS12Triggered (form : FcaS12Form) : Bool :=
  form.inFormOfPrints || form.otherFormReasonablyAdaptedForTwoPlus ||
    form.believedWillReachTwoPlus || form.intendedForTwoPlus

/-- Section 12: when political propaganda is transmitted in a form that triggers the section
(`fcaS12Triggered`), compliance requires:
1. conspicuous attribution statement in the same language (`(a)`),
2. filing with the Federal Government within **48 hours** of transmission (`(b)`),
3. at least **2 copies** filed (`copiesFiled ≥ 2`), and
4. a duly signed transmission statement (`signedStatementFiled`). -/
def fcaPoliticalPropagandaCompliant (form : FcaS12Form)
    (conspicuousStatementInSameLang : Bool) (transmissionHour filingHour copiesFiled : Nat)
    (signedStatementFiled : Bool) : Bool :=
  !fcaS12Triggered form ||
    (conspicuousStatementInSameLang &&
      withinWindow transmissionHour filingHour 48 &&
      decide (2 ≤ copiesFiled) &&
      signedStatementFiled)

/-- **Every statutory limb of `s. 12` triggers on its own:** prints, any other form
reasonably adapted to dissemination among two or more persons, belief, and intention are
each sufficient, and a form satisfying none of them is outside the section. -/
theorem fca_s12_each_limb_triggers (p a b i : Bool) :
    fcaS12Triggered ⟨true, a, b, i⟩ = true ∧
    fcaS12Triggered ⟨p, true, b, i⟩ = true ∧
    fcaS12Triggered ⟨p, a, true, i⟩ = true ∧
    fcaS12Triggered ⟨p, a, b, true⟩ = true ∧
    fcaS12Triggered ⟨false, false, false, false⟩ = false := by
  cases p <;> cases a <;> cases b <;> cases i <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Universal s. 12(b) 48-hour filing boundary:** for every transmission hour `t` and every
form `f` that triggers the section, filing before `t` is invalid, filing at `t + 48` (with 2
copies, attribution, and signed statement) is compliant, and filing at `t + 49` is late. -/
theorem fca_propaganda_48h_clock_universal (f : FcaS12Form) (hf : fcaS12Triggered f = true)
    (t : Nat) :
    (∀ h, h < t → fcaPoliticalPropagandaCompliant f true t h 2 true = false) ∧
    fcaPoliticalPropagandaCompliant f true t (t + 48) 2 true = true ∧
    fcaPoliticalPropagandaCompliant f true t (t + 49) 2 true = false := by
  have hb := withinWindow_boundary t 48
  refine ⟨?_, ?_, ?_⟩
  · intro h hlt
    dsimp only [fcaPoliticalPropagandaCompliant]
    rw [hf, withinWindow_before_trigger hlt]; rfl
  · dsimp only [fcaPoliticalPropagandaCompliant]
    rw [hf, hb.1]; rfl
  · dsimp only [fcaPoliticalPropagandaCompliant]
    rw [hf, hb.2]; rfl

def fcaPenaltyAndCognizanceText : StatutoryText :=
  { act := "Foreign Cultural Associations (Regulation of Functioning) Act, 1975 (LXXIX of 1975)"
    citation := "ss. 13(1)–(2), 14"
    pdfFile := fcaPdf
    pdfPage := 5
    verbatim := "shall be punishable with imprisonment for a term which may extend to two years, or with fine which may extend to ten thousand rupees, or with both. (2) No Court shall take cognizance of an offence under this Act except upon a complaint in writing made by or under the authority of the Federal Government. 14. Indemnity. ___ No suit, prosecution or other legal proceeding shall lie against any person for anything which is in good faith done or intended to be done under this Act." }

/-- Section 13(1): imprisonment up to **2 years** (either description), OR fine up to
**Rs. 10,000**, OR both (`eitherOrBoth`). -/
def fcaS13Band : SentenceBand :=
  { termUnit  := .years
    minTerm   := 0
    maxTerm   := 2
    minFineRs := 0
    maxFineRs := some 10000
    reqKind   := .eitherDescription
    mode      := .eitherOrBoth }

/-- Section 13(2): cognizance requires a written complaint by or under the authority of the
Federal Government. -/
def fcaCognizancePermitted (writtenComplaintByOrUnderFedGovt : Bool) : Bool :=
  writtenComplaintByOrUnderFedGovt

/-- **Foreign Cultural Associations Government-servant, foreign-aid, election-ban, 48-hour
propaganda clock, penalty & cognizance rules:** a form within none of the `s. 12` limbs is
outside the section; a **printed leaflet posted to a single editor**, with no belief or
intention that it reach two or more persons, is still caught (`inFormOfPrints`), as is a
non-print form merely reasonably adapted to circulation. -/
theorem fca_foreign_aid_propaganda_and_penalties :
    fcaGovtServantMembershipLawful true false = false ∧
    fcaGovtServantMembershipLawful true true = true ∧
    fcaGovtServantMembershipLawful false false = true ∧
    fcaForeignAssistanceLawful true false = false ∧
    fcaForeignAssistanceLawful true true = true ∧
    fcaElectionContributionLawful true = false ∧
    fcaElectionContributionLawful false = true ∧
    fcaPoliticalPropagandaCompliant ⟨false, false, false, false⟩ false 10 100 0 false = true ∧
    fcaPoliticalPropagandaCompliant ⟨true, false, false, false⟩ false 10 100 0 false = false ∧
    fcaPoliticalPropagandaCompliant ⟨false, true, false, false⟩ false 10 100 0 false = false ∧
    fcaPoliticalPropagandaCompliant ⟨false, false, true, false⟩ true 10 20 1 true = false ∧
    fcaPoliticalPropagandaCompliant ⟨true, false, false, false⟩ true 10 58 2 true = true ∧
    fcaPoliticalPropagandaCompliant ⟨false, false, false, true⟩ true 10 58 2 true = true ∧
    fcaPoliticalPropagandaCompliant ⟨false, false, false, true⟩ true 10 59 2 true = false ∧
    fcaPoliticalPropagandaCompliant ⟨false, false, false, true⟩ true 10 9 2 true = false ∧
    fcaPoliticalPropagandaCompliant ⟨false, false, false, true⟩ true 10 20 1 true = false ∧
    fcaPoliticalPropagandaCompliant ⟨false, false, false, true⟩ false 10 20 2 true = false ∧
    sentenceWithinBand fcaS13Band 0 .simple 0 = false ∧
    sentenceWithinBand fcaS13Band 2 .rigorous 10000 = true ∧
    sentenceWithinBand fcaS13Band 3 .simple 0 = false ∧
    sentenceWithinBand fcaS13Band 0 .simple 10001 = false ∧
    fcaCognizancePermitted true = true ∧ fcaCognizancePermitted false = false := by
  decide +kernel

/-! ## 3. West Pakistan Registration of Unrecognized Educational Institutions Ordinance, 1962
       (West Pakistan Ordinance No. XI of 1962)

**Primary-source notes:**
* **No minimum student age rule** exists in this Ordinance; the coverage threshold is
  **not less than 50 students on the rolls** (`s. 2(f)`).
* **Printed drafting anomaly in `s. 2(f)` (p. 3):** the definition reads `which has not been
  recognized by the Department or a Board of Secondary Education or which has not been
  affiliated to or is a constituent of any of the Universities in the Province`. Read
  literally the limbs are *disjunctive* (`not recognized` **or** `not affiliated` **or** `is a
  constituent`), which would sweep in a Board-recognized school merely because it is not
  University-affiliated, and even a constituent college of a University. The model adopts the
  **conjunctive / non-constituent reading** (neither recognized, nor affiliated, nor a
  constituent) as a **purposive resolution of the printed text**, consistent with the
  Ordinance's title and object; it is a construction, not what the words literally say.
* Existing institutions face two distinct transition clocks: **60 days** from commencement to
  *apply* (`s. 4(1)` proviso), and **90 days** from commencement to *continue functioning
  without registration* — extended until rejection `in case an application has been made under
  the next following section` (`s. 3` proviso). `s. 3` does not itself repeat the 60-day limit;
  the model reads an application `"under"` `s. 4` as one that complies with the mandatory
  `s. 4(1)` proviso, so a late application earns no extension beyond day 90 (a construction,
  flagged in `wpuUnregisteredOperationLawful`).
* Printed typo in `s. 6` (p. 4): `"Any parson aggrieved"` (for `"person"`).
* `s. 6` gives an appeal within 30 days `"to such officer or authority as Government may, by
  notification, appoint"` — an **executive** appellate forum, not a Court. The Ordinance
  provides no extension, exclusion of copying time, or condonation for that appeal, and the
  Limitation Act, 1908 (`s. 29(2)` carrying `ss. 4, 12`) governs suits, appeals and
  applications before *Courts*; it does **not** automatically extend the `s. 6` period. The
  `s. 6` clock is therefore modelled on its own (`wpuAppealTimely`), and the Limitation Act
  computation is proved separately as a court-proceeding illustration
  (`limitation_act_court_proceeding_illustration`). -/

def wpuCollegeAuthorityText : StatutoryText :=
  { act := "West Pakistan Registration of Unrecognized Educational Institutions Ordinance, 1962 (W.P. Ord. XI of 1962)"
    citation := "s. 2(e)(i)"
    pdfFile := wpUnrecogPdf
    pdfPage := 2
    verbatim := "(i) in relation to a college, the Registrar of the University within the territorial jurisdiction of which the college is situated;" }

def wpuScopeAndAuthorityText : StatutoryText :=
  { act := "West Pakistan Registration of Unrecognized Educational Institutions Ordinance, 1962 (W.P. Ord. XI of 1962)"
    citation := "s. 2(e)(ii)–(v), (f)"
    pdfFile := wpUnrecogPdf
    pdfPage := 3
    verbatim := "(ii) in relation to a higher secondary, high or middle school for boys or for boys and girls mixed, the Divisional inspector of Schools of the Division in which the school is situated; (iii) in relation to a higher secondary, high or middle school for girls, the Divisional Inspectress of Schools of the Division in which the school is situated; (iv) in relation to a primary or elementary school for boys or for boys and girls, the District Inspector of Schools of the District in which the school is situated; (v) in relation to a primary or elementary school for girls, the District Inspectress of Schools of the District in which the school is situated; (f) “unrecognized private educational institution” means a private educational institution having not less than fifty students on its rolls, which has not been recognized by the Department or a Board of Secondary Education or which has not been affiliated to or is a constituent of any of the Universities in the Province, and includes a hostel appertaining thereto." }

/-- Institution level and gender composition for `s. 2(e)` Registering Authority routing. -/
inductive WpuInstitutionKind where
  | college
  | higherSecHighOrMiddleBoysOrMixed
  | higherSecHighOrMiddleGirls
  | primaryOrElementaryBoysOrMixed
  | primaryOrElementaryGirls
  deriving DecidableEq, Repr

inductive WpuRegisteringAuthority where
  | universityRegistrar
  | divisionalInspectorOfSchools
  | divisionalInspectressOfSchools
  | districtInspectorOfSchools
  | districtInspectressOfSchools
  deriving DecidableEq, Repr

/-- Section 2(e): exact five-way statutory Registering Authority routing. -/
def wpuRegisteringAuthority : WpuInstitutionKind → WpuRegisteringAuthority
  | .college                          => .universityRegistrar
  | .higherSecHighOrMiddleBoysOrMixed => .divisionalInspectorOfSchools
  | .higherSecHighOrMiddleGirls       => .divisionalInspectressOfSchools
  | .primaryOrElementaryBoysOrMixed   => .districtInspectorOfSchools
  | .primaryOrElementaryGirls         => .districtInspectressOfSchools

/-- Section 2(f), **purposive reading**: whether a private educational institution is an
`"unrecognized private educational institution"` requiring registration — private, `≥ 50`
students on its rolls, and *neither* recognized by the Department / a Board of Secondary
Education *nor* affiliated to *nor* a constituent of a University in the Province.

The printed text is anomalous: `which has not been recognized ... or which has not been
affiliated to or is a constituent of any of the Universities`. Its limbs are literally
disjunctive and its last limb is positive (`is a constituent`); that literal reading is kept
for comparison in `wpuCoveredInstitutionLiteralPrintedReading`. This definition deliberately
departs from it — conjunctive, and treating a constituent institution as *outside* the
definition — as a purposive resolution of the printed text. -/
def wpuCoveredInstitution (isPrivate : Bool) (studentsOnRolls : Nat)
    (recognizedByDeptOrBoard affiliatedOrConstituentOfUniv : Bool) : Bool :=
  isPrivate && decide (50 ≤ studentsOnRolls) &&
    !recognizedByDeptOrBoard && !affiliatedOrConstituentOfUniv

/-- Section 2(f), **literal reading of the printed words** (for comparison only, not the
adopted rule): `not recognized` **or** `not affiliated to` **or** `is a constituent of` a
University. -/
def wpuCoveredInstitutionLiteralPrintedReading (isPrivate : Bool) (studentsOnRolls : Nat)
    (recognizedByDeptOrBoard affiliatedToUniv constituentOfUniv : Bool) : Bool :=
  isPrivate && decide (50 ≤ studentsOnRolls) &&
    (!recognizedByDeptOrBoard || !affiliatedToUniv || constituentOfUniv)

/-- **The `s. 2(f)` drafting anomaly is real, not cosmetic:** on the literal printed words a
200-student school recognized by a Board of Secondary Education (but not University-
affiliated) and a recognized, affiliated constituent college of a University would both be
`"unrecognized"` institutions, whereas the adopted purposive reading excludes both; the two
readings agree on an institution that is neither recognized, affiliated, nor a constituent,
and on the 50-student floor. -/
theorem wpu_s2f_literal_vs_purposive_reading :
    wpuCoveredInstitutionLiteralPrintedReading true 200 true false false = true ∧
    wpuCoveredInstitution true 200 true false = false ∧
    wpuCoveredInstitutionLiteralPrintedReading true 200 true true true = true ∧
    wpuCoveredInstitution true 200 true true = false ∧
    wpuCoveredInstitutionLiteralPrintedReading true 200 false false false = true ∧
    wpuCoveredInstitution true 200 false false = true ∧
    wpuCoveredInstitutionLiteralPrintedReading true 49 false false false = false ∧
    wpuCoveredInstitution true 49 false false = false := by
  decide +kernel

def wpuRegistrationClocksText : StatutoryText :=
  { act := "West Pakistan Registration of Unrecognized Educational Institutions Ordinance, 1962 (W.P. Ord. XI of 1962)"
    citation := "ss. 3, 4(1)–(2)"
    pdfFile := wpUnrecogPdf
    pdfPage := 3
    verbatim := "3. All unrecognized Private educational institutions to be registered. No unrecognized private educational institution shall be established or run unless it is registered in accordance with the provisions of this Ordinance: Provided that an unrecognized private educational institution in existence on the date of coming into force of this Ordinance may, without registration, continue to function for a period not exceeding ninety days from such date, and in case an application has been made under the next following section, it may continue to function without registration until the application is rejected. 4. Application for Registration.(1) Any person intending to establish an unrecognized private educational institution, and any person intending that an unrecognized private educational institution already in existence should be continued as such, shall make an application to the Registering Authority in the prescribed form accompanied by the prescribed registration fee: Provided that in the case of any such institution already in existence, the application shall be made within sixty days of the coming into force of this Ordinance. (2) The Registering Authority, on receipt of the application, shall make such enquiries as it considers necessary to satisfy itself in the case of an institution already in existence that the conditions specified in the Schedule are fulfilled, and in the case of an institution to be established, that the conditions specified in Part A of the Schedule are fulfilled and the management of the institution undertakes to comply with the conditions specified in Part B of the Schedule:" }

/-- Section 4(1) proviso: an existing institution's registration application must be made
within **60 days** of commencement. -/
def wpuExistingApplicationTimely (commenceDay appDay : Nat) : Bool :=
  withinWindow commenceDay appDay 60

/-- Section 3 proviso: an existing unregistered institution may lawfully continue functioning
on `checkDay` iff either (i) `checkDay` is within **90 days** of commencement (`commenceDay
≤ checkDay ≤ commenceDay + 90`), OR (ii) `an application has been made under the next
following section` and has not yet been rejected (`s4AppPending`). A new institution cannot
run unregistered.

Limb (ii) is modelled as requiring a **timely** application (`appliedWithin60Days`, i.e.
`wpuExistingApplicationTimely`): `s. 3` does not restate the 60-day limit, but an existing
institution's application `"under"` `s. 4` is one made as the `s. 4(1)` proviso requires
(`shall be made within sixty days`), and the Ordinance itself makes no provision for a late
one. This is a construction of the text; on the opposite reading (any pending application
suffices) pass `appliedWithin60Days := true`. -/
def wpuUnregisteredOperationLawful (existingAtCommencement : Bool)
    (commenceDay checkDay : Nat) (s4AppPending appliedWithin60Days : Bool) : Bool :=
  existingAtCommencement &&
    (withinWindow commenceDay checkDay 90 ||
      (decide (commenceDay ≤ checkDay) && s4AppPending && appliedWithin60Days))

/-- Section 4(2): Schedule prerequisites — existing institutions must already fulfil BOTH
Part A and Part B; institutions to be established must fulfil Part A and undertake Part B. -/
def wpuSchedulePrerequisitesMet (existingAtCommencement partAFulfilled partBFulfilled
    partBUndertaken : Bool) : Bool :=
  if existingAtCommencement then partAFulfilled && partBFulfilled
  else partAFulfilled && partBUndertaken

/-- **Asymmetric 60-day vs. 90-day transition nesting:** every day within the `s. 4(1)`
60-day application window is strictly inside the `s. 3` 90-day grace window for existing
institutions (even before any application is pending). -/
theorem wpu_60day_app_inside_90day_grace (c d : Nat)
    (h : wpuExistingApplicationTimely c d = true) :
    wpuUnregisteredOperationLawful true c d false false = true := by
  have h1 : c ≤ d := of_decide_eq_true (z_and_left h)
  have h2 : d ≤ c + 60 := of_decide_eq_true (z_and_right h)
  have h90 : d ≤ c + 90 := Nat.le_trans h2 (z_add_le_add_left c (by decide +kernel : 60 ≤ 90))
  have hw : withinWindow c d 90 = true := z_and_intro (decide_eq_true h1) (decide_eq_true h90)
  dsimp only [wpuUnregisteredOperationLawful]
  rw [hw]; rfl

/-- **Unrecognized Educational Institutions threshold, routing, and 60-day vs. 90-day clocks:**
after day 90 an existing institution may keep functioning only while a **timely** `s. 4`
application is pending (day 120: pending + applied within 60 days → lawful; pending but
applied late → not; timely application no longer pending, i.e. rejected → not). -/
theorem wpu_threshold_routing_and_clocks :
    wpuCoveredInstitution true 49 false false = false ∧
    wpuCoveredInstitution true 50 false false = true ∧
    wpuCoveredInstitution true 200 true false = false ∧
    wpuCoveredInstitution true 200 false true = false ∧
    wpuRegisteringAuthority .college = .universityRegistrar ∧
    wpuRegisteringAuthority .primaryOrElementaryGirls = .districtInspectressOfSchools ∧
    wpuExistingApplicationTimely 0 60 = true ∧
    wpuExistingApplicationTimely 0 61 = false ∧
    wpuUnregisteredOperationLawful true 0 90 false false = true ∧
    wpuUnregisteredOperationLawful true 0 91 false false = false ∧
    wpuUnregisteredOperationLawful true 0 120 true true = true ∧
    wpuUnregisteredOperationLawful true 0 120 true false = false ∧
    wpuUnregisteredOperationLawful true 0 120 false true = false ∧
    wpuUnregisteredOperationLawful true 0 75 true false = true ∧
    wpuUnregisteredOperationLawful false 0 10 true true = false ∧
    wpuSchedulePrerequisitesMet true true false true = false ∧
    wpuSchedulePrerequisitesMet false true false true = true := by
  decide +kernel

def wpuCancellationAppealInspectionText : StatutoryText :=
  { act := "West Pakistan Registration of Unrecognized Educational Institutions Ordinance, 1962 (W.P. Ord. XI of 1962)"
    citation := "ss. 5, 6, 7(1)–(2)"
    pdfFile := wpUnrecogPdf
    pdfPage := 4
    verbatim := "5. Cancellation of registration. A certificate of registration issued under sub-section (3) of section 4 may be suspended or cancelled if__ (a) there is a contravention of any of the provisions of this Ordinance or the rules made there under or any of the terms and conditions imposed; or (b) the person to whom the certificate has been granted has failed to comply with the advice or suggestion recorded under section 7 within the specified period; or (c) the institution ceases to exist; or (d) the institution is shifted to a building or locality not already approved by the Department; or (e) the institution is transferred to a managing body not already approved by the Department: Provided that no order under this section shall be made without giving the person to whom the certificate has been granted an opportunity of being heard. 6. Appeals.Any parson aggrieved by an order of the Registering Authority made under section 4 or section 5 may, within thirty days of the order, appeal to such officer or authority as Government may, by notification, appoint in this behalf. 7. Inspection. (1) The Director or any other person authorized by him in this behalf may inspect any unrecognized private educational institution and may give advice or make suggestions for the improvement of the institution. (2) The note of inspection under the last preceding sub-section shall be recorded in a log book to be kept by the person to whom the certificate of registration has been granted, and such person shall comply with the directions given in the inspection note within sixty days of the recording of the note." }

/-- Section 5: suspension or cancellation requires at least one statutory ground `(a)–(e)`
AND an opportunity of being heard (proviso). -/
def wpuCancellationLawful (hasGroundAtoE opportunityOfHearingGiven : Bool) : Bool :=
  hasGroundAtoE && opportunityOfHearingGiven

/-- Section 6: an appeal against a `s. 4` or `s. 5` order must be preferred `within thirty
days of the order` to `such officer or authority as Government may, by notification,
appoint`. This 30-day clock is the **whole** statutory rule: the appellate forum is an
executive officer or authority, not a Court, and the Ordinance contains no extension,
copy-time exclusion, or condonation provision. Limitation Act, 1908 `s. 29(2)` (with `ss. 4,
12`) regulates proceedings before Courts and is **not** claimed to extend this appeal; it is
modelled separately in `withinLimitationPeriod`. -/
def wpuAppealTimely (orderDay appealDay : Nat) : Bool :=
  withinWindow orderDay appealDay 30

/-- Section 7(2): directions recorded in the inspection log book must be complied with within
**60 days** of recording. -/
def wpuInspectionComplianceTimely (recordDay complianceDay : Nat) : Bool :=
  withinWindow recordDay complianceDay 60

def wpuPenaltyAndPartAText : StatutoryText :=
  { act := "West Pakistan Registration of Unrecognized Educational Institutions Ordinance, 1962 (W.P. Ord. XI of 1962)"
    citation := "ss. 8(1)–(2), 9, Schedule Part A(iv) & Part B(ii)–(iii)"
    pdfFile := wpUnrecogPdf
    pdfPage := 5
    verbatim := "8. Penalties.(1) Whoever runs an unrecognized private educational institution in contravention of the provisions of this Ordinance or the rules made thereunder shall be punished with imprisonment which may extend to one year or with fine which may extend to one thousand rupees or with both. (2) Whoever, having been convicted of an offence under sub-section (1), continues to run the institution without registration shall be punished with fine which may extend to fifty rupees for each day during which the offence continues. 9. Cognizance of offence. No Court shall take cognizance of an offence under this Ordinance except upon complaint in writing made by the Registering Authority. | (iv) that suitable arrangements are made for compulsory physical training of all pupils except those declared unfit by competent medical authority; | (ii) that students who are on the rolls of a recognized school are not admitted and part time teachers who are on the staff of a recognized school are not engaged; (iii) that no pupil who is not on the rolls is allowed to attend the institution;" }

/-- Section 8(1): running an unrecognized institution in contravention — imprisonment up to
**1 year** (either description), OR fine up to **Rs. 1,000**, OR both (`eitherOrBoth`). -/
def wpuS8Sub1Band : SentenceBand :=
  { termUnit  := .years
    minTerm   := 0
    maxTerm   := 1
    minFineRs := 0
    maxFineRs := some 1000
    reqKind   := .eitherDescription
    mode      := .eitherOrBoth }

/-- Section 8(2): post-conviction continuing offence — fine-only ceiling of **Rs. 50** per
day during which the unregistered running continues (`continuingFineCap 50 days`). -/
def wpuS8Sub2ContinuingBand (continuingDays : Nat) : SentenceBand :=
  { termUnit  := .days
    minTerm   := 0
    maxTerm   := 0
    minFineRs := 0
    maxFineRs := some (continuingFineCap 50 continuingDays)
    reqKind   := .eitherDescription
    mode      := .fineOnly }

/-- Section 9: cognizance of any offence under this Ordinance requires a complaint in writing
made by the Registering Authority. -/
def wpuCognizancePermitted (writtenComplaintByRegisteringAuth : Bool) : Bool :=
  writtenComplaintByRegisteringAuth

def wpuSchedulePartBTeacherText : StatutoryText :=
  { act := "West Pakistan Registration of Unrecognized Educational Institutions Ordinance, 1962 (W.P. Ord. XI of 1962)"
    citation := "Schedule Part B(viii)"
    pdfFile := wpUnrecogPdf
    pdfPage := 6
    verbatim := "(viii) that in the case of a primary or elementary school, there is at least one whole time teacher provided for every forty pupils in average attendance." }

/-- Schedule Part B(viii): for a primary or elementary school, at least **1 whole-time
teacher per 40 pupils in average attendance** (`pupils ≤ 40 * wholeTimeTeachers`, exact
ceiling `ceilFraction 1 40 pupils` for `pupils > 0`, and `0` pupils trivially satisfied). -/
def wpuPrimaryTeacherRatioMet (wholeTimeTeachers avgAttendancePupils : Nat) : Bool :=
  decide (avgAttendancePupils ≤ 40 * wholeTimeTeachers)

/-- **Universal primary-school 1:40 teacher ratio boundary & s. 8(2) fine-only guard:**
For EVERY teacher count `t`, `40 * t` pupils meets Schedule Part B(viii) while `40 * t + 1`
pupils fails; and `s. 8(2)` continuing offences NEVER admit positive imprisonment for any
duration `d`. -/
theorem wpu_teacher_ratio_and_continuing_fine_universal (t d term fine : Nat)
    (k : ImprisonmentKind) (ht : 0 < term) :
    wpuPrimaryTeacherRatioMet t (40 * t) = true ∧
    wpuPrimaryTeacherRatioMet t (40 * t + 1) = false ∧
    sentenceWithinBand (wpuS8Sub2ContinuingBand d) term k fine = false := by
  refine ⟨decide_eq_true (Nat.le_refl (40 * t)),
    decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (40 * t))), ?_⟩
  have ht0 : ¬ (term = 0) := fun h => Nat.lt_irrefl 0 (h ▸ ht)
  dsimp only [sentenceWithinBand, wpuS8Sub2ContinuingBand]
  rw [decide_eq_false ht0]; rfl

/-- **Unrecognized Educational Institutions cancellation, appeal, inspection, penalties &
1:40 teacher ratio:** proves hearing requirement, the `s. 6` 30-day executive appeal clock
(day 30 after the order is in time, day 31 is late — with no Limitation Act extension
claimed) & 60-day inspection clocks, `s. 8(1)` and `s. 8(2)` continuing fine
(`10 days → ≤ Rs. 500`, fine-only), and the exact `40`-pupil threshold. -/
theorem wpu_inspection_appeal_penalties_and_ratio :
    wpuCancellationLawful true true = true ∧
    wpuCancellationLawful true false = false ∧
    wpuAppealTimely 10 40 = true ∧
    wpuAppealTimely 10 41 = false ∧
    wpuAppealTimely 10 9 = false ∧
    wpuInspectionComplianceTimely 5 65 = true ∧
    wpuInspectionComplianceTimely 5 66 = false ∧
    sentenceWithinBand wpuS8Sub1Band 0 .simple 0 = false ∧
    sentenceWithinBand wpuS8Sub1Band 1 .rigorous 1000 = true ∧
    sentenceWithinBand wpuS8Sub1Band 2 .simple 0 = false ∧
    sentenceWithinBand wpuS8Sub1Band 0 .simple 1001 = false ∧
    sentenceWithinBand (wpuS8Sub2ContinuingBand 10) 0 .simple 500 = true ∧
    sentenceWithinBand (wpuS8Sub2ContinuingBand 10) 0 .simple 501 = false ∧
    sentenceWithinBand (wpuS8Sub2ContinuingBand 10) 1 .simple 100 = false ∧
    wpuCognizancePermitted true = true ∧ wpuCognizancePermitted false = false ∧
    wpuPrimaryTeacherRatioMet 1 40 = true ∧
    wpuPrimaryTeacherRatioMet 1 41 = false ∧
    wpuPrimaryTeacherRatioMet 2 41 = true ∧
    wpuPrimaryTeacherRatioMet 2 80 = true ∧
    wpuPrimaryTeacherRatioMet 2 81 = false := by
  decide +kernel

/-! ## 4. West Pakistan Government Educational and Training Institutions Ordinance, 1960
       (West Pakistan Ordinance No. XI of 1960)

**Primary-source notes:**
* **No statutory numeric quorum** is enacted in the Ordinance: `s. 7` leaves Board meeting
  times, places, and procedure entirely to rules/regulations (`ss. 17(2)(b), 18(2)(a)–(c)`).
* `s. 4(1)–(2)` caps the Board at **not more than 9 Members** with one Member appointed
  Chairman (`1 ≤ size ≤ 9`). Only **non-official Members** carry a statutory **3-year** term
  (`s. 4(4)`); official Members are appointed by designation (`s. 4(3)`), and the Governor
  may remove any Member at pleasure without assigning any reason (`s. 5`).
* Printed spacing typo in `s. 2(g)` (p. 3): `"officerin-charge"`.
* `s. 14(1)` fixes the annual-report deadline as `the last day of September next following`
  the close of the financial year. The Ordinance does not define `"financial year"`, so the
  deadline is computed from the actual closing date: the first 30 September falling after
  the close (a year closing 31 December 2025 runs to 30 September **2026**, not 2025). -/

def wpgBoardText : StatutoryText :=
  { act := "West Pakistan Government Educational and Training Institutions Ordinance, 1960 (W.P. Ord. XI of 1960)"
    citation := "ss. 4(1)–(4), 5, 6, 7"
    pdfFile := wpGovtEduPdf
    pdfPage := 4
    verbatim := "4. Constitution of the Board. (1) The Board shall consist of not more than nine Members to be appointed by the Governor of West Pakistan. (2) One of the Members shall be appointed by the Governor of West Pakistan to be the Chairman of the Board. (3) Official Members, if any, shall be appointed by designation. (4) Non-official Members, if any, shall hold office for a period of three years and shall be eligible for re-appointment. 5. Removal of a Member. The Governor of West Pakistan may remove any Member before the expiry of his term of office without assigning any reason therefor. 6. Secretary. The Principal shall be the Secretary of the Board. 7. Meetings of the Board. The meetings of the Board shall be held at such times and at such places and in accordance with such procedure as may be prescribed." }

/-- Section 4(1)–(2): lawful Board size (`1 ≤ members ≤ 9`, since `s. 4(2)` requires one
Member to be appointed Chairman). -/
def wpgBoardSizeLawful (members : Nat) : Bool :=
  decide (1 ≤ members) && decide (members ≤ 9)

/-- Section 4(4): statutory term of a non-official Member is **3 years** (re-appointable).
Official Members hold office by designation (`s. 4(3)`), with no fixed statutory year term. -/
def wpgNonOfficialTermYears : Nat := 3

/-- Section 7: records explicitly that the Ordinance contains **no statutory numeric quorum**
(procedure is left to rules/regulations under `ss. 7, 17(2)(b), 18(2)`). -/
def wpgStatutoryNumericQuorum : Option Nat := none

def wpgStaffAndPropertyText : StatutoryText :=
  { act := "West Pakistan Government Educational and Training Institutions Ordinance, 1960 (W.P. Ord. XI of 1960)"
    citation := "ss. 9, 10"
    pdfFile := wpGovtEduPdf
    pdfPage := 4
    verbatim := "9. Transitional provisions regarding staff. Any person serving in connection with the affairs of the Province, in an institution in any capacity immediately before the day notified under sub-section (2) of section 1, hereinafter referred to as the “said day”, may be transferred by Government for service under the Board on such terms and conditions as Government may determine; provided that such terms and conditions shall not be less favourable than those admissible to him under Government; provided further that no such person shall be dismissed, removed from service or reduced in rank by an authority subordinate to that by which he was appointed. 10. Property. All property, movable or immovable, vesting in Government in connection with the affairs of the institution immediately before the said day shall vest in the Board. In the event of" }

/-- Section 9 provisos: a transferred Provincial employee's service action is lawful only if
new terms are not less favourable than Government terms AND any dismissal, removal, or
reduction in rank is ordered by an authority **not subordinate** to the appointing authority. -/
def wpgTransferredStaffActionLawful (termsNotLessFavourable isAdverseRankAction
    authoritySubordinateToAppointing : Bool) : Bool :=
  termsNotLessFavourable && (!isAdverseRankAction || !authoritySubordinateToAppointing)

def wpgPropertyEndAndReportText : StatutoryText :=
  { act := "West Pakistan Government Educational and Training Institutions Ordinance, 1960 (W.P. Ord. XI of 1960)"
    citation := "ss. 10, 11(2), 14(1), 15(3)"
    pdfFile := wpGovtEduPdf
    pdfPage := 5
    verbatim := "Government rescinding the notification made under sub-section (2) of section 1, the property vesting in the Board shall stand transferred to Government. | (c) loans raised by the Board with the special or general sanction of Government; (d) foreign aid and loans obtained by the Board with the sanction of and on terms and conditions approved by Government; | 14. Returns and statements. (1) As soon as may be after the close of every financial year but not later than the last day of September next following, the Board shall submit to Government for approval a report on the conduct of the affairs of the Board for that year. | (3) The Board shall carry out any directive issued by Government for rectification of an audit objection." }

/-- Section 10: property holder upon active `s. 1(2)` notification vs. rescission. -/
inductive WpgPropertyHolder where
  | boardOfGovernors
  | provincialGovernment
  deriving DecidableEq, Repr

def wpgPropertyVestsIn (notificationRescinded : Bool) : WpgPropertyHolder :=
  if notificationRescinded then .provincialGovernment else .boardOfGovernors

/-- Section 11(2)(c)–(d): Board-raised loans require special/general Government sanction;
foreign aid/loans require Government sanction AND Government-approved terms and conditions. -/
def wpgForeignAidOrLoanLawful (isForeign govtSanction termsApprovedByGovt : Bool) : Bool :=
  if isForeign then govtSanction && termsApprovedByGovt else govtSanction

/-- Section 14(1): `the last day of September next following` the close of the financial
year, derived **from `closeDate` itself** rather than from its calendar year. If the year
closes strictly before 30 September of calendar year `y`, the deadline is 30 September `y`;
otherwise (a close on or after 30 September, e.g. 31 December) it is 30 September `y + 1`.
The Ordinance does not define `"financial year"`, so its closing date is an input (e.g.
30 June for a July–June year). A year closing exactly on 30 September is taken to have
the *following* year's 30 September as the one `"next following"` its close. -/
def wpgAnnualReportDeadline (closeDate : CalendarDate) : CalendarDate :=
  if dateLT closeDate ⟨closeDate.year, 9, 30⟩ then ⟨closeDate.year, 9, 30⟩
  else ⟨closeDate.year + 1, 9, 30⟩

/-- Section 14(1): `As soon as may be after the close of every financial year but not later
than the last day of September next following, the Board shall submit to Government for
approval a report`. For a financial year closing on `closeDate`, `submitDate` must be a valid
Gregorian date not earlier than `closeDate` and **not later than
`wpgAnnualReportDeadline closeDate`**. (The lower bound is day-granular and inclusive of the
closing day; `"as soon as may be"` is a duty of promptness with no fixed number of days and
is not separately modelled.) -/
def wpgAnnualReportTimely (closeDate submitDate : CalendarDate) : Bool :=
  validGregorianDate closeDate && validGregorianDate submitDate &&
    dateLE closeDate submitDate && dateLE submitDate (wpgAnnualReportDeadline closeDate)

/-- **Universal `s. 14(1)` deadline shape:** for EVERY closing date the deadline is a
30 September that falls **strictly after** the close, in the closing date's own calendar year
or the next one — so it can never precede the close of the year it reports on. -/
theorem wpg_report_deadline_is_september_next_following (c : CalendarDate) :
    (wpgAnnualReportDeadline c).month = 9 ∧
    (wpgAnnualReportDeadline c).day = 30 ∧
    dateLT c (wpgAnnualReportDeadline c) = true ∧
    ((wpgAnnualReportDeadline c).year = c.year ∨
      (wpgAnnualReportDeadline c).year = c.year + 1) := by
  dsimp only [wpgAnnualReportDeadline]
  cases h : dateLT c ⟨c.year, 9, 30⟩
  · refine ⟨rfl, rfl, ?_, Or.inr rfl⟩
    show dateLT c ⟨c.year + 1, 9, 30⟩ = true
    dsimp only [dateLT]
    rw [decide_eq_true (Nat.lt_succ_self c.year)]; rfl
  · exact ⟨rfl, rfl, h, Or.inl rfl⟩

def wpgPublicServantsText : StatutoryText :=
  { act := "West Pakistan Government Educational and Training Institutions Ordinance, 1960 (W.P. Ord. XI of 1960)"
    citation := "s. 16"
    pdfFile := wpGovtEduPdf
    pdfPage := 6
    verbatim := "16. Chairman, Members and employees to be public servants. The Chairman and the Members of the Board, the members of the Executive Committee and the Standing Committees constituted under this Ordinance, the officers and the servants of the institution and other officers and servants appointed under this Ordinance shall be deemed to be public servants within the meanings of section 21 of the Pakistan Penal Code (XLV of 1860)." }

/-- Section 16: categories deemed public servants under PPC `s. 21`. -/
inductive WpgRole where
  | boardChairmanOrMember
  | committeeMember
  | institutionOfficerOrServant
  | boardAppointedOfficerOrServant
  | externalContractor
  deriving DecidableEq, Repr

def wpgDeemedPublicServant : WpgRole → Bool
  | .externalContractor => false
  | _                   => true

/-- **Universal W.P. Govt Educational Board size characterization (`1 ≤ n ≤ 9`):** -/
theorem wpg_board_size_iff (n : Nat) :
    wpgBoardSizeLawful n = true ↔ (1 ≤ n ∧ n ≤ 9) := by
  constructor
  · intro h
    exact ⟨of_decide_eq_true (z_and_left h), of_decide_eq_true (z_and_right h)⟩
  · intro ⟨h1, h9⟩
    exact z_and_intro (decide_eq_true h1) (decide_eq_true h9)

/-- **W.P. Government Educational & Training Institutions Board, staff, property, fund &
September-next-following report rules:** a year closing 30 June 2025 must be reported by
30 September 2025; a year closing **31 December 2025** has until **30 September 2026**, so a
report on 1 March 2026 is in time (the old same-calendar-year deadline wrongly rejected it)
and one on 1 October 2026 is late; a year closing on 30 September 2025 runs to 30 September
2026, and one closing on 29 September 2025 has only until the next day. -/
theorem wpg_board_staff_and_report_rules :
    wpgBoardSizeLawful 0 = false ∧
    wpgBoardSizeLawful 1 = true ∧
    wpgBoardSizeLawful 9 = true ∧
    wpgBoardSizeLawful 10 = false ∧
    wpgNonOfficialTermYears = 3 ∧
    wpgStatutoryNumericQuorum = none ∧
    wpgPropertyVestsIn false = .boardOfGovernors ∧
    wpgPropertyVestsIn true = .provincialGovernment ∧
    wpgTransferredStaffActionLawful true true false = true ∧
    wpgTransferredStaffActionLawful true true true = false ∧
    wpgTransferredStaffActionLawful false false false = false ∧
    wpgForeignAidOrLoanLawful true true false = false ∧
    wpgForeignAidOrLoanLawful true true true = true ∧
    wpgAnnualReportTimely ⟨2025, 6, 30⟩ ⟨2025, 9, 30⟩ = true ∧
    wpgAnnualReportTimely ⟨2025, 6, 30⟩ ⟨2025, 10, 1⟩ = false ∧
    wpgAnnualReportTimely ⟨2025, 6, 30⟩ ⟨2025, 6, 29⟩ = false ∧
    wpgAnnualReportTimely ⟨2025, 6, 30⟩ ⟨2025, 9, 31⟩ = false ∧
    wpgAnnualReportDeadline ⟨2025, 6, 30⟩ = ⟨2025, 9, 30⟩ ∧
    wpgAnnualReportDeadline ⟨2025, 12, 31⟩ = ⟨2026, 9, 30⟩ ∧
    wpgAnnualReportDeadline ⟨2025, 9, 29⟩ = ⟨2025, 9, 30⟩ ∧
    wpgAnnualReportDeadline ⟨2025, 9, 30⟩ = ⟨2026, 9, 30⟩ ∧
    wpgAnnualReportTimely ⟨2025, 12, 31⟩ ⟨2026, 3, 1⟩ = true ∧
    wpgAnnualReportTimely ⟨2025, 12, 31⟩ ⟨2026, 9, 30⟩ = true ∧
    wpgAnnualReportTimely ⟨2025, 12, 31⟩ ⟨2026, 10, 1⟩ = false ∧
    wpgAnnualReportTimely ⟨2025, 12, 31⟩ ⟨2025, 12, 30⟩ = false ∧
    wpgAnnualReportTimely ⟨2025, 9, 29⟩ ⟨2025, 10, 1⟩ = false ∧
    wpgAnnualReportTimely ⟨2025, 9, 30⟩ ⟨2026, 9, 30⟩ = true ∧
    wpgDeemedPublicServant .boardChairmanOrMember = true ∧
    wpgDeemedPublicServant .externalContractor = false := by
  decide +kernel

/-! ## 5. Pakistan Study Centres Act, 1976 (Act No. XXVII of 1976)

**Primary-source notes:**
* Distinctively establishes BOTH university **Pakistan Study Centres** (`s. 4`, offering
  under-graduate, graduate, post-graduate degree and other programmes) AND the **National
  Institute of Pakistan Studies, University of Islamabad** (`ss. 2(e), 3, 5`, offering M.A.,
  M.Phil., Ph.D. and other programmes).
* Board of Governors (`s. 6(1)`): **11 members** across clauses `(a)–(j)` (clause `(g)`
  contributes **2** experts). **No statutory numeric quorum** and **no fixed numeric term of
  years** (only clause `(g)` has a term clause, determined by the Federal Government).
* **Unique meeting-gap rule (`s. 6(4)` proviso):** not less than **2 meetings in each year**
  **AND** the period between meetings shall **not be more than 12 months**!
* Printed typos in PDF: `s. 6(2)(a)` `"Univeristy"`, `ss. 9, 10(3)` `"Center"`, `s. 10(3)`
  `"activates of the Centre"`. -/

def pscScopeAndProgrammesText : StatutoryText :=
  { act := "Pakistan Study Centres Act, 1976 (XXVII of 1976)"
    citation := "ss. 2(b), (e), 3"
    pdfFile := pscPdf
    pdfPage := 2
    verbatim := "(b) “Centre” means a Pakistan Study Centre established under section 3 and, except in that section and section 4, includes the Institute; | (e) “Institute” means the National Institute of Pakistan Studies, University of Islamabad; | 3. Establishment of Centre and the Institute. As soon as may be after the commencement of this Act, the Federal Government may by notification in the official Gazette, establish a Pakistan Study Centre in a University specified in the notification and the National Institute of Pakistan Studies in the University of Islamabad." }

def pscBoardPart1Text : StatutoryText :=
  { act := "Pakistan Study Centres Act, 1976 (XXVII of 1976)"
    citation := "ss. 4(b), 5(c), 6(1)(a)–(h)"
    pdfFile := pscPdf
    pdfPage := 3
    verbatim := "(b) establish under-graduate, graduate, post-graduate degree and other programmes in the relevant discipline in accordance with the standard and requirements of the University in which the Centre is established; | (c) establish M.A., M.Phil, Ph.D. and other programmes in the relevant discipline in accordance with the standard requirements of the University of Islamabad; | 6. Board of Governors.—(1) The management, overall control and supervision of the affairs of a Centre established in a University shall vest in a Board of Governors consisting of the following members, namely:— (a) Vice-Chancellor of the University, who shall also be its Chairman; (b) a representative of the Commission; (c) a representative of the Pakistan History Commission; (d) a representative of the Ministry of Education; (e) a representative of the National Educational Council; (f) Dean of the Faculty of the University; (g) two experts in the relevant discipline to be nominated by the Federal Government on the recommendation of the Commission; (h) one expert in the relevant discipline to be nominated by the Syndicate of the University;" }

def pscBoardPart2AndDirectorText : StatutoryText :=
  { act := "Pakistan Study Centres Act, 1976 (XXVII of 1976)"
    citation := "ss. 6(1)(i)–(j), 6(2)(a), 6(3)–(4), 7(1)–(2), 8(1)(a)–(b)"
    pdfFile := pscPdf
    pdfPage := 4
    verbatim := "(i) one expert in the relevant discipline to be nominated by the Academic Council of the University; (j) Director of the Centre. (2) In particular and without prejudice to the generality of the foregoing provision, a Board shall have the power to— (a) approve the academic and research programmes of the Centre with the concurrence of the Academic council of the Univeristy in which the centre is established; | (3) A member of a Board referred to in clause (g) of sub-section (1) shall hold office for such term as may be determined by the Federal Government. (4) The meetings of a Board shall be held as and when called by the Chairman: Provided that not less than two meetings shall be held in each year and the period between such meetings shall not be more than twelve months. | 7. Director.—(1) The Director shall be appointed by the Federal Government after consultation with the Commission and the University in which the Centre concerned is established on such remuneration and other terms and conditions of service as may be determined by the Federal Government. (2) The Director shall be the academic and executive head of the Centre and Secretary of the Board, and shall be responsible to the Board for carrying out the objectives of the Centre. | 8. Academic Committee.—(1) At each Centre there shall be an Academic Committee consisting of the following members, namely:— (a) Director of the Centre, who shall also be its convener; (b) all Professors and Associate Professors of the Centre; and" }

def pscAcademicFundAuditText : StatutoryText :=
  { act := "Pakistan Study Centres Act, 1976 (XXVII of 1976)"
    citation := "ss. 8(1)(c), 9, 10(2), 10A"
    pdfFile := pscPdf
    pdfPage := 5
    verbatim := "(c) two experts to be nominated by the Commission. | 9. Fund. Each Center shall have a fund to which shall be credited— (a) grants made by the Federal Government, the Provincial Government and the Commission; (b) contributions and donations from individuals, local bodies, corporations, institutions, organizations and agencies; and (c) income from fees. | (2) The accounts of a Centre shall be audited once in every year by an auditor appointed by the Commission on such remuneration, if any, to be paid by the Centre, as the Commission may fix. | 10A. Power to transfer Centres. The Federal Government may, by Order published in the official Gazette and subject to such terms and conditions as may be specified therein, transfer any Centre to a University or, as the case may be, the Provincial Government." }

/-- Section 6(1) exact seat count: 9 single seats `(a)–(f), (h)–(j)` + 2 Federal-Government
experts `(g)` = **11 members**. -/
def pscBoardMemberCount : Nat := 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1

/-- Section 6(4) proviso: requires BOTH at least **2 meetings in the year** AND **at most
12 months** between consecutive meetings (strictly enforced in 1976, unlike 1974/1975). -/
def pscMeetingsCompliant (meetingsInYear maxInterMeetingGapMonths : Nat) : Bool :=
  decide (2 ≤ meetingsInYear) && decide (maxInterMeetingGapMonths ≤ 12)

/-- Section 8(1): Academic Committee size = Director (1) + 2 Commission experts + all
Professors and Associate Professors of the Centre (`≥ 3`). -/
def pscAcademicCommitteeSize (professors associateProfessors : Nat) : Nat :=
  1 + professors + associateProfessors + 2

/-- Section 6(2)(a): Board approval of academic/research programmes requires concurrence of
the University's Academic Council. -/
def pscProgrammeApprovalValid (boardApproved academicCouncilConcurred : Bool) : Bool :=
  boardApproved && academicCouncilConcurred

/-- **Pakistan Study Centres Act, 1976 core governance invariants:** 11-member Board,
`≥ 2` meetings/year + `≤ 12`-month gap, Academic Council concurrence, and Academic Committee
size `≥ 3` for all faculty counts. -/
theorem psc_1976_governance_rules (p a : Nat) :
    pscBoardMemberCount = 11 ∧
    3 ≤ pscAcademicCommitteeSize p a ∧
    pscMeetingsCompliant 2 12 = true ∧
    pscMeetingsCompliant 2 13 = false ∧
    pscMeetingsCompliant 1 6 = false ∧
    pscProgrammeApprovalValid true true = true ∧
    pscProgrammeApprovalValid true false = false := by
  refine ⟨rfl, ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  dsimp only [pscAcademicCommitteeSize]
  have h1 : 1 ≤ 1 + p + a :=
    Nat.le_trans (z_le_add_right 1 p) (z_le_add_right (1 + p) a)
  exact Nat.add_le_add_right h1 2

/-! ## 6. Centres of Excellence Act, 1974 (Act No. XXIV of 1974, as amended by
       Act IX of 1976 and Ord. LVIII of 2002) -/

def coeBoardPart1Text : StatutoryText :=
  { act := "Centres of Excellence Act, 1974 (XXIV of 1974)"
    citation := "ss. 4(c), 5(1)(a)–(j), 5(2)(a)"
    pdfFile := coePdf
    pdfPage := 3
    verbatim := "(c) establish M.Phil, Ph. D. and other programmes in the relevant discipline in accordance with the standard and requirements of the University in which the Centre is established; | 5. Board of Governors.⎯ (1) The management, overall control and supervision of the affairs of a Centre established in a University shall vest in a Board of Governors consisting of the following members, namely:— (a) Vice-Chancellor of the University, who shall also be its Chairman. (b) A representative of the Commission. (c) A representative of the Pakistan Science Foundation. (d) A representative of the Ministry of Education. (e) Dean of the Faculty of the University. (f) Two experts in the subject to be nominated by the Federal Government on the recommendation of the commission. (g) One expert in the subject to be nominated by the Syndicate of the University. (h) One expert in the subject to be nominated by the Academic Council of the University. (i) One expert in the subject to be nominated by the National Education Council. (j) Director of the Centre. (2) In particular and without prejudice to the generality of the foregoing provision, the Board shall have the power to— (a) approve the academic and research programmes of the Centre with the concurrence of the Academic Council of the University in which the Centre is established." }

def coeBoardPart2AndDirectorText : StatutoryText :=
  { act := "Centres of Excellence Act, 1974 (XXIV of 1974)"
    citation := "ss. 5(3)–(4), 6(1)–(2), 7(1)"
    pdfFile := coePdf
    pdfPage := 4
    verbatim := "(3) A member of the Board referred to in paragraph (f) of sub-clause (1) shall hold office for such term as may be determined by the Federal Government. (4) The meetings of the Board shall be held as and when called by the Chairman: Provided that not less than two meetings shall be held in each year. | 6. Director.— (1) The Director shall be appointed by the Federal Government after consultation with the Commission and the Vice-Chancellor of the University in which the Centre concerned is established, on such remuneration and other terms and conditions of service as may be determined by the Federal Government. (2) The Director shall be the academic and executive head of the Centre and secretary of the Board, and shall be responsible to the Board for carrying out the objectives of the Centre. | 7. Academic Committee.— (1) At each Centre, there shall be an Academic Committee consisting of the following members, namely:— (a) Director of the Centre, who shall also be its Convener. (b) All Professors and Associate Professors of the Centre. (c) Two experts to be nominated by the Commission." }

def coeFundAuditTransferText : StatutoryText :=
  { act := "Centres of Excellence Act, 1974 (XXIV of 1974)"
    citation := "ss. 8, 9(2), 9A"
    pdfFile := coePdf
    pdfPage := 5
    verbatim := "8. Fund.⎯ Each Centre shall have a fund to which shall be credited— (a) grants made by the Federal Government, the Provincial Governments and the Commission; (b) contributions and donations from individuals, local bodies, corporations, institutions, organizations and agencies; and (c) income from fees. | (2) The accounts of a Centre shall be audited once in every year by an auditor appointed by the Commission on such remuneration, if any, to be paid by the Centre, as the Commission may fix. | 9A. Power to transfer Centres.⎯ The Federal Government may, by Order published in the official Gazette and subject to such terms and conditions as it may think fit to impose, transfer any Centre to a university or, as the case may be, the Provincial Government." }

/-- Section 5(1) exact seat count (post-1976 amendment): 9 single seats `(a)–(e), (g)–(j)` +
2 Federal-Government experts `(f)` = **11 members** (uniquely featuring the Pakistan Science
Foundation in `(c)`). -/
def coeBoardMemberCount : Nat := 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1 + 1

/-- Section 5(4) proviso: requires at least **2 meetings in each year** (no statutory
12-month inter-meeting gap ceiling!). -/
def coeMeetingsCompliant (meetingsInYear : Nat) : Bool :=
  decide (2 ≤ meetingsInYear)

/-- Section 7(1): Academic Committee size = Director (1) + all Professors and Associate
Professors + 2 Commission experts. -/
def coeAcademicCommitteeSize (professors associateProfessors : Nat) : Nat :=
  1 + professors + associateProfessors + 2

/-- **Centres of Excellence Act, 1974 core governance invariants:** 11-member Board (including
PSF), `≥ 2` meetings/year, and Academic Committee size `≥ 3` for all faculty counts. -/
theorem coe_1974_governance_rules (p a : Nat) :
    coeBoardMemberCount = 11 ∧
    3 ≤ coeAcademicCommitteeSize p a ∧
    coeMeetingsCompliant 2 = true ∧
    coeMeetingsCompliant 1 = false := by
  refine ⟨rfl, ?_, by decide +kernel, by decide +kernel⟩
  dsimp only [coeAcademicCommitteeSize]
  have h1 : 1 ≤ 1 + p + a :=
    Nat.le_trans (z_le_add_right 1 p) (z_le_add_right (1 + p) a)
  exact Nat.add_le_add_right h1 2

/-! ## 7. Area Study Centres Act, 1975 (Act No. XLV of 1975, as amended by Ord. LVIII of 2002)

**Primary-source note:**
* Printed typo in Long Title (p. 2): `"which effect the national interest"` (for `"affect"`,
  which is spelled correctly in the Preamble immediately below). -/

def ascBoardPart1Text : StatutoryText :=
  { act := "Area Study Centres Act, 1975 (XLV of 1975)"
    citation := "ss. 4(c), 5(1)(a)–(j), 5(2)(a)"
    pdfFile := ascPdf
    pdfPage := 3
    verbatim := "(c) establish M. Phil., Ph. D. and other programmes in the relevant disciplines in accordance with the standard and requirements of the University; | 5. Board of Governors.— (1) The management, overall control and supervision of the affairs of a Centre established in University shall vest in a Board of Governors consisting of the following, members, namely:— (a) Vice-Chancellor of the University, who shall also be its Chairman; (b) a representative of the Commission; (c) a representative of the Pakistan History Commission; (d) a representative of the Ministry of Foreign Affairs; (e) a representative of the Ministry of Education; (f) Dean of the Faculty of the University; (g) two experts in the relevant discipline to be nominated by the Federal Government on the recommendation of the Commission; (h) one nominee of the Syndicate of the University; (i) one nominee of the Academic Council of the university; and (j) Director of the Centre. (2) In particular and without prejudice to the generality of the foregoing provision, a Board shall have the power to— (a) approve the academic and research programmes of the Centre, with the concurrence of the Academic Council of the University;" }

def ascBoardPart2AndDirectorText : StatutoryText :=
  { act := "Area Study Centres Act, 1975 (XLV of 1975)"
    citation := "ss. 5(3)–(4), 6(1)–(2), 7(1), 8"
    pdfFile := ascPdf
    pdfPage := 4
    verbatim := "(3) A member of a Board referred to in clause (g) of Subsection (1) shall hold office for such term as may be determined by the Federal Government. (4) The meetings of a Board shall be held as and when called by the Chairman: Provided that not less than two meetings shall be held in each year. | 6.Director.— (1) The Director shall be appointed by the Federal Government on the recommendation of the Commission on such remuneration and other terms and conditions of service as may be determined by the Federal Government in consultation with the University. (2) The Director shall be the academic and executive head of the Centre and Secretary of the Board, and shall be responsible to the Board for carrying out the objectives of the Centre. | 7. Academic Committee.— (1) At each Centre there shall be an Academic Committee consisting of the following members, namely: — (a) the Director, who shall also be its convener; (b) all Professors and Associate Professors of the Centre; and (c) two experts to be nominated by the Commission. | 8. Fund. Each Centre shall have a fund to which shall be credited— (a) grants made by the Federal Government, the Provincial Governments and the Commission; (b) contributions and donations from individuals, local bodies, corporations, institutions, organizations and agencies; and (c) income from fees." }

def ascAuditAndTransferText : StatutoryText :=
  { act := "Area Study Centres Act, 1975 (XLV of 1975)"
    citation := "ss. 9(2), 9A"
    pdfFile := ascPdf
    pdfPage := 5
    verbatim := "(2) The accounts of a Centre shall be audited once every year by an auditor appointed by the Commission on such remuneration, if any, to be paid by the Centre, as the Commission may fix. | 9 A. Power to transfer Centres. The Federal Government may, by Order published in the official Gazette and subject to such conditions as may be specified therein, transfer any Centre to a university or as the case may be, the provincial Government." }

/-- Section 5(1) exact seat count: 9 single seats `(a)–(f), (h)–(j)` + 2 Federal-Government
experts `(g)` = **11 members** (uniquely featuring the Ministry of Foreign Affairs in `(d)`
and having **no** National Education Council seat). -/
def ascBoardMemberCount : Nat := 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 1

/-- Section 5(4) proviso: requires at least **2 meetings in each year** (no statutory
12-month inter-meeting gap ceiling!). -/
def ascMeetingsCompliant (meetingsInYear : Nat) : Bool :=
  decide (2 ≤ meetingsInYear)

/-- Section 7(1): Academic Committee size = Director (1) + all Professors and Associate
Professors + 2 Commission experts. -/
def ascAcademicCommitteeSize (professors associateProfessors : Nat) : Nat :=
  1 + professors + associateProfessors + 2

/-- **Area Study Centres Act, 1975 core governance invariants:** 11-member Board (including
MOFA & PHC), `≥ 2` meetings/year, and Academic Committee size `≥ 3` for all faculty counts. -/
theorem asc_1975_governance_rules (p a : Nat) :
    ascBoardMemberCount = 11 ∧
    3 ≤ ascAcademicCommitteeSize p a ∧
    ascMeetingsCompliant 2 = true ∧
    ascMeetingsCompliant 1 = false := by
  refine ⟨rfl, ?_, by decide +kernel, by decide +kernel⟩
  dsimp only [ascAcademicCommitteeSize]
  have h1 : 1 ≤ 1 + p + a :=
    Nat.le_trans (z_le_add_right 1 p) (z_le_add_right (1 + p) a)
  exact Nat.add_le_add_right h1 2

/-! ### 7A. Cross-Statute Comparative Framework: Centres of Excellence (1974) vs.
          Area Study Centres (1975) vs. Pakistan Study Centres (1976) -/

inductive StudyCentreAct where
  | centresOfExcellence1974
  | areaStudyCentres1975
  | pakistanStudyCentres1976
  deriving DecidableEq, Repr

inductive DirectorAppointmentMode where
  | consultationWithCommissionAndViceChancellor
  | recommendationOfCommissionTermsWithUniversity
  | consultationWithCommissionAndUniversity
  deriving DecidableEq, Repr

/-- Exact structural profile extracted verbatim from each of the three study-centre Acts.

`centreExpresslyListsUndergrad` records only whether the Act's programme clause **expressly
lists** under-graduate programmes. The 1976 Act does (`s. 4(b)`: `establish under-graduate,
graduate, post-graduate degree and other programmes`). The 1974 and 1975 Acts (`s. 4(c)` of
each) say `M.Phil, Ph. D. and other programmes` / `M. Phil., Ph. D. and other programmes`:
`false` there means *not expressly listed* — the residual words `"and other programmes"` do
not exclude under-graduate teaching, and nothing in either Act prohibits it. -/
structure StudyCentreProfile where
  boardMemberCount            : Nat
  statutoryNumericQuorum      : Option Nat
  fixedNumericTermYears       : Option Nat
  minMeetingsPerYear          : Nat
  maxInterMeetingGapMonths    : Option Nat
  hasPSFSeat                  : Bool
  hasPHCSeat                  : Bool
  hasMOFASeat                 : Bool
  hasNECSeat                  : Bool
  directorAppointment         : DirectorAppointmentMode
  createsSeparateNationalInst : Bool
  centreExpresslyListsUndergrad : Bool
  academicCommitteeBaseSize   : Nat
  annualAuditRequired         : Bool
  has2002TransferPower        : Bool
  deriving DecidableEq, Repr

def studyCentreProfile : StudyCentreAct → StudyCentreProfile
  | .centresOfExcellence1974 =>
      { boardMemberCount := coeBoardMemberCount
        statutoryNumericQuorum := none
        fixedNumericTermYears := none
        minMeetingsPerYear := 2
        maxInterMeetingGapMonths := none
        hasPSFSeat := true
        hasPHCSeat := false
        hasMOFASeat := false
        hasNECSeat := true
        directorAppointment := .consultationWithCommissionAndViceChancellor
        createsSeparateNationalInst := false
        centreExpresslyListsUndergrad := false
        academicCommitteeBaseSize := coeAcademicCommitteeSize 0 0
        annualAuditRequired := true
        has2002TransferPower := true }
  | .areaStudyCentres1975 =>
      { boardMemberCount := ascBoardMemberCount
        statutoryNumericQuorum := none
        fixedNumericTermYears := none
        minMeetingsPerYear := 2
        maxInterMeetingGapMonths := none
        hasPSFSeat := false
        hasPHCSeat := true
        hasMOFASeat := true
        hasNECSeat := false
        directorAppointment := .recommendationOfCommissionTermsWithUniversity
        createsSeparateNationalInst := false
        centreExpresslyListsUndergrad := false
        academicCommitteeBaseSize := ascAcademicCommitteeSize 0 0
        annualAuditRequired := true
        has2002TransferPower := true }
  | .pakistanStudyCentres1976 =>
      { boardMemberCount := pscBoardMemberCount
        statutoryNumericQuorum := none
        fixedNumericTermYears := none
        minMeetingsPerYear := 2
        maxInterMeetingGapMonths := some 12
        hasPSFSeat := false
        hasPHCSeat := true
        hasMOFASeat := false
        hasNECSeat := true
        directorAppointment := .consultationWithCommissionAndUniversity
        createsSeparateNationalInst := true
        centreExpresslyListsUndergrad := true
        academicCommitteeBaseSize := pscAcademicCommitteeSize 0 0
        annualAuditRequired := true
        has2002TransferPower := true }

/-- Unified meeting-schedule compliance check across the three Acts: `1976` enforces the
`≤ 12`-month inter-meeting gap cap in addition to `≥ 2` meetings/year, whereas `1974` and
`1975` test only `≥ 2` meetings/year. -/
def studyCentreScheduleCompliant (act : StudyCentreAct)
    (meetingsInYear maxInterMeetingGapMonths : Nat) : Bool :=
  match act with
  | .centresOfExcellence1974  => coeMeetingsCompliant meetingsInYear
  | .areaStudyCentres1975     => ascMeetingsCompliant meetingsInYear
  | .pakistanStudyCentres1976 => pscMeetingsCompliant meetingsInYear maxInterMeetingGapMonths

/-- **Cross-statute comparative theorem (1974 vs. 1975 vs. 1976 Study Centre Acts):**
1. **Invariants across all three Acts:** every Board has exactly **11** members, **no**
   statutory numeric quorum, **no** fixed numeric term of years (only the 2 Federal-Govt
   experts have a term clause, determined by the Federal Government), minimum **2** meetings
   per year, Academic Committee base size **3** (`Director + 2 UGC experts`, plus all
   Professors & Associate Professors, identical across all three for every `p, a`), annual
   Commission-appointed audit, and 2002 Federal transfer power.
2. **Exact statutory divergences:**
   * Only **1976** caps the inter-meeting gap at `≤ 12` months: a schedule holding 2 meetings
     per year with a 21-month gap (e.g. Jan 1–2 of Year 1 and Nov–Dec of Year 2) satisfies
     `1974` and `1975` while violating `1976`.
   * Distinct Board constituencies: `1974` uniquely includes PSF (+ NEC), `1975` uniquely
     includes MOFA (+ PHC, no NEC), and `1976` combines PHC + NEC (no PSF, no MOFA).
   * Three distinct statutory Director-appointment formulas.
   * Only **1976** establishes a separate National Institute (NIPS, University of Islamabad)
     and expressly lists under-graduate degree programmes among those its Centres may
     establish (the 1974 and 1975 Acts name only `M.Phil`, `Ph. D.` `"and other programmes"`,
     which neither lists nor excludes under-graduate programmes). -/
theorem study_centres_1974_1975_1976_comparison :
    (∀ a : StudyCentreAct,
      (studyCentreProfile a).boardMemberCount = 11 ∧
      (studyCentreProfile a).statutoryNumericQuorum = none ∧
      (studyCentreProfile a).fixedNumericTermYears = none ∧
      (studyCentreProfile a).minMeetingsPerYear = 2 ∧
      (studyCentreProfile a).academicCommitteeBaseSize = 3 ∧
      (studyCentreProfile a).annualAuditRequired = true ∧
      (studyCentreProfile a).has2002TransferPower = true) ∧
    (∀ p a : Nat,
      coeAcademicCommitteeSize p a = ascAcademicCommitteeSize p a ∧
      ascAcademicCommitteeSize p a = pscAcademicCommitteeSize p a) ∧
    studyCentreScheduleCompliant .centresOfExcellence1974 2 21 = true ∧
    studyCentreScheduleCompliant .areaStudyCentres1975 2 21 = true ∧
    studyCentreScheduleCompliant .pakistanStudyCentres1976 2 21 = false ∧
    studyCentreScheduleCompliant .pakistanStudyCentres1976 2 12 = true ∧
    (studyCentreProfile .centresOfExcellence1974).hasPSFSeat = true ∧
    (studyCentreProfile .areaStudyCentres1975).hasMOFASeat = true ∧
    (studyCentreProfile .areaStudyCentres1975).hasNECSeat = false ∧
    (studyCentreProfile .pakistanStudyCentres1976).hasPHCSeat = true ∧
    (studyCentreProfile .pakistanStudyCentres1976).hasNECSeat = true ∧
    (studyCentreProfile .pakistanStudyCentres1976).createsSeparateNationalInst = true ∧
    (studyCentreProfile .pakistanStudyCentres1976).centreExpresslyListsUndergrad = true ∧
    (studyCentreProfile .centresOfExcellence1974).centreExpresslyListsUndergrad = false ∧
    (studyCentreProfile .areaStudyCentres1975).centreExpresslyListsUndergrad = false ∧
    (studyCentreProfile .centresOfExcellence1974).directorAppointment ≠
      (studyCentreProfile .areaStudyCentres1975).directorAppointment ∧
    (studyCentreProfile .areaStudyCentres1975).directorAppointment ≠
      (studyCentreProfile .pakistanStudyCentres1976).directorAppointment ∧
    (studyCentreProfile .centresOfExcellence1974).directorAppointment ≠
      (studyCentreProfile .pakistanStudyCentres1976).directorAppointment := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro a
    cases a <;> decide +kernel
  · intro p a
    exact ⟨rfl, rfl⟩

/-! ## 8. Pakistan Junior Cadet Corps Act, 1953 (Act No. XXXVI of 1953)

**Primary-source discovery:**
* Cadet eligibility under `s. 5(1)(i)` is that the boy `"is above thirteen years of age"` at
  commencement of the academic year OR by **1st April** of that year. `"Above thirteen years
  of age"` is satisfied the moment he is older than exactly thirteen — a boy aged **13 years
  6 months is above thirteen** — so age is modelled with sub-year precision (completed years
  plus days since the last birthday). Comparing completed years alone (`13 < completedYears`)
  would wrongly exclude every 13-year-old until his 14th birthday. Only a boy who is under
  thirteen, or exactly thirteen (his 13th birthday itself), fails the test — and there is
  **NO statutory upper age cap of 16** in the Act! (School-level scoping comes from
  `s. 4(1)`: boys of the **two final classes** of a boys' school.)
* Officer appointment age under `s. 6(1)` is **`23 ≤ age ≤ 35`**, with mandatory cessation
  on **attaining age 45** (`s. 10(2)(ii)`).
* Officers and cadets are **never liable to perform military service of any kind** (`s. 13`),
  and officers are subject to the Pakistan Army Act, 1952 **only while undergoing `s. 7`
  training** (`s. 8`). -/

def jccUnitsText : StatutoryText :=
  { act := "Pakistan Junior Cadet Corps Act, 1953 (XXXVI of 1953)"
    citation := "s. 4(1)–(2)"
    pdfFile := jccPdf
    pdfPage := 2
    verbatim := "4. Constitution and organization of units.___ (1) Subject to the control of the Federal Government, the Chief of the Army Staff may, by order in writing, direct the constitution and maintenance for any boys’ school in Pakistan of two separate companies of the Junior Cadet Corps, each company to consist of the boys of one of each of the two final classes of the school, and may direct the disbandment of the companies so constituted. (2) The companies constituted under sub-section (1) from schools located in the same revenue district shall jointly constitute a battalion to be designated after the name of that district." }

def jccEnrolmentAndOfficersText : StatutoryText :=
  { act := "Pakistan Junior Cadet Corps Act, 1953 (XXXVI of 1953)"
    citation := "ss. 5(1)–(2), 6(1), 7, 8, 10(1)"
    pdfFile := jccPdf
    pdfPage := 3
    verbatim := "(i) is above thirteen years of age, at the commencement of the academic year, or by the first day of April of that year, and (ii) is certified on examination by an officer of the Pakistan Army Medical Corps to be physically fit to undergo the prescribed military training, shall be deemed to have been enrolled as a cadet in that company. (2) A student who is deemed to be enrolled as a cadet in a company under sub-section (1) shall not cease to belong to that company, until he passes out of or otherwise leaves, the class for which the company was constituted, or is duly certified by an officer of the Pakistan Army Medical Corps to have become physically unfit to undergo further military training. 6. Officers of the Junior Cadet Corps.___ (1) The Federal Government, on the recommendation of the Headmaster of the school for which units of the Junior Cadet Corps have been constituted under sub-section (1) of section 4, supported by the Director of Public Instruction of the Province concerned and the officer commanding the local military formation being not below the rank of brigadier, may appoint any member of the staff of that school, who is not less than twenty-three and not more than thirty-five years of age, as an officer of the corps. | 7. Officers to be attached to regular units for training. An officer of the Junior Cadet Corps shall be liable, under the orders of the officer commanding the local military formation being not below the rank of brigadier, to be attached to a unit of the regular army for undergoing the military training prescribed for his class. 8. Officers to be subject to military law. An officer of the Junior Cadet Corps shall, when undergoing military training under section 7, be subject to * * * the Pakistan Army Act, 1952 (XXXIX of 1952), in such manner and to such extent as may be prescribed. | 10. Termination of officer’s commissions.___ (1) The Federal Government may withdraw the commission of an officer at any time and for any cause whatever." }

/-- Companies per designated boys' school under `s. 4(1)` (one for each of the two final
classes). -/
def jccCompaniesPerSchool : Nat := 2

/-- Age with sub-year precision: `completedYears` whole years plus `extraDays` days elapsed
since the last birthday (`extraDays < 366`; `extraDays = 0` is the birthday itself). -/
structure AgeYearsDays where
  completedYears : Nat
  extraDays      : Nat
  deriving DecidableEq, Repr

/-- Section 5(1)(i): `is above thirteen years of age`. A boy is above thirteen once he is
older than exactly thirteen years: either he has completed 14 or more years, or he has
completed 13 years and at least one further day (`13 < completedYears ∨ (completedYears = 13
∧ 0 < extraDays)`). So `(13, 0)` — the 13th birthday — is **not** above thirteen, while
`(13, 1)` and `(13, 180)` are. Treating the birthday itself as `"exactly"` rather than
`"above"` thirteen is the strict reading of `"above"`; ill-formed ages (`extraDays ≥ 366`)
are rejected. There is no upper bound. -/
def jccAboveThirteen (age : AgeYearsDays) : Bool :=
  decide (age.extraDays < 366) &&
    (decide (13 < age.completedYears) ||
      (decide (age.completedYears = 13) && decide (0 < age.extraDays)))

/-- Section 5(1): deemed cadet enrolment — student of one of the two final classes of a
designated boys' school who `is above thirteen years of age, at the commencement of the
academic year, or by the first day of April of that year` (either reference date suffices;
`jccAboveThirteen`, with no upper age cap in the statute) AND is certified physically fit by
a PAMC officer. -/
def jccDeemedEnrolledCadet (inDesignatedFinalClass : Bool)
    (ageAtAcademicStart ageByAprilFirst : AgeYearsDays) (pamcCertifiedFit : Bool) : Bool :=
  inDesignatedFinalClass &&
    (jccAboveThirteen ageAtAcademicStart || jccAboveThirteen ageByAprilFirst) &&
    pamcCertifiedFit

/-- Section 5(2): a deemed-enrolled cadet ceases to belong to the company ONLY upon passing
out / leaving that class OR being certified physically unfit by a PAMC officer. -/
def jccCadetCeases (passedOutOrLeftClass pamcCertifiedUnfit : Bool) : Bool :=
  passedOutOrLeftClass || pamcCertifiedUnfit

/-- Army rank scale for the `≥ Brigadier` statutory command floor in `ss. 6(1), 7`
(superior ranks are strictly included). -/
inductive ArmyCommandRank where
  | lieutenantColonel
  | colonel
  | brigadier
  | majorGeneral
  | lieutenantGeneral
  | general
  deriving DecidableEq, Repr

def jccCommanderRankMeetsBrigadier : ArmyCommandRank → Bool
  | .lieutenantColonel => false
  | .colonel           => false
  | .brigadier         => true
  | .majorGeneral      => true
  | .lieutenantGeneral => true
  | .general           => true

/-- Section 6(1): JCC officer appointment eligibility — school staff member aged
**`23 ≤ age ≤ 35`**, recommended by Headmaster, supported by Provincial DPI and local
formation commander **not below Brigadier**. -/
def jccOfficerAppointmentEligible (isSchoolStaff : Bool) (ageYears : Nat)
    (headmasterRec dpiSupport : Bool) (commanderRank : ArmyCommandRank) : Bool :=
  isSchoolStaff && decide (23 ≤ ageYears) && decide (ageYears ≤ 35) &&
    headmasterRec && dpiSupport && jccCommanderRankMeetsBrigadier commanderRank

/-- Section 8: a JCC officer is subject to the Pakistan Army Act, 1952 **only** when
undergoing military training under `s. 7`. -/
def jccOfficerSubjectToArmyAct (undergoingS7Training : Bool) : Bool :=
  undergoingS7Training

def jccTerminationDisciplineServiceText : StatutoryText :=
  { act := "Pakistan Junior Cadet Corps Act, 1953 (XXXVI of 1953)"
    citation := "ss. 10(2), 12(1)–(3), 13"
    pdfFile := jccPdf
    pdfPage := 4
    verbatim := "(2) An officer of the Junior Cadet Corps shall cease to hold his commission___ (i) on ceasing to be a member of the staff of the school from which he received his commission: Provided that an officer who is immediately re-employed in another school for which companies of the Junior Cadet Corps have been constituted under subsection (1) of section 4 may, on the recommendation of the Headmaster of that school, be allowed by the Chief of the Army Staff to retain his commission ; (ii) on attaining the age of forty-five years. | 12. Discipline of Cadets.___ (1) The Headmaster of each school shall be Honorary commanding officer of the companies constituted for his school under sub-section (1) of section 4 and the primary responsibility for enforcing discipline in those companies shall rest on him. (2) With the approval of the Chief of the Army staff the Headmaster of each school may frame rules for the punishment of cadets who wilfully and without reasonable cause absent them-selves from parades held for imparting the prescribed military training or who are otherwise guilty of conduct to the prejudice of good order and discipline in the Junior Cadet Corps. (3) In addition to any other punishment, which the Headmaster may specify therein, the rules made under sub-section (2) shall provide for the subjection of the offender to extra drill for twenty minutes. 13. Members of Junior Cadet Corps not to be liable to perform service.___ Officers and cadets of the Junior Cadet Corps shall not be liable to perform military service of any kind whatever." }

/-- Section 10(2): automatic cessation of a JCC officer's commission — on attaining age **45**,
OR on ceasing to be staff of the commissioning school UNLESS immediately re-employed at another
JCC school with that Headmaster's recommendation AND COAS retention approval. -/
def jccOfficerCommissionCeases (ageYears : Nat) (leftOriginalSchoolStaff
    immediatelyReemployedAtJccSchool newHeadmasterRec coasAllowedRetention : Bool) : Bool :=
  decide (45 ≤ ageYears) ||
    (leftOriginalSchoolStaff &&
      !(immediatelyReemployedAtJccSchool && newHeadmasterRec && coasAllowedRetention))

/-- Section 12(3): cadet punishment rules framed by the Headmaster (with COAS approval) must
provide for **20 minutes' extra drill**. -/
def jccMandatoryExtraDrillMinutes : Nat := 20

/-- Section 13: neither officers nor cadets of the JCC are liable to perform military service
of any kind whatever. -/
def jccLiableForMilitaryService (_isOfficer : Bool) : Bool := false

/-- **Exact characterization of `s. 5(1)(i)` `"above thirteen years of age"`:** for EVERY age
`(y, d)`, the test passes iff the age is well-formed (`d < 366`) and either `13 < y` or
`y = 13` with at least one day past the birthday. -/
theorem jccAboveThirteen_iff (y d : Nat) :
    jccAboveThirteen ⟨y, d⟩ = true ↔ (d < 366 ∧ (13 < y ∨ (y = 13 ∧ 0 < d))) := by
  constructor
  · intro h
    have h' : (decide (d < 366) && (decide (13 < y) || (decide (y = 13) && decide (0 < d))))
        = true := h
    have hd : d < 366 := of_decide_eq_true (z_and_left h')
    cases z_or_elim (z_and_right h') with
    | inl h13 => exact ⟨hd, Or.inl (of_decide_eq_true h13)⟩
    | inr h2 =>
      exact ⟨hd, Or.inr ⟨of_decide_eq_true (z_and_left h2), of_decide_eq_true (z_and_right h2)⟩⟩
  · intro h
    show (decide (d < 366) && (decide (13 < y) || (decide (y = 13) && decide (0 < d)))) = true
    refine z_and_intro (decide_eq_true h.1) ?_
    cases h.2 with
    | inl h13 => exact z_or_intro_left _ (decide_eq_true h13)
    | inr h2 =>
      exact z_or_intro_right _ (z_and_intro (decide_eq_true h2.1) (decide_eq_true h2.2))

/-- **Universal Junior Cadet Corps age theorems:**
(1) `s. 5(1)(i)` `"above thirteen years of age"` at sub-year precision: every boy under
thirteen fails whatever the day count; the exact 13th birthday `(13, 0)` fails; **every**
13-year-old at least one day past his birthday passes (so 13 years 6 months passes — he need
not wait for his 14th birthday); and every older boy passes, with **no statutory upper age
cap** (e.g. no age-16 cap in the Act);
(2) every age within the `s. 6(1)` officer appointment band (`23 ≤ age ≤ 35`) is strictly
below the `s. 10(2)(ii)` mandatory retirement age of 45. -/
theorem jcc_age_universal_bounds (age : Nat) :
    (∀ y d, y < 13 → jccDeemedEnrolledCadet true ⟨y, d⟩ ⟨y, d⟩ true = false) ∧
    jccDeemedEnrolledCadet true ⟨13, 0⟩ ⟨13, 0⟩ true = false ∧
    (∀ d, 0 < d → d < 366 → jccDeemedEnrolledCadet true ⟨13, d⟩ ⟨13, d⟩ true = true) ∧
    (∀ y d, 13 < y → d < 366 → jccDeemedEnrolledCadet true ⟨y, d⟩ ⟨y, d⟩ true = true) ∧
    (jccOfficerAppointmentEligible true age true true .brigadier = true →
      jccOfficerCommissionCeases age false false false false = false) := by
  refine ⟨?_, by decide +kernel, ?_, ?_, ?_⟩
  · intro y d hlt
    have hno : jccAboveThirteen ⟨y, d⟩ = false := by
      apply z_eq_false_of_not
      intro habove
      cases ((jccAboveThirteen_iff y d).mp habove).2 with
      | inl h13 => exact Nat.lt_irrefl 13 (Nat.lt_trans h13 hlt)
      | inr h2 => exact Nat.lt_irrefl 13 (h2.1 ▸ hlt)
    dsimp only [jccDeemedEnrolledCadet]
    rw [hno]; rfl
  · intro d hpos hd
    have hyes : jccAboveThirteen ⟨13, d⟩ = true :=
      (jccAboveThirteen_iff 13 d).mpr ⟨hd, Or.inr ⟨rfl, hpos⟩⟩
    dsimp only [jccDeemedEnrolledCadet]
    rw [hyes]; rfl
  · intro y d hgt hd
    have hyes : jccAboveThirteen ⟨y, d⟩ = true :=
      (jccAboveThirteen_iff y d).mpr ⟨hd, Or.inl hgt⟩
    dsimp only [jccDeemedEnrolledCadet]
    rw [hyes]; rfl
  · intro helig
    have h1 := z_and_left (z_and_left (z_and_left helig))
    have hle35 : age ≤ 35 := of_decide_eq_true (z_and_right h1)
    have hlt45 : age < 45 := Nat.lt_of_le_of_lt hle35 (by decide +kernel : 35 < 45)
    dsimp only [jccOfficerCommissionCeases]
    rw [decide_eq_false (Nat.not_le_of_gt hlt45)]; rfl

/-- **Junior Cadet Corps age, officer-commission, discipline & zero-service rules:**
proves `"above thirteen years of age"` at sub-year precision (the 13th birthday fails; 13
years 1 day and **13 years 6 months** pass; 12 years 364 days fails; a boy 12 at the start of
the academic year but past 13 by 1 April passes; 17 still passes because no 16-year cap
exists in the Act; an ill-formed age of `13 years 400 days` is rejected), `23–35` officer
appointment window, `≥ Brigadier` rank floor (including Major
General / General), `s. 8` training-only Army Act subjection, age-45 retirement & immediate
re-employment proviso, 20-minute extra drill, and universal non-liability for military service. -/
theorem jcc_age_officer_discipline_and_service_rules :
    jccCompaniesPerSchool = 2 ∧
    jccAboveThirteen ⟨13, 0⟩ = false ∧
    jccAboveThirteen ⟨13, 1⟩ = true ∧
    jccAboveThirteen ⟨13, 180⟩ = true ∧
    jccAboveThirteen ⟨12, 364⟩ = false ∧
    jccAboveThirteen ⟨14, 0⟩ = true ∧
    jccAboveThirteen ⟨13, 400⟩ = false ∧
    jccDeemedEnrolledCadet true ⟨13, 0⟩ ⟨13, 0⟩ true = false ∧
    jccDeemedEnrolledCadet true ⟨13, 180⟩ ⟨13, 180⟩ true = true ∧
    jccDeemedEnrolledCadet true ⟨12, 300⟩ ⟨13, 1⟩ true = true ∧
    jccDeemedEnrolledCadet true ⟨12, 100⟩ ⟨12, 364⟩ true = false ∧
    jccDeemedEnrolledCadet true ⟨14, 0⟩ ⟨14, 0⟩ false = false ∧
    jccDeemedEnrolledCadet false ⟨14, 0⟩ ⟨14, 0⟩ true = false ∧
    jccDeemedEnrolledCadet true ⟨17, 0⟩ ⟨17, 0⟩ true = true ∧
    jccCadetCeases false false = false ∧ jccCadetCeases false true = true ∧
    jccOfficerAppointmentEligible true 22 true true .brigadier = false ∧
    jccOfficerAppointmentEligible true 23 true true .brigadier = true ∧
    jccOfficerAppointmentEligible true 35 true true .majorGeneral = true ∧
    jccOfficerAppointmentEligible true 36 true true .brigadier = false ∧
    jccOfficerAppointmentEligible true 30 true true .colonel = false ∧
    jccOfficerSubjectToArmyAct false = false ∧ jccOfficerSubjectToArmyAct true = true ∧
    jccOfficerCommissionCeases 44 false false false false = false ∧
    jccOfficerCommissionCeases 45 false false false false = true ∧
    jccOfficerCommissionCeases 30 true true true true = false ∧
    jccOfficerCommissionCeases 30 true true true false = true ∧
    jccMandatoryExtraDrillMinutes = 20 ∧
    jccLiableForMilitaryService true = false ∧ jccLiableForMilitaryService false = false := by
  decide +kernel

/-! ## 9. Religious Societies Act, 1880 (Act No. I of 1880)

**Primary-source discoveries:**
* **NO 3-month notice/publication clock** exists in the Religious Societies Act, 1880!
  (That clock belongs to Societies Registration Act, 1860 `s. 13`.) Under `s. 6`, a
  `≥ 3/5` vote of total members dissolves the society **forthwith, or at the time then
  agreed upon**.
* Three distinct supermajority thresholds operate across `ss. 2, 6, 7`:
  1. `s. 2`: **`≥ 2/3` of members actually present** to appoint a new trustee (when instrument
     prescribes no mode or prescribed mode cannot be used).
  2. `s. 6`: **`≥ 3/5` of total members** to dissolve the body.
  3. `s. 7`: **`≥ 3/5` of members present** at a convened meeting to designate the recipient
     religious/charitable body for post-dissolution surplus (under `s. 7` itself members may
     never receive profit).
* **`s. 8` saving:** `Nothing in sections 6 and 7 shall be deemed to affect any provision
  contained in any instrument for the dissolution of such body, or for the payment or
  distribution of such property`. An express provision of the society's own instrument on
  dissolution, or on payment / distribution of the property, therefore prevails over the
  statutory defaults in `ss. 6–7` — including the `s. 7` bar on distribution among members.
* Printed footnote anomaly on p. 2: text carries superscripts `1`–`6`, while bottom footnotes
  are numbered `1`–`7` (shifted by one from fn. 2 onward). -/

def rsaExtentTrusteeMemoText : StatutoryText :=
  { act := "Religious Societies Act, 1880 (I of 1880)"
    citation := "ss. 1, 2, 3"
    pdfFile := rsaPdf
    pdfPage := 2
    verbatim := "Local extent. It * * * shall extend to the whole of Pakistan but nothing herein contained shall apply to any Hindus, Muslims or Buddhists, or to any persons whom the Provincial Government may from time to time, by notification in the Official Gazette, exclude from the operation of this Act. 2. Appointment of new trustee in cases not otherwise provided for. | such new trustee may be appointed in such manner as may be agreed upon by such body, or by a majority of not less than two-thirds of the members of such body actually present at the meeting at which the appointment is made. 3. Appointment under section 2 to be recorded in a memorandum under the hand of the chairman of the meeting. Every appointment of new trustees under section 2 shall be made to appear by some memorandum under the hand of the chairman for the time being of the meeting at which such appointment is made. Such memorandum shall be in the form set forth in the schedule hereto annexed, or as near thereto as circumstances allow, shall be executed and attested by two or more credible witnesses in the presence of such meeting, and shall be deemed to be a document of which the registration is required by the Registration Act, 1908 (XVI of 1908) section 17." }

/-- Community category for `s. 1` statutory scope of the Religious Societies Act, 1880. -/
inductive RsaCommunity where
  | hindu
  | muslim
  | buddhist
  | otherCommunity
  deriving DecidableEq, Repr

/-- Section 1: Act applies only to non-Hindu, non-Muslim, non-Buddhist religious societies
that have not been excluded by Provincial Government Gazette notification. -/
def rsaActApplies (comm : RsaCommunity) (excludedByProvNotification : Bool) : Bool :=
  (match comm with
   | .otherCommunity => true
   | _               => false) && !excludedByProvNotification

/-- Section 2: appointment of a new trustee by default statutory vote requires at least
**two-thirds (`2/3`) of members actually present** at the meeting (when instrument is silent
or unworkable, and not otherwise agreed by the body). -/
def rsaTrusteeAppointmentVoteSufficient (votesFor membersActuallyPresent : Nat) : Bool :=
  fractionAtLeast votesFor membersActuallyPresent 2 3

/-- Section 3, execution and attestation: a `s. 2` trustee-appointment memorandum must be
`under the hand of the chairman for the time being of the meeting` and `executed and attested
by two or more credible witnesses in the presence of such meeting` (in the scheduled form or
as near to it as circumstances allow). Registration is a separate matter — see
`rsaMemorandumRegistrationCompulsory`. -/
def rsaMemorandumFormallyValid (signedByChairman : Bool)
    (credibleWitnessesInPresence : Nat) : Bool :=
  signedByChairman && decide (2 ≤ credibleWitnessesInPresence)

/-- Section 3, registration: the memorandum `shall be deemed to be a document of which the
registration is required by the Registration Act, 1908 (XVI of 1908) section 17`. `s. 3`
thus **deems the memorandum compulsorily registrable**; it does not itself make registration
a condition of the memorandum's execution or attestation, and the consequences of
non-registration are those of the Registration Act, not of this Act. -/
def rsaMemorandumRegistrationCompulsory : Bool := true

/-- Section 3 read as a whole: a memorandum that is both duly executed and attested
(`rsaMemorandumFormallyValid`) **and** registered as the Registration Act requires of a
`s. 17` document. -/
def rsaMemorandumExecutedAttestedAndRegistered (signedByChairman : Bool)
    (credibleWitnessesInPresence : Nat) (registeredUnderRegistrationAct : Bool) : Bool :=
  rsaMemorandumFormallyValid signedByChairman credibleWitnessesInPresence &&
    registeredUnderRegistrationAct

def rsaVestingDissolutionSurplusText : StatutoryText :=
  { act := "Religious Societies Act, 1880 (I of 1880)"
    citation := "ss. 4, 6, 7, 8, 9"
    pdfFile := rsaPdf
    pdfPage := 3
    verbatim := "4. Property to vest in new trustees without conveyance. When any new trustees have been appointed, whether in the manner prescribed by any such instrument as aforesaid or in the manner hereinbefore provided, the property subject to the trust shall forthwith, notwithstanding anything contained in any such instrument, become vested, without any conveyance or other assurance, in such new trustees and the old continuing trustees jointly, or, if there are no old continuing trustees, in such new trustees wholly, upon the same trusts, and with and subject to the same powers and provisions, as it was vested in the old trustees. | 6. Provision for dissolution of Societies and adjustment of their affairs. Any number not less than three-fifths of the members of any such body as aforesaid may at a meeting convened for the purpose determine that such body shall be dissolved; and thereupon it shall be dissolved forthwith, or at the time then agreed upon; | 7. Upon a dissolution no member to receive profit. If upon the dissolution of any such body there remains, after the satisfaction of all its debts and liabilities, any property whatsoever, the same shall not be paid to or distributed among the members of such body or any of them, but shall be given to some other body of persons associated for the purpose of maintaining religious worship or some other religious or charitable purpose to be determined by the votes of not less than three-fifths of the members present at a meeting convened in this behalf, or in default thereof by such Court as last aforesaid. 8. Saving of certain provisions of instruments. Nothing in sections 6 and 7 shall be deemed to affect any provision contained in any instrument for the dissolution of such body, or for the payment or distribution of such property. 9. Questions may be submitted to High Court. | Any opinion given by the Court on an application under this section shall be deemed to have the force of a declaratory decree." }

/-- Section 4: vesting mode upon appointment of new trustees without conveyance. -/
inductive RsaVestingResult where
  | jointlyInNewAndContinuingOld
  | whollyInNewTrustees
  deriving DecidableEq, Repr

def rsaTrustPropertyVesting (oldContinuingTrustees : Nat) : RsaVestingResult :=
  if oldContinuingTrustees = 0 then .whollyInNewTrustees else .jointlyInNewAndContinuingOld

/-- Section 6: statutory dissolution resolution requires **not less than three-fifths (`3/5`)
of the total members** of the body at a meeting convened for the purpose (dissolution takes
effect forthwith or at the agreed time — no 3-month notice period in this Act). This is the
statutory default: by `s. 8` it does not affect any provision of the body's instrument for
its dissolution. -/
def rsaDissolutionVoteSufficient (votesFor totalMembers : Nat) : Bool :=
  fractionAtLeast votesFor totalMembers 3 5

/-- Sections 7 and 8: lawful disposition of property remaining on dissolution.

* `s. 8` (verbatim): `Nothing in sections 6 and 7 shall be deemed to affect any provision
  contained in any instrument for the dissolution of such body, or for the payment or
  distribution of such property.` So where the disposition follows an express provision of
  the body's instrument for payment or distribution of the property
  (`followsExpressInstrumentDistributionClause`), `s. 7` does not touch it — it is lawful
  **even if that provision distributes the property among members**.
* Otherwise `s. 7` governs: the property `shall not be paid to or distributed among the
  members of such body or any of them`, and must go to another religious / charitable body
  chosen by **`≥ 3/5` of members present** at a meeting convened for the purpose OR, in
  default, by the principal District Civil Court. -/
def rsaSurplusDispositionLawful (followsExpressInstrumentDistributionClause
    distributedToAnyMember : Bool) (votesForCharitableTransfer membersPresent : Nat)
    (orderedByDistrictCivilCourtInDefault : Bool) : Bool :=
  followsExpressInstrumentDistributionClause ||
    (!distributedToAnyMember &&
      (fractionAtLeast votesForCharitableTransfer membersPresent 3 5 ||
        orderedByDistrictCivilCourtInDefault))

/-- **Religious Societies Act scope, 2/3 trustee vote, 2-witness memo, vesting, 3/5
dissolution & surplus rules:** the memorandum's execution / attestation (chairman + `≥ 2`
credible witnesses) is checked separately from its compulsory registration; and a surplus
disposition is lawful under `s. 7` (no member distribution; `3/5` of members present or Court
order) **or** because it follows an express instrument provision saved by `s. 8` — which
holds even for a distribution among members that `s. 7` alone would forbid. -/
theorem rsa_trustee_vesting_dissolution_and_surplus :
    rsaActApplies .hindu false = false ∧
    rsaActApplies .muslim false = false ∧
    rsaActApplies .buddhist false = false ∧
    rsaActApplies .otherCommunity false = true ∧
    rsaActApplies .otherCommunity true = false ∧
    rsaTrusteeAppointmentVoteSufficient 4 6 = true ∧
    rsaTrusteeAppointmentVoteSufficient 3 6 = false ∧
    rsaTrusteeAppointmentVoteSufficient 3 4 = true ∧
    rsaTrusteeAppointmentVoteSufficient 2 4 = false ∧
    rsaMemorandumFormallyValid true 2 = true ∧
    rsaMemorandumFormallyValid true 1 = false ∧
    rsaMemorandumFormallyValid false 2 = false ∧
    rsaMemorandumRegistrationCompulsory = true ∧
    rsaMemorandumExecutedAttestedAndRegistered true 2 true = true ∧
    rsaMemorandumExecutedAttestedAndRegistered true 2 false = false ∧
    rsaMemorandumExecutedAttestedAndRegistered true 1 true = false ∧
    rsaTrustPropertyVesting 0 = .whollyInNewTrustees ∧
    rsaTrustPropertyVesting 2 = .jointlyInNewAndContinuingOld ∧
    rsaDissolutionVoteSufficient 3 5 = true ∧
    rsaDissolutionVoteSufficient 2 5 = false ∧
    rsaDissolutionVoteSufficient 4 6 = true ∧
    rsaDissolutionVoteSufficient 3 6 = false ∧
    rsaSurplusDispositionLawful false true 5 5 true = false ∧
    rsaSurplusDispositionLawful false false 3 5 false = true ∧
    rsaSurplusDispositionLawful false false 0 5 true = true ∧
    rsaSurplusDispositionLawful false false 2 5 false = false ∧
    rsaSurplusDispositionLawful true true 0 5 false = true ∧
    rsaSurplusDispositionLawful true false 0 0 false = true := by
  decide +kernel

/-- **Supermajority hierarchy (`RSA s. 2` 2/3 strictly implies `RSA s. 6` 3/5):**
For EVERY vote count `k` and member count `n`, passing the `2/3` trustee-appointment
supermajority automatically passes the `3/5` dissolution supermajority (since `10/15 > 9/15`),
while `k = 3, n = 5` strictly separates them. Moreover, where no instrument provision saved by
`s. 8` governs the disposition, `s. 7` NEVER allows distributing surplus property to any
member; and a disposition that follows such an instrument provision is ALWAYS left untouched
by `s. 7` (`s. 8`), whatever the votes and whoever the recipients. -/
theorem rsa_two_thirds_stricter_than_three_fifths (k n : Nat) :
    (rsaTrusteeAppointmentVoteSufficient k n = true →
      rsaDissolutionVoteSufficient k n = true) ∧
    (rsaDissolutionVoteSufficient 3 5 = true ∧
      rsaTrusteeAppointmentVoteSufficient 3 5 = false) ∧
    (∀ v m c, rsaSurplusDispositionLawful false true v m c = false) ∧
    (∀ d v m c, rsaSurplusDispositionLawful true d v m c = true) := by
  refine ⟨?_, by decide +kernel, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  intro h23
  have hpos : 0 < n := of_decide_eq_true (z_and_left (z_and_left h23))
  have hle : 2 * n ≤ 3 * k := of_decide_eq_true (z_and_right h23)
  have h10 : 5 * (2 * n) ≤ 5 * (3 * k) := z_mul_le_mul_left 5 hle
  have h9le10 : 3 * (3 * n) ≤ 5 * (2 * n) := by
    rw [← z_mul_assoc 3 3 n, ← z_mul_assoc 5 2 n]
    have h910 : 9 ≤ 10 := by decide +kernel
    rw [Nat.mul_comm 9 n, Nat.mul_comm 10 n]
    exact z_mul_le_mul_left n h910
  have h3le5 : 3 * (3 * n) ≤ 3 * (5 * k) := by
    have h15 : 5 * (3 * k) = 3 * (5 * k) := by
      rw [← z_mul_assoc 5 3 k, ← z_mul_assoc 3 5 k]
    rw [← h15]
    exact Nat.le_trans h9le10 h10
  have h35 : 3 * n ≤ 5 * k := z_le_of_mul_le_mul_left (by decide +kernel : 0 < 3) h3le5
  exact z_and_intro (z_and_intro (decide_eq_true hpos) rfl) (decide_eq_true h35)

/-- **Cross-statute exact ratio identity (`RSA 1880 s. 6` = `FCA 1975 s. 5(2)`):**
For EVERY positive or zero member count `n` and vote count `k`, the Religious Societies Act
1880 `s. 6` three-fifths threshold (`3/5`) is identically equivalent to the Foreign Cultural
Associations Act 1975 `s. 5(2)` sixty-percent threshold (`60/100`). -/
theorem rsa_three_fifths_equals_fca_sixty_percent (k n : Nat) :
    rsaDissolutionVoteSufficient k n = fcaDissolutionApplicationValid k n := by
  dsimp only [rsaDissolutionVoteSufficient, fcaDissolutionApplicationValid, fractionAtLeast]
  cases decide (0 < n)
  · rfl
  · show decide (3 * n ≤ 5 * k) = decide (60 * n ≤ 100 * k)
    have h60 : 60 * n = 20 * (3 * n) := by
      rw [← z_mul_assoc 20 3 n]
    have h100 : 100 * k = 20 * (5 * k) := by
      rw [← z_mul_assoc 20 5 k]
    by_cases h : 3 * n ≤ 5 * k
    · have h2 : 60 * n ≤ 100 * k := by
        rw [h60, h100]
        exact z_mul_le_mul_left 20 h
      rw [decide_eq_true h, decide_eq_true h2]
    · have h2 : ¬ (60 * n ≤ 100 * k) := by
        intro hle
        rw [h60, h100] at hle
        exact h (z_le_of_mul_le_mul_left (by decide +kernel : 0 < 20) hle)
      rw [decide_eq_false h, decide_eq_false h2]

/-! ## 10. Oaths Act, 1873 (Act No. X of 1873)

**Primary-source drafting notes:**
* **1981 Ordinance XXVII amendments:** substituted `s. 6` so that a **Muslim witness or
  interpreter MUST make an oath** (`s. 6(1)`), while a **non-Muslim** makes an oath OR (if
  objecting) an affirmation (`s. 6(2)` — printed heading typo `"no abjection"`!); added the
  defence-witness exception to the `s. 5` criminal-accused oath bar; omitted `s. 5(c)`
  (`Jurors`) while leaving the marginal word `"Jurors."` printed before the 1939 child-witness
  proviso; and substituted `s. 4(b)` to include `"or ship"` while proviso (1) still refers
  only to `"within the limits of the station"`. -/

def oathsSavingAndAuthorityText : StatutoryText :=
  { act := "Oaths Act, 1873 (X of 1873)"
    citation := "ss. 3, 4(a)–(b)"
    pdfFile := oathsPdf
    pdfPage := 2
    verbatim := "3. Saving of certain oaths and affirmations. Nothing herein contained applies to proceedings before Courts Martial, or to oaths, affirmations or declarations prescribed by or under any law or President’ warrants * for the time being in force. | 4. Authority to administer oaths and affirmations.- The following Courts and persons are authorized to administer, by themselves or by an officer empowered by them in this behalf, oaths and affirmations in discharge of the duties or in exercise of the powers imposed or conferred upon them respectively by law:__ (a) all Courts and persons having by law or consent of parties authority to receive evidence; (b) the Commanding Officer of any military, naval or air force station or ship occupied by the Armed Forces of Pakistan, provided that the oath or affirmation is administered within the limits of the station or on the ship." }

def oathsS4ProvisoS5S6Text : StatutoryText :=
  { act := "Oaths Act, 1873 (X of 1873)"
    citation := "ss. 4 provisos, 5, 6"
    pdfFile := oathsPdf
    pdfPage := 3
    verbatim := "Provided— (1) that the oath or affirmation be administered within the limits of the station, and (2) that the oath or affirmation be such as a Justice of the Peace is competent to administer in Pakistan. | 5. Oaths or affirmations to be made by. Oaths or affirmations shall be made by the following persons:— (a) witnesses; all witnesses, that is to say, all persons who may law fully be examined, or give, or be required to give, evidence by or before any Court or person having by law or consent of parties authority to examine such persons or to receive evidence; and (b) interpreters; interpreters of questions put to, and evidence given by, witnesses : | Provided that where the witness is a child under twelve years of age, and the Court or person having authority to examine such witness is of opinion that, though he understands the duty of speaking the truth, he does not understand the nature of an oath or affirmation, the foregoing provisions of this section and the provisions of section 6 shall not apply to such witness, but in any such case the absence of an oath or affirmation shall not render inadmissible any evidence given by such witness nor affect the obligation of the witness to state the truth. Nothing herein contained shall render it lawful to administer, in a criminal proceeding, an oath or affirmation to the accused person, unless he is examined as a witness for the defence, or necessary to administer to the official interpreter of any Court, after he has entered on the execution of the duties of his office, an oath or affirmation that he will faithfully discharge those duties. 6. Oath by a Muslim or by a non-Muslim who has no abjection.—(1) Where the witness or interpreter is a Muslim, he shall make an oath. (2) Where the witness or interpreter is not a Muslim, he shall make an oath or, if he has an objection to making an oath, an affirmation." }

/-- Section 3: Act does NOT apply to Court Martial proceedings or oaths prescribed by special
law / Presidential warrants. -/
def oathsActApplies (isCourtMartial prescribedBySpecialLawOrWarrant : Bool) : Bool :=
  !isCourtMartial && !prescribedBySpecialLawOrWarrant

/-- Section 4: administrator authority — either (a) Court / person authorized by law or party
consent to receive evidence, OR (b) Armed Forces Commanding Officer of station/ship acting
within station/ship limits AND within Pakistan JP competence. -/
def oathsAuthorizedAdministrator (courtOrEvidenceReceiver isArmedForcesCO
    withinStationOrShipLimits jpCompetentInPakistan : Bool) : Bool :=
  courtOrEvidenceReceiver ||
    (isArmedForcesCO && withinStationOrShipLimits && jpCompetentInPakistan)

/-- Section 5 child-witness proviso: applies when witness is **strictly under 12 years old**
(`age < 12`), understands the duty of speaking the truth, and does NOT understand the nature
of an oath or affirmation. -/
def oathsChildExemptFromOath (ageYears : Nat) (understandsTruthDuty
    understandsOathNature : Bool) : Bool :=
  decide (ageYears < 12) && understandsTruthDuty && !understandsOathNature

/-- Section 5 criminal-accused rule: administering an oath/affirmation to an accused in a
criminal proceeding is lawful **only if** examined as a witness for the defence. -/
def oathsAccusedMayBeSworn (inCriminalProceeding examinedAsDefenceWitness : Bool) : Bool :=
  !inCriminalProceeding || examinedAsDefenceWitness

/-- Section 5 role categories and whether oath/affirmation is required. -/
inductive OathsPersonRole where
  | witness
  | privateInterpreter
  | officialCourtInterpreterAlreadyInOffice
  deriving DecidableEq, Repr

def oathsRequiredUnderS5 (role : OathsPersonRole) (isChildExempt : Bool) : Bool :=
  match role with
  | .witness => !isChildExempt
  | .privateInterpreter => true
  | .officialCourtInterpreterAlreadyInOffice => false

/-- Section 6: statutory mode required of a witness or interpreter subject to `s. 5`. -/
inductive OathsMode where
  | oath
  | affirmation
  deriving DecidableEq, Repr

/-- Section 6(1)–(2): a Muslim witness/interpreter must make an **oath**; a non-Muslim must
make an oath, or an **affirmation** if objecting to making an oath. -/
def oathsS6ModeLawful (isMuslim objectsToOath : Bool) (mode : OathsMode) : Bool :=
  if isMuslim then
    mode == .oath
  else
    if objectsToOath then mode == .affirmation else mode == .oath

def oathsSpecialAndSavingText : StatutoryText :=
  { act := "Oaths Act, 1873 (X of 1873)"
    citation := "ss. 8, 9, 10, 11, 12, 13, 14"
    pdfFile := oathsPdf
    pdfPage := 4
    verbatim := "8. Power of Court to tender certain oaths. If any party to, or witness in, any judicial proceeding offers to give evidence on oath or solemn affirmation in any form common amongst, or held binding by, persons of the race or persuasion to which he belongs, and not repugnant to justice or decency, and not purporting to affect any third person, the Court may, if it thinks fit, notwithstanding anything herein before contained, tender such oath or affirmation to him. 9. Court may ask party or witness whether he will make oath proposed by opposite party. If any party to any judicial proceeding offers to be bound by any such oath or solemn affirmation as is mentioned in section 8, if such oath or affirmation is made by the other party to, or by any witness in, such proceeding, the Court may, if it thinks fit, ask such party or witness, or cause him to be asked, whether or not he will make the oath or affirmation: Provided that no party or witness shall be compelled to attend personally in Court solely for the purpose of answering such question. | 11. Evidence conclusive as against person offering to be bound. The evidence so given shall, as against the person who offered to be bound as aforesaid, be conclusive proof of the matter stated. 12. Procedure in case of refusal to make oath. If the party or witness refuses to make the oath or solemn affirmation referred to in section 8, he shall not be compelled to make it, but the Court shall record, as part of the proceedings, the nature of the oath or affirmation proposed, the facts that he was asked whether he would make it, and that he refused it, together with any reason which he may assign for his refusal. | 13. Proceedings and evidence not invalidated by omission of oath or irregularity. No omission to take any oath or make any affirmation, no substitution of anyone for any other of them, and no irregularity whatever, in the form in which anyone of them is administered, shall invalidate any proceeding or render inadmissible any evidence whatever, in or in respect of which such omission, substitution or irregularity took place, or shall affect the obligation of a witness to state the truth. 14. Persons giving evidence bound to state the truth. Every person giving evidence on any subject before any Court or person hereby authorized to administer oaths and affirmations shall be bound to state the truth on such subject." }

/-- Section 8: special oath/affirmation may be tendered only if (1) common amongst or held
binding by the person's race or persuasion, (2) NOT repugnant to justice or decency, AND
(3) NOT purporting to affect any third person. -/
def oathsS8Tenderable (commonOrHeldBinding repugnantToJusticeOrDecency
    purportsToAffectThirdPerson : Bool) : Bool :=
  commonOrHeldBinding && !repugnantToJusticeOrDecency && !purportsToAffectThirdPerson

/-- Section 11: special-oath evidence is **conclusive proof ONLY as against the party who
offered to be bound** (never conclusive against a non-offering party or third person). -/
def oathsS11ConclusiveAgainst (s8Valid oathAcceptedAndGiven
    targetIsOfferingParty : Bool) : Bool :=
  s8Valid && oathAcceptedAndGiven && targetIsOfferingParty

/-- Section 12: upon refusal, compulsion is strictly prohibited (`false`), and the Court
must record all four statutory particulars: (1) nature of proposed oath/affirmation,
(2) fact asked, (3) fact refused, and (4) any reason assigned for refusal. -/
def oathsS12RefusalRecordComplete (recordedNature recordedAsked recordedRefused
    recordedAssignedReasonIfAny : Bool) : Bool :=
  recordedNature && recordedAsked && recordedRefused && recordedAssignedReasonIfAny

/-- Section 13 & 14: kinds of oath defects — none of which ever invalidates the proceeding,
renders evidence inadmissible, or relieves the witness of the obligation to state the truth. -/
inductive OathDefect where
  | completeOmission
  | substitutionOfOathAndAffirmation
  | formIrregularity
  deriving DecidableEq, Repr

def oathsS13InvalidatesProceeding (_d : OathDefect) : Bool := false
def oathsS13RendersEvidenceInadmissible (_d : OathDefect) : Bool := false
def oathsS13PreservesTruthObligation (_d : OathDefect) : Bool := true

def oathsS16Text : StatutoryText :=
  { act := "Oaths Act, 1873 (X of 1873)"
    citation := "s. 16"
    pdfFile := oathsPdf
    pdfPage := 5
    verbatim := "16. Official oaths abolished. Subject to the provisions of sections 3 and 5, no person appointed to any office shall, before entering on the execution of the duties of his office, be required to make any oath, or to make or subscribe any affirmation or declaration whatever." }

/-- Section 16: official oaths of office are abolished unless saved by `s. 3` (law /
Presidential warrant) or `s. 5`. -/
def oathsOfficialOathRequired (savedByS3OrS5 : Bool) : Bool := savedByS3OrS5

/-- **Universal Oaths Act structural guards:**
(1) the `s. 5` child-witness exemption is strictly `< 12` years;
(2) under `s. 6(1)` (1981 amendment), a Muslim witness/interpreter may never substitute an
affirmation;
(3) under `s. 11`, special-oath evidence is NEVER conclusive proof against a non-offering
party or third person. -/
theorem oaths_act_universal_guards (age : Nat) (obj v a : Bool) :
    (age < 12 → oathsChildExemptFromOath age true false = true) ∧
    (12 ≤ age → oathsChildExemptFromOath age true false = false) ∧
    oathsS6ModeLawful true obj .affirmation = false ∧
    oathsS11ConclusiveAgainst v a false = false ∧
    oathsOfficialOathRequired false = false ∧
    oathsOfficialOathRequired true = true := by
  refine ⟨?_, ?_, rfl, ?_, rfl, rfl⟩
  · intro hlt
    dsimp only [oathsChildExemptFromOath]; rw [decide_eq_true hlt]; rfl
  · intro hge
    dsimp only [oathsChildExemptFromOath]; rw [decide_eq_false (Nat.not_lt_of_ge hge)]; rfl
  · dsimp only [oathsS11ConclusiveAgainst]; exact z_and_false_right _

/-- **Oaths Act scope, child-under-12 proviso, criminal-accused bar, s. 6 Muslim/non-Muslim
rule, ss. 8–12 special oath, and s. 13 universal saving:** -/
theorem oaths_act_complete_rules :
    oathsActApplies true false = false ∧
    oathsActApplies false false = true ∧
    oathsAuthorizedAdministrator false true true true = true ∧
    oathsAuthorizedAdministrator false true false true = false ∧
    oathsChildExemptFromOath 11 true false = true ∧
    oathsChildExemptFromOath 12 true false = false ∧
    oathsChildExemptFromOath 10 true true = false ∧
    oathsChildExemptFromOath 10 false false = false ∧
    oathsAccusedMayBeSworn true false = false ∧
    oathsAccusedMayBeSworn true true = true ∧
    oathsRequiredUnderS5 .officialCourtInterpreterAlreadyInOffice false = false ∧
    oathsS6ModeLawful true true .oath = true ∧
    oathsS6ModeLawful true true .affirmation = false ∧
    oathsS6ModeLawful false true .affirmation = true ∧
    oathsS6ModeLawful false false .oath = true ∧
    oathsS8Tenderable true false false = true ∧
    oathsS8Tenderable true false true = false ∧
    oathsS8Tenderable true true false = false ∧
    oathsS11ConclusiveAgainst true true true = true ∧
    oathsS11ConclusiveAgainst true true false = false ∧
    oathsS12RefusalRecordComplete true true true true = true ∧
    oathsS12RefusalRecordComplete true true true false = false ∧
    (∀ d : OathDefect,
      oathsS13InvalidatesProceeding d = false ∧
      oathsS13RendersEvidenceInadmissible d = false ∧
      oathsS13PreservesTruthObligation d = true) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, ?_⟩
  intro d
  cases d <;> decide +kernel

/-! ## 11. Commercial Documents Evidence Act, 1939 (Act No. XXX of 1939)

**Primary-source discoveries:**
* **Exact Schedule counts:**
  - **Part I (`SHALL presume`, `s. 3(a)`):** numbered 1–24 with **Item 22 omitted** by the
    Adaptation of Central Acts & Ordinances Order, 1949 (Order No. 4 of 1949) → **23 operative
    items**!
  - **Part II (`MAY presume`, `s. 3(b)`):** numbered 1–21, all operative → **21 operative
    items**!
  - **Total operative scheduled classes = 44** (`23 + 21`).
* **Statutory overlay / historical note:** The 1939 Act refers in text to `"the Evidence Act,
  1872 (I of 1872)"`, which was repealed and replaced in Pakistan by the **Qanun-e-Shahadat
  Order, 1984 (P.O. No. 10 of 1984)** (Art. 2(7)–(8) defining `"may presume"` and `"shall
  presume"`). Also note the printed footnote numbering glitch on p. 2 (`s. 1(2)` has
  superscript `1` while the footnote below is numbered `2`). -/

def cdeCoreText : StatutoryText :=
  { act := "Commercial Documents Evidence Act, 1939 (XXX of 1939)"
    citation := "ss. 2, 3, 4"
    pdfFile := cdePdf
    pdfPage := 2
    verbatim := "2. Statements of relevant facts in scheduled documents to be themselves relevant facts. Notwithstanding anything contained in the Evidence Act, 1872 (I of 1872), statements of facts in issue or of relevant facts made in any document included in the Schedule as to matters usually stated in such document shall be themselves relevant facts within the meaning of that Act. 3. Presumption as to genuineness of documents. For the purposes of the Evidence Act, 1872 (I of 1872), and notwithstanding anything contained therein, a Court __ (a) shall presume, within the meaning of that Act, in relation to documents included in Part I of the Schedule, and (b) may presume, within the meaning of that Act, in relation to documents included in Part II of the Schedule,__ that any document purporting to be a document included in Part I or Part II of the Schedule, as the case may be, and to have been duly made by or under the appropriate authority, was so made and that the statements contained therein are accurate. 4. Definition. In the Schedule the expression “recognised Chamber of Commerce” means a Chamber of Commerce recognised by the Government of its country as being competent to issue certificates of origin, and includes any other association similarly recognised." }

def cdePart1Page3Text : StatutoryText :=
  { act := "Commercial Documents Evidence Act, 1939 (XXX of 1939)"
    citation := "Schedule Part I, Items 1–15"
    pdfFile := cdePdf
    pdfPage := 3
    verbatim := "PART I Documents in relation to which the Court “SHALL presume” 1. Lloyd’s Register of Shipping. 2. Lloyd’s Daily Shipping Index. 3. Lloyd’s Loading List. 4. Lloyd’s Weekly Casualty Reports. 5. Certificate of delivery of goods to the Manchester Ship Canal Company. 6. Official log book, Supplementary Official log book and official wireless log kept by a British ship. 7. Certificate of Registry, Safety Certificate, Safety Radio-Telegraphy Certificate, Exemption Certificate, Certificate of Survey, Declaration of Survey, International Load Line Certificate Pakistan Load Line Certificate, Report of Survey of a ship provisionally detained and unsafe, Report of Survey to be served upon the master of a ship declared unsafe upon survey, Docking Certificate, Memorandum issued under Article 56 of the International Convention for the Safety of Life at Sea, 1929. 8. Certificates A and B, issued under the Merchant Shipping Act, 1923. 9. The following documents relating to marine insurance, namely, insurance policy, receipt for premium, certificate of insurance and insurance cover note. 10. Certificate concerning the loss of country craft issued by the appropriate authority under Department of Commerce, Mercantile Marine Department Circular No. 2 of 1938. 11. Protest made before a Notary Public or other duly authorised official by a master of a ship relating to circumstances calculated to affect the liability of the ship-owner. 12. Licence or permit for radio-telegraph apparatus carried in ships or aircraft. 13. Certificate of registration of an aircraft granted by the Government of the country to which the aircraft belongs. 14. Certificate of airworthiness of an aircraft granted or validated by, or under the authority of, the Government of, the country to which the aircraft belongs. 15. Licences and certificates of competency of aircraft personnel granted or validated by, or under the authority of, the Government of the country to which the personnel belongs." }

def cdePart1Page4AndPart2StartText : StatutoryText :=
  { act := "Commercial Documents Evidence Act, 1939 (XXX of 1939)"
    citation := "Schedule Part I, Items 16–24 (Item 22 omitted); Part II, Items 1–3"
    pdfFile := cdePdf
    pdfPage := 4
    verbatim := "16. Ground Engineer’s Licence issued by a competent authority authorised in this behalf by Government. 17. Consular Certificate in respect of goods shipped or shut out, consular certificates of origin, and consular invoice. 18. Certificate of origin of goods issued (but not merely attested) by a recognised Chamber of Commerce, or by a Pakistan or British Consular Officer or Pakistan or British Trade Commissioner or Agent. 19. Receipt for payment of customs duty issued by a Customs authority. 20. Schedule issued by a Port, Dock, Harbour, Wharfage or Warehouse authority, or by a Railway company, showing fees, dues, freights or other charges for the storage, transport or other services in connection with goods. 21. Tonnage schedule and schedule of fees, commission or other charges for services rendered, issued by a recognised Chamber of Commerce. 22. * * * * * * * 23. Copy, certified by the Registrar of Companies, of the memorandum or the articles of association of a company, filed under the Companies Act, 1913. 24. Protest, noting and certifying the dishonour of a bill of exchange, made before a Notary Public or other duly authorised official. PART II Documents in relation to which the Court “MAY presume” 1. Survey Report issued by a competent authority __ (i) in respect of cargo loaded ; or (ii) certifying the quantity of coal loaded ; or (iii) in respect of the security of hatches. 2. Official log book, Supplementary Official log book and official wireless log kept by a foreign ship. 3. Dock certificate, dock challan, dock receipt or warrant, Port Warehouse certificate or warrant, issued by, or under the authority of, a Port, Dock, Harbour or Wharfage authority." }

def cdePart2Page5Text : StatutoryText :=
  { act := "Commercial Documents Evidence Act, 1939 (XXX of 1939)"
    citation := "Schedule Part II, Items 4–21"
    pdfFile := cdePdf
    pdfPage := 5
    verbatim := "4. Certificate issued by a Port, Dock, Harbour, Wharfage or other authority having control of acceptance of goods for shipping, transport or delivery, relating to the date or time of shipment of goods, arrival of goods for acceptance, arrival of vessels or acceptance or delivery of goods, or to the allocation of berthing accommodation to vessels. 5. Export Application issued by a Port authority showing dues paid, weight and measurement and the shutting out of a consignment. 6. Certificate or receipt showing the weight or measurement of a consignment issued by the official measurer of the Conference Lines, or by a sworn or licensed measurer, or by a recognised Chamber of Commerce. 7. Reports and publications issued by a Port authority showing the movement of vessels, and certificates issued by such authority relating to such movements. 8. Certificate of safety for flight signed by a licensed Ground Engineer. 9. Aircraft Log Book, Journey Log Book and Log Book, maintained by the owner or operator in respect of aircraft. 10. Passenger List or Manifest of Goods carried in public transport aircraft. 11. Passenger ticket, issued by a steamship company or air transport company. 12. Air Consignment Note and Baggage Check, issued by an air transport company in respect of goods carried by air, and the counterfoil or duplicate thereof retained by the carrier. 13. Aircraft Load Sheet. 14. Storage warrant of a warehouse recognized by a Customs, Excise, Port, Dock, Harbour or Wharfage authority. 15. Acknowledgment receipt for goods granted by a Port, Dock, Harbour, Wharfage or Warehouse authority or by a Railway or Steamship company. 16. Customs or Excise pass and Customs or Excise permit or certificate, issued by a Customs or Excise authority. 17. Force majeure certificate issued by a recognised Chamber of Commerce. 18. Receipt of a Railway or Steamship company granted to a consignor in acknowledgment of goods entrusted to the company for transport. 19. Receipt granted by the Posts and Telegraphs Department. 20. Certificate or survey award issued by a recognised Chamber of Commerce relating to the quality, size, weight or valuation of any goods, count of yarn or percentage of moisture in yarn and other goods. 21. Copy, certified by the Registrar of Companies, of the Balance Sheet, Profit and Loss Account, and audit report of a company, filed with the said Registrar under the Companies Act, 1913, and the rules made there under." }

/-- Statutory evidentiary presumption force under `s. 3(a)–(b)`. -/
inductive CdePresumptionForce where
  | shallPresume
  | mayPresume
  deriving DecidableEq, Repr

/-- Exhaustive enumeration of all **44 operative items** in the Schedule of the Commercial
Documents Evidence Act, 1939: **23 items** in Part I (Items 1–21, 23–24; Item 22 omitted by
Order 4 of 1949) and **21 items** in Part II (Items 1–21). -/
inductive CdeScheduledDoc where
  -- Part I (SHALL presume): 23 operative items (slot 22 omitted)
  | p1_01_lloydsRegister
  | p1_02_lloydsDailyShippingIndex
  | p1_03_lloydsLoadingList
  | p1_04_lloydsWeeklyCasualtyReports
  | p1_05_manchesterShipCanalDeliveryCert
  | p1_06_britishShipOfficialAndWirelessLog
  | p1_07_shipRegistrySafetyLoadLineSurveyCerts
  | p1_08_merchantShipping1923CertsAB
  | p1_09_marineInsurancePolicyReceiptCertCoverNote
  | p1_10_countryCraftLossCertCircular1938
  | p1_11_shipMasterNotarialProtest
  | p1_12_shipOrAircraftRadioTelegraphLicence
  | p1_13_aircraftRegistrationCert
  | p1_14_aircraftAirworthinessCert
  | p1_15_aircraftPersonnelCompetencyLicences
  | p1_16_groundEngineerLicence
  | p1_17_consularGoodsOriginInvoiceCerts
  | p1_18_certificateOfOriginIssuedNotMerelyAttested
  | p1_19_customsDutyPaymentReceipt
  | p1_20_portDockRailwayChargesSchedule
  | p1_21_chamberTonnageAndFeesSchedule
  -- Item 22 omitted by Adaptation of Central Acts & Ordinances Order, 1949 (Order No. 4 of 1949)
  | p1_23_registrarCertifiedMemoOrArticles
  | p1_24_billOfExchangeDishonourNotarialProtest
  -- Part II (MAY presume): 21 operative items
  | p2_01_cargoCoalHatchSurveyReport
  | p2_02_foreignShipOfficialAndWirelessLog
  | p2_03_dockOrPortWarehouseCertChallanWarrant
  | p2_04_portShippingDateArrivalBerthCert
  | p2_05_portExportApplication
  | p2_06_conferenceOrSwornOrChamberWeightCert
  | p2_07_portVesselMovementReports
  | p2_08_groundEngineerFlightSafetyCert
  | p2_09_aircraftAndJourneyLogBooks
  | p2_10_publicTransportAircraftPassengerOrGoodsManifest
  | p2_11_steamshipOrAirPassengerTicket
  | p2_12_airConsignmentNoteAndBaggageCheck
  | p2_13_aircraftLoadSheet
  | p2_14_recognizedWarehouseStorageWarrant
  | p2_15_portWarehouseRailwaySteamshipAcknowledgment
  | p2_16_customsOrExcisePassPermitCert
  | p2_17_chamberForceMajeureCert
  | p2_18_railwayOrSteamshipConsignorReceipt
  | p2_19_postsAndTelegraphsReceipt
  | p2_20_chamberQualityWeightValuationYarnAward
  | p2_21_registrarCertifiedBalanceSheetPLAuditReport
  deriving DecidableEq, Repr

/-- Section 3(a)–(b): exact statutory presumption force (`shallPresume` for Part I,
`mayPresume` for Part II). -/
def cdePresumptionForce : CdeScheduledDoc → CdePresumptionForce
  | .p1_01_lloydsRegister
  | .p1_02_lloydsDailyShippingIndex
  | .p1_03_lloydsLoadingList
  | .p1_04_lloydsWeeklyCasualtyReports
  | .p1_05_manchesterShipCanalDeliveryCert
  | .p1_06_britishShipOfficialAndWirelessLog
  | .p1_07_shipRegistrySafetyLoadLineSurveyCerts
  | .p1_08_merchantShipping1923CertsAB
  | .p1_09_marineInsurancePolicyReceiptCertCoverNote
  | .p1_10_countryCraftLossCertCircular1938
  | .p1_11_shipMasterNotarialProtest
  | .p1_12_shipOrAircraftRadioTelegraphLicence
  | .p1_13_aircraftRegistrationCert
  | .p1_14_aircraftAirworthinessCert
  | .p1_15_aircraftPersonnelCompetencyLicences
  | .p1_16_groundEngineerLicence
  | .p1_17_consularGoodsOriginInvoiceCerts
  | .p1_18_certificateOfOriginIssuedNotMerelyAttested
  | .p1_19_customsDutyPaymentReceipt
  | .p1_20_portDockRailwayChargesSchedule
  | .p1_21_chamberTonnageAndFeesSchedule
  | .p1_23_registrarCertifiedMemoOrArticles
  | .p1_24_billOfExchangeDishonourNotarialProtest => .shallPresume
  | _ => .mayPresume

def cdeAllPart1Docs : List CdeScheduledDoc :=
  [ .p1_01_lloydsRegister, .p1_02_lloydsDailyShippingIndex, .p1_03_lloydsLoadingList,
    .p1_04_lloydsWeeklyCasualtyReports, .p1_05_manchesterShipCanalDeliveryCert,
    .p1_06_britishShipOfficialAndWirelessLog, .p1_07_shipRegistrySafetyLoadLineSurveyCerts,
    .p1_08_merchantShipping1923CertsAB, .p1_09_marineInsurancePolicyReceiptCertCoverNote,
    .p1_10_countryCraftLossCertCircular1938, .p1_11_shipMasterNotarialProtest,
    .p1_12_shipOrAircraftRadioTelegraphLicence, .p1_13_aircraftRegistrationCert,
    .p1_14_aircraftAirworthinessCert, .p1_15_aircraftPersonnelCompetencyLicences,
    .p1_16_groundEngineerLicence, .p1_17_consularGoodsOriginInvoiceCerts,
    .p1_18_certificateOfOriginIssuedNotMerelyAttested, .p1_19_customsDutyPaymentReceipt,
    .p1_20_portDockRailwayChargesSchedule, .p1_21_chamberTonnageAndFeesSchedule,
    .p1_23_registrarCertifiedMemoOrArticles, .p1_24_billOfExchangeDishonourNotarialProtest ]

def cdeAllPart2Docs : List CdeScheduledDoc :=
  [ .p2_01_cargoCoalHatchSurveyReport, .p2_02_foreignShipOfficialAndWirelessLog,
    .p2_03_dockOrPortWarehouseCertChallanWarrant, .p2_04_portShippingDateArrivalBerthCert,
    .p2_05_portExportApplication, .p2_06_conferenceOrSwornOrChamberWeightCert,
    .p2_07_portVesselMovementReports, .p2_08_groundEngineerFlightSafetyCert,
    .p2_09_aircraftAndJourneyLogBooks, .p2_10_publicTransportAircraftPassengerOrGoodsManifest,
    .p2_11_steamshipOrAirPassengerTicket, .p2_12_airConsignmentNoteAndBaggageCheck,
    .p2_13_aircraftLoadSheet, .p2_14_recognizedWarehouseStorageWarrant,
    .p2_15_portWarehouseRailwaySteamshipAcknowledgment, .p2_16_customsOrExcisePassPermitCert,
    .p2_17_chamberForceMajeureCert, .p2_18_railwayOrSteamshipConsignorReceipt,
    .p2_19_postsAndTelegraphsReceipt, .p2_20_chamberQualityWeightValuationYarnAward,
    .p2_21_registrarCertifiedBalanceSheetPLAuditReport ]

/-- Slot status for Schedule Part I numbering (slots 1–24, with Item 22 omitted by Order
No. 4 of 1949). -/
inductive CdePart1SlotStatus where
  | operative
  | omitted1949
  | outOfRange
  deriving DecidableEq, Repr

def cdePart1SlotStatus (itemNo : Nat) : CdePart1SlotStatus :=
  if itemNo = 22 then .omitted1949
  else if 1 ≤ itemNo ∧ itemNo ≤ 24 then .operative
  else .outOfRange

/-- Schedule Part I Item 18 + `s. 4`: a certificate of origin attracts the mandatory
`SHALL presume` rule only when **issued (not merely attested)** by a Government-recognised
Chamber of Commerce (`s. 4`) or by a Pakistan/British Consular Officer or Trade
Commissioner/Agent. -/
def cdePart1Item18Qualifies (issuedByAuthority merelyAttested
    govtRecognisedChamberOrConsularOrTrade : Bool) : Bool :=
  issuedByAuthority && !merelyAttested && govtRecognisedChamberOrConsularOrTrade

/-- **Exhaustive Schedule partition theorem (`s. 3(a)` vs. `s. 3(b)`):** EVERY one of the
44 operative scheduled commercial document classes belongs to **strictly one** of Part I
(`SHALL presume`) or Part II (`MAY presume`), matching `cdePresumptionForce` identically. -/
theorem cde_exhaustive_partition (d : CdeScheduledDoc) :
    (cdeAllPart1Docs.elem d = true ∧ cdeAllPart2Docs.elem d = false ∧
      cdePresumptionForce d = .shallPresume) ∨
    (cdeAllPart1Docs.elem d = false ∧ cdeAllPart2Docs.elem d = true ∧
      cdePresumptionForce d = .mayPresume) := by
  cases d <;> decide +kernel

/-- **Commercial Documents Evidence Act Schedule counts, partition & Part I vs. Part II
contrasts:** verifies exact counts (`23` Part I `SHALL presume` with slot 22 omitted + `21`
Part II `MAY presume` = `44` total), universal Part I / Part II presumption classification,
the Item 18 `"issued, not merely attested"` guard, and four sharpest Part I vs. Part II
contrasts (British vs. foreign ship logs; Company Memo/Articles vs. Balance Sheet/P&L;
Ground Engineer's Licence vs. Flight Safety Certificate; Customs duty receipt vs. Customs
pass/permit). -/
theorem cde_schedule_counts_and_part_contrasts :
    cdeAllPart1Docs.length = 23 ∧
    cdeAllPart2Docs.length = 21 ∧
    cdeAllPart1Docs.length + cdeAllPart2Docs.length = 44 ∧
    cdePart1SlotStatus 21 = .operative ∧
    cdePart1SlotStatus 22 = .omitted1949 ∧
    cdePart1SlotStatus 23 = .operative ∧
    cdePart1SlotStatus 25 = .outOfRange ∧
    cdeAllPart1Docs.all (fun d => cdePresumptionForce d == .shallPresume) = true ∧
    cdeAllPart2Docs.all (fun d => cdePresumptionForce d == .mayPresume) = true ∧
    cdePresumptionForce .p1_06_britishShipOfficialAndWirelessLog = .shallPresume ∧
    cdePresumptionForce .p2_02_foreignShipOfficialAndWirelessLog = .mayPresume ∧
    cdePresumptionForce .p1_23_registrarCertifiedMemoOrArticles = .shallPresume ∧
    cdePresumptionForce .p2_21_registrarCertifiedBalanceSheetPLAuditReport = .mayPresume ∧
    cdePresumptionForce .p1_16_groundEngineerLicence = .shallPresume ∧
    cdePresumptionForce .p2_08_groundEngineerFlightSafetyCert = .mayPresume ∧
    cdePresumptionForce .p1_19_customsDutyPaymentReceipt = .shallPresume ∧
    cdePresumptionForce .p2_16_customsOrExcisePassPermitCert = .mayPresume ∧
    cdePart1Item18Qualifies true false true = true ∧
    cdePart1Item18Qualifies true true true = false ∧
    cdePart1Item18Qualifies true false false = false := by
  decide +kernel

/-! ## 12. Wireless Telegraphy Act, 1933 (Act No. XVII of 1933)

**Primary-source discoveries:**
* **NO imprisonment and NO wireless-transmitter aggravation (`s. 6(1A)`) in Pakistan's Act!**
  Unlike post-1949 Indian amendments, Pakistan's official text keeps `s. 6(1)` strictly
  **fine-only**: **Rs. 100** max for a first offence, **Rs. 250** max for a second or
  subsequent offence (and `s. 10(3)` rule-breach fine **Rs. 100** max).
* **Printed footnote typo on p. 2:** footnote `6` attributes `"television broadcast receiving
  satellite antenna"` in `s. 2(2)` to `"Act VII of 1940, s. 3"`, whereas footnote `6` on p. 3
  gives the actual statute: `"Act No. VII of 1990, s. 3"`.
* **Daylight-only search warrant (`s. 7(1)`):** restricted to `"at any time between sunrise
  and sunset"` and issuable only by a First Class Magistrate or a Second Class Magistrate
  specially empowered by the Federal Government. -/

def wtaApparatusDefText : StatutoryText :=
  { act := "Wireless Telegraphy Act, 1933 (XVII of 1933)"
    citation := "s. 2(2)"
    pdfFile := wtaPdf
    pdfPage := 2
    verbatim := "(2) “wireless telegraphy apparatus” means any apparatus, appliance, instrument or material used or capable of use in wireless communication, and includes video recording or reproducing apparatus television broadcast receiving satellite antenna and any article determined by rule made under section 10 to be wireless telegraphy apparatus, but does not include any such apparatus, appliance, instrument or material commonly used for other electrical purposes, unless it has been specially designed or adapted for wireless communication or forms part of some apparatus, appliance, instrument or material specially so designed or adapted, nor any article determined by rule made under section 10 not to be wireless telegraphy apparatus;" }

def wtaLicensingAndPenaltiesText : StatutoryText :=
  { act := "Wireless Telegraphy Act, 1933 (XVII of 1933)"
    citation := "ss. 3, 4, 5(1)–(2), 6(1)–(2)"
    pdfFile := wtaPdf
    pdfPage := 3
    verbatim := "3. Prohibition of possession of wireless telegraphy apparatus without license. Save as provided by section 4, no person shall possess wireless telegraphy apparatus except under and in accordance with a license issued under this Act. 4. Power of Federal Government to exempt persons from provisions of the Act.—The Federal Government may by rules made under this Act exempt any person or any class of persons from the provisions of this Act either generally or subject to prescribed conditions, or in respect of specified wireless telegraphy apparatus. 5. Licenses.—(1) The Director-General, Pakistan Post Office, or an officer authorized by him in this behalf, shall be the authority competent to issue licenses to possess wireless telegraphy apparatus under this Act, and may issue licenses in such manner, on such conditions and subject to such payments as may be prescribed : Provided that where, by an agreement with the Pakistan Television Corporation Limited, the Federal Government appoints the Corporation to be its agent in the matter of issuing licenses to possess television receiving apparatus, broadcast receiving satellite antenna and video recording or reproducing apparatus the authority competent to issue licenses to possess such apparatus shall be the Chairman of that Corporation or a person authorized by him in this behalf, who may issue licenses in such manner, on such conditions and subject to such payments as may be prescribed. (2) Notwithstanding anything contained in section 4 of the Telegraph Act, 1885 (XIII of 1885), no licence under that Act shall be necessary for the possession of a television receiving apparatus or television broadcast receiving satellite antenna for possessing which a licence issued under this Act is for the time being in force. 6. Offence and penalty.—(1) Whoever possesses any wireless telegraphy apparatus in contravention of the provisions of section 3 shall be punished, in the case of the first offence, with fine which may extend to one hundred rupees, and, in the case of a second or subsequent offence, with fine which may extend to two hundred and fifty rupees. (2) For the purposes of this section a Court may presume that a person possesses wireless telegraphy apparatus if such apparatus is under his ostensible charge, or is located in any premises or place over which he has effective control." }

/-- Apparatus classes under `s. 2(2)`. -/
inductive WtaApparatusKind where
  | wirelessCommApparatus
  | videoRecordingOrReproducing
  | tvSatelliteAntenna
  | ruleIncludedArticle
  | commonElectricalUnadapted
  | commonElectricalSpeciallyAdapted
  | ruleExcludedArticle
  deriving DecidableEq, Repr

/-- Section 2(2): whether an article is `"wireless telegraphy apparatus"` (rule exclusions
override; unadapted common electrical articles are excluded). -/
def wtaIsApparatus : WtaApparatusKind → Bool
  | .wirelessCommApparatus            => true
  | .videoRecordingOrReproducing      => true
  | .tvSatelliteAntenna               => true
  | .ruleIncludedArticle              => true
  | .commonElectricalSpeciallyAdapted => true
  | .commonElectricalUnadapted        => false
  | .ruleExcludedArticle              => false

/-- Section 3 read with `s. 4`: possession is lawful if covered by a `s. 4` exemption OR
held under and in accordance with a valid licence under the Act. -/
def wtaPossessionLawful (exemptUnderS4 holdsCompliantLicence : Bool) : Bool :=
  exemptUnderS4 || holdsCompliantLicence

/-- Section 5(1) & proviso: the two possible licensing authorities. -/
inductive WtaLicensingAuthority where
  | dgPakistanPostOfficeOrAuth
  | ptvChairmanOrAuth
  deriving DecidableEq, Repr

/-- Section 5(1) & proviso: competent licensing authority. The default authority is the
Director-General, Pakistan Post Office (or an officer authorized by him). The proviso moves
licensing to the Chairman of the Pakistan Television Corporation (or a person authorized by
him) only for the three classes it names — `television receiving apparatus`, `broadcast
receiving satellite antenna` and `video recording or reproducing apparatus`
(`isTvReceiverSatAntennaOrVcr`) — and only where the Federal Government has, by agreement,
appointed the Corporation its agent for issuing such licences. -/
def wtaCompetentLicensingAuthority (isTvReceiverSatAntennaOrVcr ptvAgencyAgreementInForce : Bool) :
    WtaLicensingAuthority :=
  if isTvReceiverSatAntennaOrVcr && ptvAgencyAgreementInForce then .ptvChairmanOrAuth
  else .dgPakistanPostOfficeOrAuth

/-- Section 5(2) read with `s. 11`: only a licensed TV receiving apparatus or TV broadcast
receiving satellite antenna is carved out from requiring a Telegraph Act, 1885 `s. 4` licence
(note: VCRs are listed in the `s. 5(1)` proviso, NOT in `s. 5(2)`!). -/
def wtaExemptFromTelegraphAct1885S4 (isTvReceiverOrTvSatAntenna wtaLicenceInForce : Bool) : Bool :=
  isTvReceiverOrTvSatAntenna && wtaLicenceInForce

/-- Section 6(1): **first offence** — fine only, `≤ Rs. 100`. -/
def wtaFirstOffenceBand : SentenceBand :=
  { termUnit  := .days
    minTerm   := 0
    maxTerm   := 0
    minFineRs := 0
    maxFineRs := some 100
    reqKind   := .eitherDescription
    mode      := .fineOnly }

/-- Section 6(1): **second or subsequent offence** — fine only, `≤ Rs. 250`. -/
def wtaRepeatOffenceBand : SentenceBand :=
  { termUnit  := .days
    minTerm   := 0
    maxTerm   := 0
    minFineRs := 0
    maxFineRs := some 250
    reqKind   := .eitherDescription
    mode      := .fineOnly }

/-- Section 6(2): permissive presumption of possession arises if the apparatus is under the
person's ostensible charge OR located in premises/place over which he has effective control. -/
def wtaMayPresumePossession (underOstensibleCharge inPremisesUnderEffectiveControl : Bool) : Bool :=
  underOstensibleCharge || inPremisesUnderEffectiveControl

def wtaConfiscationSearchOwnerText : StatutoryText :=
  { act := "Wireless Telegraphy Act, 1933 (XVII of 1933)"
    citation := "ss. 6(3), 7(1)–(2), 8"
    pdfFile := wtaPdf
    pdfPage := 4
    verbatim := "(3) If in the trial of an offence under this section the accused is convicted the Court shall decide whether any apparatus in respect of which an offence has been committed should be confiscated, and, if it so decides, may order confiscation accordingly. 7. Power of search.—(1) * * * A Magistrate of the first class or a Magistrate of the second class specially empowered by the Federal Government in this behalf, may issue a warrant for the search, at any time between sunrise and sunset, of any building, vessel or place in which he has reason to believe that any wireless telegraphy apparatus, in respect of which an offence punishable under section 6 has been committed, is kept or concealed. (2) The officer to whom the search warrant under sub-section (1) is addressed may enter into any building, vessel or place mentioned in the warrant and seize any wireless telegraphy apparatus in respect of which he had reason to believe an offence under section 6 has been committed. 8. Apparatus confiscated or having no owner to be property of Federal Government. All wireless telegraphy apparatus confiscated under the provisions of sub-section (3) of section 6, and all wireless telegraphy apparatus having no ostensible owner shall be the property of the Federal Government." }

/-- Section 6(3): confiscation may be ordered only upon conviction under `s. 6`. -/
def wtaConfiscationPermitted (convictedUnderS6 : Bool) : Bool := convictedUnderS6

/-- Section 8: apparatus vests in the Federal Government if confiscated under `s. 6(3)` OR
if it has no ostensible owner. -/
def wtaVestsInFedGovt (confiscatedUnderS6Sub3 hasNoOstensibleOwner : Bool) : Bool :=
  confiscatedUnderS6Sub3 || hasNoOstensibleOwner

/-- Magistrate classes for `s. 7(1)` search-warrant issuance (note: `s. 7(1)` defines the
magisterial warrant floor — First Class Magistrate or specially empowered Second Class
Magistrate — and does not derogate from superior judicial powers). -/
inductive WtaMagistrateClass where
  | firstClass
  | secondClassSpeciallyEmpowered
  | secondClassOrdinary
  | thirdClass
  deriving DecidableEq, Repr

/-- Section 7(1): search warrant issuance requires (1) First Class Magistrate OR specially
empowered Second Class Magistrate, (2) reason to believe `s. 6`-offence apparatus is kept
or concealed there, AND (3) execution restricted to **between sunrise and sunset**. -/
def wtaSearchWarrantLawful (mag : WtaMagistrateClass) (reasonToBelieveS6Apparatus
    betweenSunriseAndSunset : Bool) : Bool :=
  (match mag with
   | .firstClass                    => true
   | .secondClassSpeciallyEmpowered => true
   | .secondClassOrdinary           => false
   | .thirdClass                    => false) &&
    reasonToBelieveS6Apparatus && betweenSunriseAndSunset

def wtaRulePenaltyAndSavingText : StatutoryText :=
  { act := "Wireless Telegraphy Act, 1933 (XVII of 1933)"
    citation := "ss. 10(3), 11"
    pdfFile := wtaPdf
    pdfPage := 5
    verbatim := "(3) In making a rule under this section the Federal Government may direct that a breach of it shall be punishable with fine which may extend to one hundred rupees. 11. Saving of Telegraph Act, 1885.—Nothing in this Act contained shall authorise the doing of anything prohibited under the Telegraph Act, 1885, and except as provided in sub-section (2) of section 5, no license issued under this Act shall authorise any person to do anything for the doing of which a license or permission under the Telegraph Act, 1885, is necessary." }

/-- Section 10(3): maximum penalty assignable to a rule breach — fine only, `≤ Rs. 100`. -/
def wtaRuleBreachBand : SentenceBand :=
  { termUnit  := .days
    minTerm   := 0
    maxTerm   := 0
    minFineRs := 0
    maxFineRs := some 100
    reqKind   := .eitherDescription
    mode      := .fineOnly }

/-- **Universal Wireless Telegraphy penalty & search-warrant invariants:**
(1) `ss. 6(1)` and `10(3)` are strictly **fine-only** (no positive imprisonment term is ever
admitted, and Pakistan's Act contains no wireless-transmitter imprisonment aggravation);
(2) every fine lawful for a first offence (`≤ Rs. 100`) is also lawful for a repeat offence
(`≤ Rs. 250`), with Rs. 101–250 exclusive to repeat offences;
(3) a `s. 7(1)` search warrant is NEVER lawful outside the sunrise-to-sunset daylight window. -/
theorem wta_fine_only_escalation_and_daylight_universal (t f : Nat) (k : ImprisonmentKind)
    (m : WtaMagistrateClass) (r : Bool) :
    (0 < t →
      sentenceWithinBand wtaFirstOffenceBand t k f = false ∧
      sentenceWithinBand wtaRepeatOffenceBand t k f = false ∧
      sentenceWithinBand wtaRuleBreachBand t k f = false) ∧
    (sentenceWithinBand wtaFirstOffenceBand 0 k f = true →
      sentenceWithinBand wtaRepeatOffenceBand 0 k f = true) ∧
    wtaSearchWarrantLawful m r false = false := by
  refine ⟨?_, ?_, ?_⟩
  · intro ht
    have ht0 : ¬ (t = 0) := fun h => Nat.lt_irrefl 0 (h ▸ ht)
    refine ⟨?_, ?_, ?_⟩ <;> (dsimp only [sentenceWithinBand]; rw [decide_eq_false ht0]; rfl)
  · intro hf
    dsimp only [sentenceWithinBand, wtaFirstOffenceBand, wtaRepeatOffenceBand,
      fineWithinBand] at hf ⊢
    have hpos : 0 < f := of_decide_eq_true (z_and_left (z_and_left (z_and_right hf)))
    have h100 : f ≤ 100 := of_decide_eq_true (z_and_right (z_and_right hf))
    have h250 : f ≤ 250 := Nat.le_trans h100 (by decide +kernel : 100 ≤ 250)
    rw [decide_eq_true hpos, decide_eq_true (Nat.zero_le f), decide_eq_true h250]; rfl
  · dsimp only [wtaSearchWarrantLawful]; exact z_and_false_right _

/-- **Wireless Telegraphy apparatus scope, PTV/Post Office licensing split, fine-only
penalties (Rs. 100 / Rs. 250 / Rs. 100), daylight search warrant & Federal title:** -/
theorem wta_licensing_penalties_search_and_confiscation :
    wtaIsApparatus .videoRecordingOrReproducing = true ∧
    wtaIsApparatus .tvSatelliteAntenna = true ∧
    wtaIsApparatus .commonElectricalUnadapted = false ∧
    wtaIsApparatus .commonElectricalSpeciallyAdapted = true ∧
    wtaPossessionLawful false false = false ∧
    wtaPossessionLawful true false = true ∧
    wtaCompetentLicensingAuthority true true = .ptvChairmanOrAuth ∧
    wtaCompetentLicensingAuthority true false = .dgPakistanPostOfficeOrAuth ∧
    wtaCompetentLicensingAuthority false true = .dgPakistanPostOfficeOrAuth ∧
    wtaExemptFromTelegraphAct1885S4 true true = true ∧
    wtaExemptFromTelegraphAct1885S4 false true = false ∧
    sentenceWithinBand wtaFirstOffenceBand 0 .simple 100 = true ∧
    sentenceWithinBand wtaFirstOffenceBand 0 .simple 101 = false ∧
    sentenceWithinBand wtaFirstOffenceBand 1 .simple 50 = false ∧
    sentenceWithinBand wtaRepeatOffenceBand 0 .simple 250 = true ∧
    sentenceWithinBand wtaRepeatOffenceBand 0 .simple 251 = false ∧
    sentenceWithinBand wtaRepeatOffenceBand 1 .rigorous 250 = false ∧
    sentenceWithinBand wtaRuleBreachBand 0 .simple 100 = true ∧
    sentenceWithinBand wtaRuleBreachBand 0 .simple 101 = false ∧
    wtaMayPresumePossession false true = true ∧
    wtaMayPresumePossession false false = false ∧
    wtaConfiscationPermitted false = false ∧
    wtaVestsInFedGovt false true = true ∧
    wtaSearchWarrantLawful .firstClass true true = true ∧
    wtaSearchWarrantLawful .secondClassSpeciallyEmpowered true true = true ∧
    wtaSearchWarrantLawful .secondClassOrdinary true true = false ∧
    wtaSearchWarrantLawful .thirdClass true true = false ∧
    wtaSearchWarrantLawful .firstClass true false = false ∧
    wtaSearchWarrantLawful .firstClass false true = false := by
  decide +kernel

end Statutes.EducationCultureMediaAndEvidence
