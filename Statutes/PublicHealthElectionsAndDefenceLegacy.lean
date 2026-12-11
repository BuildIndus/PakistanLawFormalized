import Statutes.Source

open Statutes

/-!
# Electoral, Defence-Auxiliary, Wartime, and Public-Health Legacy Statutes

Formalizes exact statutory election-expense, petition, recrimination, disqualification, seat-
allocation, delimitation, and Commission-quorum clocks and arithmetic; military manoeuvre, field-
firing, artillery-practice, classification-range danger-zone, and compensation-commission rules;
territorial-force and civil-pioneer enrolment, age, service, post-cessation trial, summary-
punishment, pay-deduction, and Hadd-carve-out limits; naval-armament licensing, seizure,
forfeiture, appeal, and continuing daily fine regimes; enemy-agent special-judge qualification,
mandatory death penalty, mandatory High Court review, 10-day copy-return, and ouster rules;
war-injury relief-scheme exclusivity, tort/Workmen's-Compensation immunity, 1-month limitation
saving, and penal bands; and vaccination, leprosy-asylum, and public-health-emergency age,
quarantine, inspection, cost-conservation, and penalty regimes across **12 federal electoral,
defence-auxiliary, and public-health statutes**, each verified directly against its official
primary-source PDF in `src-data/pdfs/`:

1. **National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)**
   *(note: Act No. XVIII of 1976 — historical statute repealed for ROPA elections by Representation
   of the People Act, 1976 (LXXXV of 1976) s. 109, and ROPA 1976 itself repealed by Elections Act,
   2017 (XXXIII of 2017) s. 241)* — s. 3(2)–(3) 3-member Commission quorum & Commissioner tie-
   breaker; s. 9(3)–(5) election-expense ceilings (`≤ Rs. 35,000` NA / `≤ Rs. 25,000` PA), 14-day
   authorized-payer statement clock, and `≥ Rs. 25` bill/receipt vouching; s. 10(1) 45-day expense
   return clock; s. 11(1) 1-year return-inspection window; ss. 12(2), 13(2), 16(1), 17(2) 45-day
   election-petition clock, registered-post mailbox rule, Rs. 1,000 cost security, summary
   dismissal gate, and SC/HC Judge Tribunal qualification; s. 26(1) 14-day recrimination notice +
   security; s. 32(2) 5-year record retention; s. 37(2)–(3) 6-month costs-out-of-security clock;
   ss. 41–44 corrupt practice (`≤ 2 yr` / `≤ Rs. 5,000`, cognizable), illegal practice (fine-only
   `≤ Rs. 2,000`), and Government-servant assistance (`≤ 2 yr` / `≤ Rs. 2,000`); ss. 48–49
   disqualification thresholds (`≥ 2 yr` sentence -> 5-yr bar; dismissal -> 5-yr bar; inherited
   contract 6-month grace; managing agent / manager / secretary / remunerated office in a company
   with `≥ 25%` Government share; `≤ 5 yr` Commissioner order); s. 53 two-limb court bar (actions
   taken in good faith, and any decision of the Commission or the Commissioner) (subject to
   Constitution Art. 199).
   *Primary-source anomalies:* (i) s. 13(2) p. 7 prints `"An electron petition"`; (ii) s. 16(1) p. 8
   prints `"compiled with"`; (iii) s. 48(c) p. 15 duplicates clause `(iii)` as `"iii-"` after the
   Explanation instead of `(iv)`; (iv) s. 38(2) lists `"personation"` as a corrupt practice without
   defining it anywhere in Chapter VI; (v) s. 34(1) covers only `"a sole survivor of several
   petitioners"`, omitting a sole petitioner.
2. **Delimitation of Constituencies Act, 1974 (XXXIV of 1974)** *(last amended 2016-06-10;
   historical statute subsequently repealed by Elections Act, 2017 (XXXIII of 2017) s. 241)* —
   ss. 4(2)–(3) & 5(1)–(2) post-2012 5-member Commission & delegation voting (4-member majority vs.
   2–2 referral; 3-member mandatory unanimity); s. 7(1) & s. 8(1)–(3) exact National Assembly seat
   table (`272` general + `60` women = `332`, plus `10` non-Muslims = `342` grand total); s. 8(4)–
   (5) exact Provincial Assembly seat table (`577` general + `128` women + `23` non-Muslims = `728`
   total across Baluchistan 65, KP 124, Punjab 371, Sindh 168); s. 10(2) 15-day representation
   clock (shortened from 30 days by Act III of 1989 s. 6); ss. 10A & 11 suo motu modification and
   bar of court jurisdiction (subject to Constitution Art. 199).
   *Primary-source anomalies:* (i) s. 3A p. 3 prints `"Delimitaion"`, `"constituences"`, and
   `"territoral"`; (ii) s. 7(2) p. 4 prints `"sub-section (I)"`; (iii) s. 10A p. 6 cites
   `"sub-section (3)"` without naming `"section 10"`; (iv) s. 12 (added 2016) is absent from
   `CONTENTS` on p. 1 while omitted `THE SCHEDULE` remains listed.
3. **Manoeuvres, Field Firing and Artillery Practice Act, 1938 (V of 1938)** — s. 2(1)–(3)
   `≤ 3`-month manoeuvre duration, **6-week (`42`-day)** advance Gazette notice (amended 1956 from
   3 months), and 1-month / 1-week repeat publications; s. 3(1)–(2) water non-curtailment proviso
   and protected-place exclusions; s. 6(3)–(7) 15-day compensation appeal clock, 4-member appellate
   commission with the Collector-chairman's casting vote (only when he is present), finality/
   civil-court bar (Art. 199 note), and zero
   fee; s. 7 manoeuvres obstruction/trespass (fine-only `≤ Rs. 1,000`); s. 9(3)–(4) field-firing
   **6-week (`42`-day)** advance Gazette notice (amended 1956 from 2 months), 1-week repeat,
   beat-of-drum verification by 1 headman + 2 literate inhabitants, and 7-day / 2-day drum notice;
   s. 10(1) danger-zone override & women-occupied dwelling warning + 2 respectable inhabitants;
   ss. 10A & 11 classification-range danger zone & mandatory pre-removal compensation disbursement;
   s. 12(1) fine-only `≤ Rs. 1,000` & s. 12(2) classification-range contravention (`≤ 3 mo` /
   `≤ Rs. 5,000` / both, plus removal expenses).
   *Primary-source anomalies:* (i) s. 9 heading (pp. 1, 5) retains obsolete `"Provincial Government"`
   despite FAO 1975 substituting `"Federal Government"` in the body, AND both ss. 9 & 10 headings
   misprint `"filed firing"` for `"field firing"`; (ii) s. 12(2) p. 7 prints duplicate `"(2) (2)"`;
   (iii) s. 9(3) p. 5 prints `"if the notice"` for `"of the notice"`.
4. **Pakistan Territorial Force Act, 1950 (L of 1950)** — s. 6(1) male citizen/domiciled enrolment
   for `≤ 6` years; s. 10 discharge on expiry blocked while engaged in military service; s. 11(2)
   non-university military-service liability; s. 12 Federal order gate for service outside Pakistan;
   s. 13(1)–(3) Pakistan Army Act, 1952 application, university-corps training proviso, and s. 13(3)
   proviso post-cessation rules (military custody only if custody began before cessation; custody,
   trial, or punishment after **2 months** only if trial already commenced — the 2-month trial bar
   does NOT require pre-cessation custody); s. 14 non-university JCO/NCO/man summary/court fine
   `≤ Rs. 50` (no court inferior to a Magistrate of the 1st Class; superior courts competent);
   s. 19 local-tax exemption on authorized conveyances.
   *Primary-source anomalies:* (i) s. 19 p. 6 cites `"regulations made under section 16"` whereas
   s. 16 is Federal Govt **rules** and **s. 17** is Chief of the Army Staff **regulations**;
   (ii) s. 13 heading retains `"Application of Act VIII of 1911"` while the 1965-amended body cites
   `"Pakistan Army Act, 1952 (XXXIX of 1952)"`; (iii) s. 10 p. 3 prints `"expiation"` for
   `"expiration"` and s. 11(1) p. 4 prints `"crops or unit"` for `"corps or unit"`.
5. **Civil Pioneer Force Ordinance, 1965 (XXVII of 1965)** — s. 7(1) citizen enrolment age `≥ 18`
   with Armed Forces / Civil Armed Forces / Ansars (unless allowed) and Essential Services 1952
   exclusions; s. 8 proviso non-gazetted inter-part transfer consent shield; s. 10(1) discharge at
   expiry or age `≥ 50`; s. 11 major offences (**conjunctive** `≤ 7 yr` AND `≤ Rs. 500`); s. 12
   minor offences (`≤ 1 yr` OR `≤ Rs. 500` OR both) with 1983 Hadd Order 1979 carve-out for
   clause `(a)` intoxication; ss. 14–16 summary-disposal ceilings (`≤ 7 d` confinement, `≤ 30 d`
   drill, `≤ 1 mo` pay forfeiture; Controller-only NGO reduction); s. 18(2), (6) 3-member Summary
   Court & 30-day appeal clock; s. 19 proviso `≤ 1/2` monthly pay-deduction cap on clauses `(d)–(f)`.
   *Primary-source anomalies:* PDF is stamped `"UNDER PROOF READING"` on every page; s. 2(i) prints
   `"gazetted afficer"`, s. 11(b) `"supress"`, s. 17 `"ineffciency"`, s. 20(c) `"forfeitue"`,
   s. 24 `"may be provided"` for `"may be proved"`, and s. 26 omits `(1)` before sub-section (2).
6. **Naval Armament Act, 1923 (VII of 1923)** *(note exact singular title `"Naval Armament Act"`
   and critical primary-source verification: Act II of 1937 substituted the **25 March 1936 London
   Naval Treaty** for the 1922 Washington Treaty and **REPEALED THE SCHEDULE** (s. 6), so no
   tonnage/calibre schedule survives in the Pakistan Code PDF)* — s. 4(1) Treaty-necessity cap on
   licence refusal/conditions; s. 5(1)–(3) `≤ 2 yr` / `≤ Rs. 1,000` / both, director/manager
   knowledge+consent defence, CrPC ss. 517/518/520 confiscation bar; s. 7(3) 30-day seizure-to-
   release/forfeiture clock; s. 8(4)–(5) forfeiture provisos (no innocent-interest relief if built
   as warship; mandatory restoration before release) & 3-month High Court appeal clock; s. 10
   conclusive Federal Govt determination (Art. 199 note); s. 11(1)–(2) fine `≤ Rs. 1,000` for
   sailing after seizure + continuing fine `≤ Rs. 100/day` and return expenses when taking seizing
   officer to sea; s. 13 trial by no court inferior to a 1st Class Magistrate + Federal Govt
   complaint gate.
   *Primary-source anomalies:* p. 2 prints `"ACT No. VII or 1923"` (`"or"` for `"of"`), s. 4(3) p. 3
   prints `"to tile Federal Government"`, and p. 5 fn. 2 conflates `"Order, 1949 (P. O. No. 1 of 1961)"`.
7. **Enemy Agents Ordinance, 1943 (I of 1943)** — s. 1(2) extra-territorial scope; s. 2(b) enemy
   agent excludes enemy armed-force members; s. 3 **mandatory death only** (not life/10 years);
   s. 4(1) retrospective post-2-September-1939 cutoff; s. 5(1) Special Judge `≥ 2`-year Sessions /
   Assistant Sessions Judge qualification; s. 9(1) mandatory High Court Judge review for **death**
   or **transportation for life** (construed as imprisonment for life under PPC s. 53A / Law
   Reforms Ord. 1972) or certified special difficulty; s. 11(1) Govt-approved pleader list; s. 13(2)
   absent accused deemed not to plead guilty (a deemed plea, so the trial proceeds — not an
   acquittal); s. 14 sweeping ouster incl. CrPC s. 491 (subject to Constitution
   Art. 199); ss. 14A(3) & 16 **10-day** copy-return clock and unauthorized disclosure penalty
   (`≤ 2 yr` / **uncapped fine** under GCA s. 25 + PPC s. 63 / both).
   *Primary-source anomalies:* s. 9(1) p. 4 prints `"Jugdes of a High Court"`, retains pre-1972
   `"transportation for life"`, and s. 14A(2) p. 6 prints `"which is was obtained"`.
8. **War Injuries Ordinance, 1941 (VII of 1941)** — s. 2(4), (6), (7) gainfully occupied person,
   war injury, and war service injury (requiring authorized CD officer report); s. 3(2) mutual
   exclusivity of temporary allowance vs. permanent disablement/death payment; s. 4(1) employer /
   tort / Workmen's Compensation 1923 immunity bar (any person for war injury; employer / CD
   responsible person / fellow volunteer for war service injury); s. 4(2) **1-month** post-
   rejection-certificate limitation-saving bridge; s. 5(2) earnings-info penalty (`fineOnly ≤ Rs. 300`);
   s. 5A(2) hospital-order default (`fineOnly ≤ Rs. 1,000`); s. 6 false statement (**imprisonment-
   only** `≤ 3 mo`, no fine option); s. 7 voidness of assignments/charges and insolvency shield.
   *Primary-source anomalies:* s. 3(4) p. 4 prints `"may by specified"` and s. 5(1) p. 5 leaves an
   unclosed bracket `[Federal Government`.
9. **Vaccination Act, 1880 (XIII of 1880)** *(historical/repealed in West Pakistan by W.P. Ord.
   XXVII of 1958 s. 16(a))* — s. 3 **6-week (`42`-day)** municipal extension objection clock; s. 6
   inoculation prohibition & **40-day** inoculated-person entry quarantine (unless certified); s. 9
   age `≥ 6` months + `≥ 1`-month vaccination-season residence + sex-differentiated ceiling
   (boys `< 14 yr`, girls `< 8 yr`); s. 14 3-failure insusceptibility certificate; s. 15 2nd proviso
   `≤ Re. 1` animal-lymph fee cap; s. 22 three-tier **simple-imprisonment-only** / fine-only bands
   (`s. 22(a)` inoculation: `≤ 3 mo` simple / `≤ Rs. 200`; `s. 22(b)–(c)` 1st order/rule breach:
   fine-only `≤ Rs. 50`; `s. 22(d)` repeat order breach: `≤ 6 mo` simple / `≤ Rs. 1,000`).
   *Primary-source anomalies:* s. 17 p. 6 prints `"Suprintendent"`, s. 18 marginal heading p. 7
   retains `"non-official Natives"` despite `"citizens of Pakistan"` in the body, s. 21(l) p. 8
   prints `(1)`, and s. 1 still names `"the district of Sylhet"`.
10. **West Pakistan Vaccination Ordinance, 1958 (W.P. Ord. XXVII of 1958)** *(s. 16(a) repeals the
    Vaccination Act, 1880 in unqualified terms; the Ordinance's own extent under s. 1(2), as
    substituted by W.P. Ord. XVI of 1969 s. 2(2), is the Province of West Pakistan except the Tribal
    Areas)* — s. 2(a) gender-neutral child
    `< 16` years; s. 4(1) infant window `[6, 12)` months (no 1-month residence prerequisite); s. 9
    3-failure insusceptibility; s. 9-A 6-month adult catch-up window; s. 9-B(1) 3-year periodic
    re-vaccination within **60 days** of expiry; s. 11 strict zero-fee rule; ss. 13(2) & 14 uniform
    `≤ 3 mo` **simple-imprisonment-only** / `≤ Rs. 100` / both; plus **cross-statute comparison
    theorem vs. Vaccination Act, 1880** proving the first-vs.-repeat penalty inversion, gender-
    asymmetry abolition, shared 3-failure insusceptibility, and inoculation-prohibition gap.
    *Primary-source anomalies:* (i) **double negative in s. 2(f) p. 2**, as printed in the official
    Pakistan Code PDF in the text substituted by W.P. Ord. XVI of 1969 s. 3(iii): `"by having not
    been successfully vaccinated"`, which read literally inverts the vaccinated-child exemption; (ii) s. 13
    heading retains `"sub-Divisional Magistrate"` while the 1969 body specifies `"Magistrate of
    the first class"`; (iii) ss. 4, 5, 10 lack headings in `CONTENTS` and body.
11. **Lepers Act, 1898 (III of 1898)** — s. 5 Board composition (`≥ 3` members, `≥ 1` Government
    Medical Officer); ss. 7–8 Form A release / Form B + pauper-leper Form C asylum detention
    (displaced by friend/relative written undertaking & optional bond); s. 9(1)–(3) prohibited
    trades/acts with explicit **railway-carriage carve-out** (`s. 9(1)(c)`), mandatory Form B
    prosecution precondition, and fine-only `≤ Rs. 20`; s. 10 repeat s. 9 departure bond / Form D
    detention restricted strictly to **Magistrate of the first class**; s. 11 knowing employment in
    prohibited trade (Form B precondition, fine-only `≤ Rs. 50`); ss. 13–14 Board quarterly
    (`≤ 3`-month) inspection & Form E discharge by `≥ 2` members including Medical Officer; s. 15
    final appeal (Art. 199 note) expressly excluding **pauper lepers**.
    *Primary-source anomalies:* (i) `CONTENTS` p. 1 omits `Form E` (printed on p. 8); (ii) s. 8(1)
    2nd proviso p. 4 cites CrPC as `"(X of 1898)"` instead of `"(V of 1898)"`; (iii) s. 19 fn. 4
    p. 6 misprints `"Ord. no. 27 of 1985"` for `"1981"`; (iv) Schedule Forms retain `"189."` and
    Form C prints `"WARRANT 0F DETENTION"`.
12. **Public Health (Emergency Provisions) Ordinance, 1944 (XXI of 1944)** — s. 2(a) appropriate-
    Government split (Federal for cantonments & major ports; Provincial for all other local
    authorities); s. 2(c) section-scoped extension of `"local authority"` to water-supply bodies
    ONLY for ss. 2, 7, 8, 9, 10, 14; ss. 3(3) & 6 exact emergency cost-split conservation law
    (`localShare + govtDirected = total`, local-authority funds bear costs except as the appropriate
    Government directs payment from its revenues; contrast s. 5(2)(e), under which superintended-
    service costs simply continue to be paid from local-authority funds, and s. 4(2), under which
    additional-staff salaries fall on the local authority only if the appropriate Government so
    orders); s. 9(3)(b) non-disqualification of vacated members
    on reconstitution; s. 10 1st proviso dispensation with General Clauses Act, 1897 `s. 23` prior
    publication; s. 11(2) rule-breach ceiling (`≤ 3 mo` / **uncapped fine** under GCA s. 25 + PPC
    s. 63 / both); s. 12 exact 4-clause PPC public-servant deeming; ss. 13–14 good-faith indemnity
    and local-authority-law override.
    *Primary-source anomalies:* (i) s. 2(a) p. 2 prints orphan footnote `3[Federal Government]`
    (only footnotes 1–2 exist on p. 2); (ii) s. 4(1) p. 3 prints `"it if"` for `"if it"`; (iii)
    s. 7(2) p. 4 prints `"therefore"` for `"therefor"`.

Conventions. None of these 12 statutes prescribes whipping (so Abolition of the Punishment of
Whipping Act, 1996 s. 3 is not triggered). Uncapped fines (`maxFineRs = none`) carry General
Clauses Act, 1897 s. 25 + Pakistan Penal Code s. 63 non-excessiveness; an imprisonment-only band
records `maxFineRs = some 0`. The Limitation Act, 1908 ss. 4, 12, 15(2), 29(2) overlay helper is
applied ONLY to a suit, appeal or application before a **court** (here the Naval Armament Act
s. 8(5) High Court appeal); the non-court clocks (Reserved Seats ss. 12(2)/13(2) petition to the
Commissioner, Delimitation s. 10(2) representation to the Commission, Manoeuvres s. 6(3) notice to
the Revenue Officer, Civil Pioneer Force s. 18(6) appeal to the Provincial-appointed authority) are
strict and are NOT extended by s. 29(2). Month- and year-denominated clocks take trigger-anchored
unit indices (`ceilUnitIndex` for deadlines, completed units for waiting periods), not calendar
labels. Statutory ouster and
finality clauses are recorded as statutory bars without purporting to oust High Court constitutional
review under Constitution Art. 199. Every formalized rule sits immediately below its verbatim
`StatutoryText`. Every theorem is kernel-checked with **zero axioms**.
-/

namespace Statutes.PublicHealthElectionsAndDefenceLegacy

private def reservedSeats1976Pdf : String :=
  "pdfs/administrator5a9c96066664bf9644d063fc533acc48-e7241b1cc077.pdf"

private def delimitation1974Pdf : String :=
  "pdfs/administrator7958b24daa9f9348f35af1991d819398-310092f4f5b7.pdf"

private def manoeuvres1938Pdf : String :=
  "pdfs/administrator030cc282023223109516f8022bd6a802-b304f55cda16.pdf"

private def territorialForce1950Pdf : String :=
  "pdfs/administrator98f87f789657188919cf7c87e9c71524-db2f0cfbb1a0.pdf"

private def civilPioneer1965Pdf : String :=
  "pdfs/administrator1b5b9becb8d92cfaf75bd5000a05964c-a9239491d158.pdf"

private def navalArmament1923Pdf : String :=
  "pdfs/administrator0d00360b02f38387639f455f5ead73a3-4fe56c8a8a77.pdf"

private def enemyAgents1943Pdf : String :=
  "pdfs/administratorb5e816341da7c831ce5480cb5742636d-f7e6d8bd3c59.pdf"

private def warInjuries1941Pdf : String :=
  "pdfs/administrator3cbae595db7d5550014c8b399de42441-dfea6a6050a0.pdf"

private def vaccination1880Pdf : String :=
  "pdfs/administratorc4adcc448feb6542f54a1507ff2b6809-de91c370a7bc.pdf"

private def wpVaccination1958Pdf : String :=
  "pdfs/administratore449e0cbbdd41146b0ccbfb436f55adb-9f28e8c91d80.pdf"

private def lepers1898Pdf : String :=
  "pdfs/administrator3cdf079d6ed582481656a94465e64c12-878c11a9ccbe.pdf"

private def publicHealth1944Pdf : String :=
  "pdfs/administrator6279ee5af21b73b01b433d6b2121190d-620b408dc7ed.pdf"

/-! ## 0. Shared Zero-Axiom Primitives, Gregorian Date Guard, Limitation Overlay, and Sentencing Guards

Modelling infrastructure only; every statutory rule in Sections 1–12 sits immediately beneath its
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

private theorem z_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ b ih => exact Nat.le_trans ih (Nat.le_succ (a + b))

private theorem z_le_add_left (a b : Nat) : b ≤ a + b := by
  rw [Nat.add_comm]
  exact z_le_add_right b a

private theorem z_mul_le_mul_right {a b : Nat} (c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  induction c with
  | zero => rw [Nat.mul_zero, Nat.mul_zero]; exact Nat.le_refl 0
  | succ c ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    exact Nat.add_le_add ih h

/-- Inclusive chronological clock: `action` falls within `limit` units of `trigger` iff
`trigger ≤ action ≤ trigger + limit`. -/
def withinWindow (trigger action limit : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + limit)

/-- **Chronological lower bound:** an action strictly before its trigger is never timely. -/
theorem withinWindow_before_trigger {t a limit : Nat} (hlt : a < t) :
    withinWindow t a limit = false := by
  show (decide (t ≤ a) && decide (a ≤ t + limit)) = false
  rw [decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

/-- **Inclusive clock boundary:** `trigger + limit` is the last timely unit;
`trigger + limit + 1` is out of time. -/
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

/-- Mandatory minimum-gap / waiting-period gate: `"until the expiry of minGap"` or `"after the
lapse of minGap"` measured from `trigger` holds at `action` iff `trigger + minGap ≤ action`. -/
def atLeastAfter (trigger action minGap : Nat) : Bool :=
  decide (trigger + minGap ≤ action)

/-- **Minimum-gap boundary:** `trigger + minGap` satisfies the waiting period; one unit earlier
fails whenever `0 < minGap`. -/
theorem atLeastAfter_boundary (t g : Nat) (hg : 0 < g) :
    atLeastAfter t (t + g) g = true ∧ atLeastAfter t (t + g - 1) g = false := by
  have h1 : 1 ≤ t + g := Nat.le_trans hg (z_le_add_left t g)
  have hlt : t + g - 1 < t + g := by
    have heq : t + g - 1 + 1 = t + g := Statutes.z_sub_add_cancel h1
    rw [← heq]
    exact Nat.lt_succ_self (t + g - 1)
  exact ⟨decide_eq_true (Nat.le_refl (t + g)),
         decide_eq_false (Nat.not_le_of_gt hlt)⟩

/-- Half-open completed-age window `[minIncl, maxExcl)` (`"having attained minIncl and not
attained maxExcl"`). -/
def inHalfOpenAgeRange (age minIncl maxExcl : Nat) : Bool :=
  decide (minIncl ≤ age) && decide (age < maxExcl)

/-- **Half-open age-window boundary:** `minIncl` is included and `maxExcl` is excluded whenever
`minIncl < maxExcl`. -/
theorem inHalfOpenAgeRange_boundary {lo hi : Nat} (h : lo < hi) :
    inHalfOpenAgeRange lo lo hi = true ∧ inHalfOpenAgeRange hi lo hi = false := by
  refine ⟨z_and_intro (decide_eq_true (Nat.le_refl lo)) (decide_eq_true h), ?_⟩
  show (decide (lo ≤ hi) && decide (hi < hi)) = false
  rw [decide_eq_false (Nat.lt_irrefl hi), z_and_false_right]

/-- **Limitation Act, 1908 `ss. 4, 12, 15(2), 29(2)` special-law overlay (court proceedings only):**
Under Limitation Act, 1908 s. 29(2)(a), where a special or local law prescribes a different
period of limitation (`limit`) for a suit, appeal, or application, ss. 4, 9–18, and 22 apply
insofar as not expressly excluded by the special law (while s. 5 condonation applies only where
expressly extended). The Limitation Act governs suits, appeals and applications before a
**court**; this helper must therefore be applied only to court proceedings (in this module, the
Naval Armament Act, 1923 s. 8(5) High Court appeal), never to deadlines before a Commissioner,
Commission, Revenue Officer, or executive appellate authority. `excludedUnits` captures s. 12 /
s. 15(2) exclusions and `closedCourtCarryUnits` captures s. 4 closed-court carry-over, both in the
clock's own unit (for a month clock, compute the action's `ceilUnitIndex` on the elapsed time net
of excluded days and pass `excludedUnits = 0`). -/
def withinSpecialLimitationWindow (trigger filing limit excludedUnits : Nat)
    (expiresOnClosedCourt : Bool) (closedCourtCarryUnits : Nat) : Bool :=
  let carry := if expiresOnClosedCourt then closedCourtCarryUnits else 0
  decide (trigger ≤ filing) && decide (filing ≤ trigger + limit + excludedUnits + carry)

/-- **Special-law limitation overlay preserves plain timeliness.** -/
theorem withinSpecialLimitationWindow_extends_plain
    {t f lim excl carry : Nat} {closed : Bool}
    (h : withinWindow t f lim = true) :
    withinSpecialLimitationWindow t f lim excl closed carry = true := by
  have htf : t ≤ f := of_decide_eq_true (z_and_left h)
  have hfl : f ≤ t + lim := of_decide_eq_true (z_and_right h)
  have h1 : t + lim ≤ t + lim + excl := z_le_add_right (t + lim) excl
  have h2 : t + lim + excl ≤ t + lim + excl + (if closed then carry else 0) :=
    z_le_add_right (t + lim + excl) (if closed then carry else 0)
  exact z_and_intro (decide_eq_true htf) (decide_eq_true (Nat.le_trans hfl (Nat.le_trans h1 h2)))

/-- **Special-law limitation chronological guard:** no pre-trigger filing is ever timely even with
exclusions or closed-court carry. -/
theorem withinSpecialLimitationWindow_before_trigger
    {t f lim excl carry : Nat} {closed : Bool} (hlt : f < t) :
    withinSpecialLimitationWindow t f lim excl closed carry = false := by
  show (decide (t ≤ f) &&
        decide (f ≤ t + lim + excl + (if closed then carry else 0))) = false
  rw [decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

/-- **Calendar-unit clock convention (month/year granularity).** Month- and year-denominated
clocks in this module take integer *unit indices anchored on the trigger date*, not calendar
month or year labels. The trigger is index `t`; an action falling `completedUnits` whole units plus
`extraDays` further days after the trigger has index
`ceilUnitIndex t completedUnits extraDays = t + completedUnits + (0 if extraDays = 0, else 1)`.
Deadline windows (`withinWindow`) are applied to this ceiling index, so one year and one day (or
23 months) after the trigger of a 1-year window is out of time, while exactly one year is in time.
Waiting periods (`atLeastAfter`, `"has elapsed"`) count completed units only (index
`t + completedUnits`), so 4 years 11 months is not 5 years. -/
def ceilUnitIndex (trigger completedUnits extraDays : Nat) : Nat :=
  trigger + completedUnits + (match extraDays with
    | 0 => 0
    | _ + 1 => 1)

/-- **Ceiling-index deadline law:** for a `limit`-unit window, any action fewer than `limit`
completed units after the trigger is timely; exactly `limit` units is timely; `limit` units plus
any positive number of days is out of time. -/
theorem withinWindow_ceilUnitIndex (t limit c d : Nat) (hc : c < limit) :
    withinWindow t (ceilUnitIndex t c d) limit = true ∧
    withinWindow t (ceilUnitIndex t limit 0) limit = true ∧
    withinWindow t (ceilUnitIndex t limit (d + 1)) limit = false := by
  refine ⟨?_, (withinWindow_boundary t limit).1, (withinWindow_boundary t limit).2⟩
  cases d with
  | zero =>
    exact z_and_intro (decide_eq_true (z_le_add_right t c))
      (decide_eq_true (Nat.add_le_add_left (Nat.le_of_lt hc) t))
  | succ d =>
    exact z_and_intro
      (decide_eq_true (Nat.le_trans (z_le_add_right t c) (z_le_add_right (t + c) 1)))
      (decide_eq_true (Nat.add_le_add_left hc t))

/-- Criminal-court tier for `"no court inferior to that of a magistrate of the first class"`
floors: superior criminal courts (Court of Session, High Court) and first-class Magistrates
satisfy the floor; second- and third-class Magistrates do not. -/
inductive CriminalCourtTier where
  | superiorCourt
  | magistrateFirstClass
  | magistrateSecondClass
  | magistrateThirdClass
  deriving DecidableEq, Repr

def courtNotInferiorToFirstClassMagistrate : CriminalCourtTier → Bool
  | .superiorCourt         => true
  | .magistrateFirstClass  => true
  | .magistrateSecondClass => false
  | .magistrateThirdClass  => false

/-- Calendar date guarded against impossible Gregorian dates (month 1..12, exact leap-year day
bounds) for statutes anchored to fixed historical dates. -/
structure GregorianDate where
  year  : Nat
  month : Nat
  day   : Nat
  deriving DecidableEq, Repr

def isLeapYear (y : Nat) : Bool :=
  (decide (y % 4 = 0) && decide (y % 100 ≠ 0)) || decide (y % 400 = 0)

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11              => 30
  | 2                           => if isLeapYear y then 29 else 28
  | _                           => 0

def GregorianDate.isValid (d : GregorianDate) : Bool :=
  decide (1 ≤ d.year) && decide (1 ≤ d.month) && decide (d.month ≤ 12) &&
    decide (1 ≤ d.day) && decide (d.day ≤ daysInMonth d.year d.month)

def GregorianDate.lt (a b : GregorianDate) : Bool :=
  decide (a.year < b.year) ||
  (decide (a.year = b.year) && decide (a.month < b.month)) ||
  (decide (a.year = b.year) && decide (a.month = b.month) && decide (a.day < b.day))

/-- **Gregorian calendar guard checks:** validates real leap/non-leap dates and rejects impossible
dates such as 29 Feb 1939 or 31 Sept 1939. -/
theorem gregorianDate_valid_and_order_guards :
    (GregorianDate.mk 1939 9 2).isValid = true ∧
    (GregorianDate.mk 1940 2 29).isValid = true ∧
    (GregorianDate.mk 1939 2 29).isValid = false ∧
    (GregorianDate.mk 1939 9 31).isValid = false ∧
    GregorianDate.lt (GregorianDate.mk 1939 9 2) (GregorianDate.mk 1939 9 3) = true ∧
    GregorianDate.lt (GregorianDate.mk 1939 9 2) (GregorianDate.mk 1939 9 2) = false := by
  decide +kernel

/-- Exact cross-multiplied fraction ceiling `part / whole ≤ num / den`, guarding both denominators
against zero. -/
def fractionAtMost (part whole num den : Nat) : Bool :=
  decide (0 < whole) && decide (0 < den) && decide (den * part ≤ num * whole)

/-- **Zero-base guard:** a zero denominator never passes `fractionAtMost`. -/
theorem fractionAtMost_zero_whole (part num den : Nat) :
    fractionAtMost part 0 num den = false := rfl

/-- Exact cross-multiplied fraction floor `part / whole ≥ num / den`, guarding both denominators
against zero. -/
def fractionAtLeast (part whole num den : Nat) : Bool :=
  decide (0 < whole) && decide (0 < den) && decide (num * whole ≤ den * part)

/-- **Zero-base guard:** a zero denominator never passes `fractionAtLeast`. -/
theorem fractionAtLeast_zero_whole (part num den : Nat) :
    fractionAtLeast part 0 num den = false := rfl

/-- Description of imprisonment imposed. -/
inductive ImprisonmentKind where
  | simple
  | rigorous
  deriving DecidableEq, Repr

/-- Description of imprisonment required or permitted by an offence section. Under General
Clauses Act, 1897 s. 3(26), where an enactment says `"imprisonment"` without specifying simple or
rigorous, either description may be awarded. -/
inductive RequiredImprisonmentKind where
  | eitherDescription
  | simpleOnly
  | rigorousOnly
  deriving DecidableEq, Repr

/-- How imprisonment and fine combine in a statutory penalty clause. -/
inductive SentenceMode where
  | both
  | eitherOrBoth
  | eitherOnly
  | imprisonmentOnly
  | fineOnly
  deriving DecidableEq, Repr

/-- Statutory unit of an imprisonment ceiling (kept in the statute's own unit). -/
inductive TermUnit where
  | days
  | months
  | years
  deriving DecidableEq, Repr

/-- Statutory sentencing band. `maxFineRs = none` records that the statute fixes no numeric upper
rupee ceiling; by General Clauses Act, 1897 s. 25, Pakistan Penal Code s. 63 applies (unlimited
in amount, but shall not be excessive). -/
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

def fineWithinBand (b : SentenceBand) (fineRs : Nat) : Bool :=
  decide (0 < fineRs) && decide (b.minFineRs ≤ fineRs) &&
    match b.maxFineRs with
    | none       => true
    | some maxRs => decide (fineRs ≤ maxRs)

/-- Whether a concrete sentence `(term, kind, fineRs)` is lawful under `b`. A `0` entry denotes
an unimposed limb; zero sentences `(0, _, 0)` are universally rejected. -/
def sentenceWithinBand (b : SentenceBand) (term : Nat) (kind : ImprisonmentKind)
    (fineRs : Nat) : Bool :=
  match b.mode with
  | .both =>
      termWithinBand b term kind && fineWithinBand b fineRs
  | .eitherOrBoth =>
      (termWithinBand b term kind && decide (fineRs = 0)) ||
      (decide (term = 0) && fineWithinBand b fineRs) ||
      (termWithinBand b term kind && fineWithinBand b fineRs)
  | .eitherOnly =>
      (termWithinBand b term kind && decide (fineRs = 0)) ||
      (decide (term = 0) && fineWithinBand b fineRs)
  | .imprisonmentOnly =>
      termWithinBand b term kind && decide (fineRs = 0)
  | .fineOnly =>
      decide (term = 0) && fineWithinBand b fineRs

/-- **Zero-sentence rejection:** no statutory penalty band ever validates `(term = 0, fine = 0)`. -/
theorem sentenceWithinBand_rejects_zero (b : SentenceBand) (k : ImprisonmentKind) :
    sentenceWithinBand b 0 k 0 = false := by
  unfold sentenceWithinBand
  cases b.mode <;> rfl

/-- A band requiring simple imprisonment never validates a positive rigorous term. -/
theorem termWithinBand_simpleOnly_rejects_rigorous (b : SentenceBand)
    (h : b.reqKind = .simpleOnly) (n : Nat) : termWithinBand b n .rigorous = false := by
  unfold termWithinBand
  rw [h]
  exact z_and_false_right _

/-- **Simple-imprisonment-only guard:** under any band whose `reqKind` is `.simpleOnly`, every
sentence with a positive rigorous term is unlawful, whatever its mode and fine. -/
theorem sentenceWithinBand_simpleOnly_rejects_rigorous (b : SentenceBand)
    (h : b.reqKind = .simpleOnly) (t f : Nat) :
    sentenceWithinBand b t .rigorous f = false ∨ t = 0 := by
  cases t with
  | zero => exact Or.inr rfl
  | succ n =>
    refine Or.inl ?_
    have ht := termWithinBand_simpleOnly_rejects_rigorous b h (n + 1)
    unfold sentenceWithinBand
    cases hm : b.mode with
    | both => rw [ht]; rfl
    | eitherOrBoth => rw [ht]; rfl
    | eitherOnly => rw [ht]; rfl
    | imprisonmentOnly => rw [ht]; rfl
    | fineOnly => rfl

/-- Continuing daily fine guard (e.g. Naval Armament Act, 1923 s. 11(1)–(2)): validates a positive
base fine up to `baseMaxRs` plus a continuing per-day fine up to `perDayMaxRs` for each day
`continuingDays`, requiring `0 < perDayFineRs` whenever `0 < continuingDays`. -/
def continuingDailyFineValid (baseFineRs baseMaxRs perDayFineRs perDayMaxRs continuingDays : Nat) :
    Bool :=
  decide (0 < baseFineRs) && decide (baseFineRs ≤ baseMaxRs) &&
  decide (perDayFineRs ≤ perDayMaxRs) &&
  (decide (continuingDays = 0) || decide (0 < perDayFineRs))

/-- **Continuing daily fine total-ceiling law:** any lawful base + per-day continuing fine obeys
the exact linear upper bound `baseFineRs + perDayFineRs * days ≤ baseMaxRs + perDayMaxRs * days`. -/
theorem continuingDailyFineValid_total_bound
    {base baseMax perDay perDayMax days : Nat}
    (h : continuingDailyFineValid base baseMax perDay perDayMax days = true) :
    base + perDay * days ≤ baseMax + perDayMax * days := by
  have h123 : (decide (0 < base) && decide (base ≤ baseMax) && decide (perDay ≤ perDayMax)) = true :=
    z_and_left h
  have h12 : (decide (0 < base) && decide (base ≤ baseMax)) = true := z_and_left h123
  have hb : base ≤ baseMax := of_decide_eq_true (z_and_right h12)
  have hp : perDay ≤ perDayMax := of_decide_eq_true (z_and_right h123)
  exact Nat.add_le_add hb (z_mul_le_mul_right days hp)

/-! ## 1. National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)

*Historical/repeal note:* Enacted as **Act No. XVIII of 1976** (18th April, 1976) — note Act No.
`XVIII`, not `XLIV`. Footnote 1 on p. 3 records that it was repealed in its application to elections
governed by the Representation of the People Act, 1976 (LXXXV of 1976) s. 109 (and ROPA 1976 was in
turn repealed by the Elections Act, 2017 (XXXIII of 2017) s. 241). -/

def rs1976TitleAndExtentP3Text : StatutoryText :=
  { act := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)"
    citation := "Title, s. 1, fn. 1"
    pdfFile := reservedSeats1976Pdf
    pdfPage := 3
    verbatim := "THE NATIONAL AND PROVINCIAL ASSEMBLIES (ELECTIONS TO RESERVED SEATS) ACT, 1976. | 1. Short title, extent and commencement.-(1) This Act may be called the National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976. (2) It extends to the whole of Pakistan. (3) It shall come into force at once." }

def rs1976CommissionP4Text : StatutoryText :=
  { act := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)"
    citation := "s. 3(2)–(3)"
    pdfFile := reservedSeats1976Pdf
    pdfPage := 4
    verbatim := "(2) If, upon any matter requiring a decision of the Commission, there is difference of opinion among its members, the opinion of the majority shall prevail and the decision of the Commission shall be expressed in terms of the opinion of the majority. (3) The Commission may exercise its powers and perform its functions notwithstanding that there is a vacancy in the office of any one of its members or that any one of its members is, for any reason, unable to attend its proceedings and the decision of the other two members shall have the effect of the decision of the Commission: Provided that, in the event of a difference of opinion between the two members attending the proceedings of the commission,-" }

def rs1976CommissionProvisoP5Text : StatutoryText :=
  { act := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)"
    citation := "s. 3(3) proviso (a)–(b)"
    pdfFile := reservedSeats1976Pdf
    pdfPage := 5
    verbatim := "(a) if the Commissioner is one of the two members, his opinion shall prevail and the decision of the Commission shall be expressed in terms of that opinion; and (b) in the other case, the matter shall be placed for a deci sion before the Commission." }

/-- Outcome of a 3-member Election Commission deliberation under Reserved Seats Act, 1976
`s. 3(2)–(3)`. -/
inductive Rs1976CommissionOutcome where
  | decided
  | mustReferToFullCommission
  | invalidQuorum
  deriving DecidableEq, Repr

/-- Section 3(2)–(3): under the 1976 3-member Commission, all 3 attending decide by majority;
with 1 vacancy/absence (2 attending), a unanimous 2–0/0–2 vote decides, a 1–1 split where the
Chief Election Commissioner attends is decided by the Commissioner's prevailing opinion, and a
1–1 split without the Commissioner must be placed before the full Commission. -/
def rs1976CommissionDecision (attending yesVotes noVotes : Nat)
    (commissionerPresent : Bool) : Rs1976CommissionOutcome :=
  if yesVotes + noVotes ≠ attending then .invalidQuorum
  else match attending with
    | 3 => if yesVotes ≠ noVotes then .decided else .mustReferToFullCommission
    | 2 =>
        if yesVotes ≠ noVotes then .decided
        else if commissionerPresent then .decided
        else .mustReferToFullCommission
    | _ => .invalidQuorum

/-- **Reserved Seats Act 1976 s. 3(2)–(3) quorum & Commissioner tie-breaker.** -/
theorem rs1976_commission_decision_rules :
    rs1976CommissionDecision 3 2 1 true = .decided ∧
    rs1976CommissionDecision 2 2 0 false = .decided ∧
    rs1976CommissionDecision 2 1 1 true = .decided ∧
    rs1976CommissionDecision 2 1 1 false = .mustReferToFullCommission ∧
    rs1976CommissionDecision 1 1 0 true = .invalidQuorum := by
  decide +kernel

def rs1976ExpensesP6Text : StatutoryText :=
  { act := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)"
    citation := "ss. 9(3)–(5), 10(1)"
    pdfFile := reservedSeats1976Pdf
    pdfPage := 6
    verbatim := "(3) The election expenses of a candidate shall not exceed,- (a) in the case of an election to a seat in the National Assembly, thirty­five thousand rupees; (b) in the case of an election to a seat in a Provincial Assembly, twenty­five thousand rupees. (4) Any person incurring any expenditure or making any payment under sub­section (2) shall, within fourteen days of the declaration of the result of the election, send to the candidate a statement of such expenditure or the particulars of such payment. (5) A candidate shall, by a bill stating the particulars and by a receipt, vouch for every payment made in respect of election expenses, except where the amount is less than twenty­five rupees. 10. Return of election expenses.-(1) Every candidate shall, within forty­five days after the publication of the name of the returned candidate, submit to the returning Officer a return of election expenses in the prescribed form" }

inductive Rs1976AssemblyKind where
  | nationalAssembly
  | provincialAssembly
  deriving DecidableEq, Repr

/-- Section 9(3): candidate election-expense ceilings in rupees (`Rs. 35,000` NA; `Rs. 25,000` PA). -/
def rs1976ExpenseCeilingRs (a : Rs1976AssemblyKind) : Nat :=
  match a with
  | .nationalAssembly   => 35000
  | .provincialAssembly => 25000

def rs1976ExpensesWithinCeiling (a : Rs1976AssemblyKind) (spentRs : Nat) : Bool :=
  decide (spentRs ≤ rs1976ExpenseCeilingRs a)

/-- Section 9(4): authorized petty-expense payer must send statement to candidate within 14 days
of declaration of result. -/
def rs1976AuthorizedPayerStatementTimely (resultDay statementDay : Nat) : Bool :=
  withinWindow resultDay statementDay 14

/-- Section 9(5): bill and receipt vouching required for every payment `≥ Rs. 25` (exempt `< Rs. 25`). -/
def rs1976VoucherRequired (paymentRs : Nat) : Bool :=
  decide (25 ≤ paymentRs)

/-- Section 10(1): candidate's return of election expenses due within 45 days after publication
of name of returned candidate. -/
def rs1976ExpenseReturnTimely (pubDay submitDay : Nat) : Bool :=
  withinWindow pubDay submitDay 45

/-- **Reserved Seats Act 1976 ss. 9–10 expense ceilings, Rs. 25 voucher threshold, and 14/45-day clocks.** -/
theorem rs1976_expenses_and_return_clocks (t : Nat) :
    rs1976ExpensesWithinCeiling .nationalAssembly 35000 = true ∧
    rs1976ExpensesWithinCeiling .nationalAssembly 35001 = false ∧
    rs1976ExpensesWithinCeiling .provincialAssembly 25000 = true ∧
    rs1976ExpensesWithinCeiling .provincialAssembly 25001 = false ∧
    rs1976VoucherRequired 24 = false ∧
    rs1976VoucherRequired 25 = true ∧
    rs1976AuthorizedPayerStatementTimely t (t + 14) = true ∧
    rs1976AuthorizedPayerStatementTimely t (t + 15) = false ∧
    rs1976ExpenseReturnTimely t (t + 45) = true ∧
    rs1976ExpenseReturnTimely t (t + 46) = false := by
  have h14 := withinWindow_boundary t 14
  have h45 := withinWindow_boundary t 45
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h14.1, h14.2, h45.1, h45.2⟩

def rs1976PetitionP7Text : StatutoryText :=
  { act := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)"
    citation := "ss. 11(1), 12(2), 13(2), 14"
    pdfFile := reservedSeats1976Pdf
    pdfPage := 7
    verbatim := "11. Inspection of returns, etc.-(1) The return and documents submitted under section 10 shall be kept by the Commissioner in his office or at such other convenient place as he may think fit and shall, during one year from the date of their receipt by him, be open to inspection by any person on payment of the prescribed fee. | (2) An election petition shall be presented to the Commissioner within forty­five days of the publication in the official Gazette of the name of the returned candidate and shall be accompanied by a receipt showing that the petitioner has deposited at any branch of the National Bank of Pakistan or at a Government Treasury or sub­Treasury in favour of the Commissioner, under the prescribed head of account, as security for the costs of petition, a sum of one thousand rupees. | (2) An electron petition, if sent by registered post, shall be deemed to have been presented in time if it is posted within the period specified in sub­section (2) of section 12. 14. Parties to the petition. The petitioner shall join all the candidates as respondents to his election petition and shall serve personally or by registered post on each such respondent a copy of his petition." }

def rs1976DismissalAndTribunalP8Text : StatutoryText :=
  { act := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)"
    citation := "ss. 16(1), 17(2)"
    pdfFile := reservedSeats1976Pdf
    pdfPage := 8
    verbatim := "16. Procedure on receipt of petition by the Commissioner.-(1) If the Commissioner finds that any provision of section 12, section 13 or section 14 has not been compiled with, the petition shall be dismissed forthwith. | (2) An Election Tribunal shall consist of a person who is or has been a judge of the Supreme Court or High Court." }

/-- Section 11(1): return and documents remain open to inspection for 1 year from receipt.
`receiptYear`/`queryYear` are trigger-anchored year indices (`queryYear = ceilUnitIndex receiptYear
completedYears extraDays`), not calendar-year labels: a query 1 year and 1 day after receipt has
index `receiptYear + 2` and is outside the window. -/
def rs1976ReturnInspectionOpen (receiptYear queryYear : Nat) : Bool :=
  withinWindow receiptYear queryYear 1

/-- Section 12(2): mandatory cost-security deposit of Rs. 1,000. -/
def rs1976PetitionSecurityRs : Nat := 1000

/-- Sections 12(2) & 13(2): election petition timely within 45 days of Gazette publication;
if sent by registered post, posting date governs (mailbox rule; note primary-source misprint
`"An electron petition"` on p. 7). The petition is presented to the Commissioner, not a court,
so the Limitation Act, 1908 s. 29(2) overlay does not extend this clock; a late petition fails
s. 12 and must be dismissed forthwith under s. 16(1). -/
def rs1976PetitionTimely (gazettePubDay deliveryDay : Nat)
    (sentByRegisteredPost : Bool) (postingDay : Nat) : Bool :=
  let effectiveDay := if sentByRegisteredPost then postingDay else deliveryDay
  withinWindow gazettePubDay effectiveDay 45

/-- Section 16(1): Commissioner must forthwith dismiss if any requirement of ss. 12, 13, or 14
is unmet (note primary-source misprint `"compiled with"` on p. 8). -/
def rs1976PetitionSurvivesCommissionerGate (s12Ok s13Ok s14Ok : Bool) : Bool :=
  s12Ok && s13Ok && s14Ok

/-- Section 17(2): Election Tribunal must be a serving or former Judge of the Supreme Court or
a High Court. -/
def rs1976TribunalQualified (isOrWasSCOrHCJudge : Bool) : Bool :=
  isOrWasSCOrHCJudge

/-- **Reserved Seats Act 1976 ss. 11–17 mailbox rule, Rs. 1,000 security, summary dismissal, and
Tribunal qualification.** A petition posted on day `t + 45` by registered post is timely even if
delivered on day `t + 50`, whereas an identical hand-delivered petition on day `t + 50` is barred. -/
theorem rs1976_petition_mailbox_and_tribunal_gate :
    rs1976PetitionSecurityRs = 1000 ∧
    rs1976ReturnInspectionOpen 10 11 = true ∧
    rs1976ReturnInspectionOpen 10 12 = false ∧
    rs1976ReturnInspectionOpen 10 (ceilUnitIndex 10 1 0) = true ∧
    rs1976ReturnInspectionOpen 10 (ceilUnitIndex 10 1 1) = false ∧
    rs1976PetitionTimely 100 150 true 145 = true ∧
    rs1976PetitionTimely 100 150 false 145 = false ∧
    rs1976PetitionTimely 100 146 true 146 = false ∧
    rs1976PetitionSurvivesCommissionerGate true true true = true ∧
    rs1976PetitionSurvivesCommissionerGate true true false = false ∧
    rs1976TribunalQualified true = true ∧
    rs1976TribunalQualified false = false := by
  decide +kernel

def rs1976RecriminationP10Text : StatutoryText :=
  { act := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)"
    citation := "ss. 26(1) proviso, 27(2)"
    pdfFile := reservedSeats1976Pdf
    pdfPage := 10
    verbatim := "Provided that the returned candidate or such other party as aforesaid shall not be entitled to give such evidence unless he or it has, within the fourteen days next following the commencement of the trial, given notice to the Tribunal of his intention so to do and has also deposited the security referred to in section 12. | (2) The decision of a Tribunal on an election petition shall be final." }

def rs1976RecordRetentionP11Text : StatutoryText :=
  { act := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)"
    citation := "s. 32(2)"
    pdfFile := reservedSeats1976Pdf
    pdfPage := 11
    verbatim := "(2) The Tribunal shall after an election petition has been disposed of, forward the record thereof to the Commissioner who shall retain it for a period of five years from the date of its receipt and shall thereafter cause it to be destroyed." }

def rs1976CostsP12Text : StatutoryText :=
  { act := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)"
    citation := "s. 37(2)–(3)"
    pdfFile := reservedSeats1976Pdf
    pdfPage := 12
    verbatim := "(2) If, in any order as to costs under sub­section (1) there is a direction for the payment of costs by any party to any person, such costs shall, if they have not already been paid, be payable in full and shall, upon application in writing in that behalf made to the Tribunal within six months of the order by the person to whom costs have been awarded, be paid, as far as possible, out of the security for costs deposited by such party. (3) Where no costs have been awarded against a party who has deposited security for costs, or where no application for payment of costs has been made within the aforesaid six months, or where a residue remains after costs have been paid out of the security, such security or the residue thereof, as the case may be, shall upon application in writing therefor by the person who made the deposit or by his legal representative, be returned by the Tribunal to the person making the application." }

/-- Section 26(1) proviso: recrimination evidence admissible only if notice is given within 14
days next following trial commencement AND the Rs. 1,000 s. 12 security is deposited. -/
def rs1976RecriminationAdmissible (trialStartDay noticeDay depositRs : Nat) : Bool :=
  withinWindow trialStartDay noticeDay 14 && decide (rs1976PetitionSecurityRs ≤ depositRs)

/-- Section 32(2): disposed petition record retained for 5 years from receipt, destroyed thereafter. -/
def rs1976RecordRetentionYears : Nat := 5

/-- Section 37(2): application to recover awarded costs out of security due within 6 months of order
(`orderMonth`/`appMonth` are trigger-anchored month indices: `appMonth = ceilUnitIndex orderMonth
completedMonths extraDays`). -/
def rs1976CostsOutOfSecurityTimely (orderMonth appMonth : Nat) : Bool :=
  withinWindow orderMonth appMonth 6

/-- Section 37(3): depositor (or legal representative) is entitled to return of security or
residue when no costs were awarded, or 6 months expired without an application, or a residue
remains after paying awarded costs. -/
def rs1976SecurityRefundEligible (costsAwarded appWithinSixMonths : Bool)
    (securityDepositRs costsPaidOutRs : Nat) : Bool :=
  !costsAwarded || !appWithinSixMonths || decide (costsPaidOutRs < securityDepositRs)

/-- **Reserved Seats Act 1976 ss. 26, 32, 37 recrimination, 5-year record, and 6-month costs clocks.** -/
theorem rs1976_recrimination_record_and_costs_clocks (t : Nat) :
    rs1976RecriminationAdmissible t (t + 14) 1000 = true ∧
    rs1976RecriminationAdmissible t (t + 14) 999 = false ∧
    rs1976RecriminationAdmissible t (t + 15) 1000 = false ∧
    rs1976RecordRetentionYears = 5 ∧
    rs1976CostsOutOfSecurityTimely t (t + 6) = true ∧
    rs1976CostsOutOfSecurityTimely t (t + 7) = false ∧
    rs1976SecurityRefundEligible false true 1000 0 = true ∧
    rs1976SecurityRefundEligible true false 1000 1000 = true ∧
    rs1976SecurityRefundEligible true true 1000 600 = true ∧
    rs1976SecurityRefundEligible true true 1000 1000 = false := by
  have h14 := withinWindow_boundary t 14
  have h6 := withinWindow_boundary t 6
  refine ⟨?_, ?_, ?_, rfl, h6.1, h6.2, rfl, rfl, rfl, rfl⟩
  · exact z_and_intro h14.1 rfl
  · show (withinWindow t (t + 14) 14 && false) = false
    exact z_and_false_right _
  · show (withinWindow t (t + 15) 14 && true) = false
    rw [h14.2]; rfl

def rs1976OffencesP14Text : StatutoryText :=
  { act := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)"
    citation := "ss. 41, 42(2), 43, 44"
    pdfFile := reservedSeats1976Pdf
    pdfPage := 14
    verbatim := "41. Penalty for corrupt practice. Any person guilty of corrupt practice shall be punishable with imprisonment for a term which may extend to two years, or with fine which may extend to five thousand rupees, or with both. | (2) Any person guilty of illegal practice shall be punishable with fine which may extend to two thousand rupees. 43. Assistance by Government servant. A person in the service of Pakistan is guilty of an offence punishable with imprisonment for a term which may extend to two years, or with fine which may extend to two thousand rupees, or with both, if he misuses his official position in a manner calculated to influence the result of the election. 44. Certain offences cognizable. Notwithstanding anything contained in the Code of Criminal Procedure, 1898 (Act V of 1898), an offence punishable under section 41 shall be cognizable offence." }

/-- Section 41: corrupt practice (`≤ 2 yr`, or `≤ Rs. 5,000`, or both; cognizable under s. 44). -/
def rs1976CorruptPracticeBand : SentenceBand :=
  { termUnit := .years, minTerm := 0, maxTerm := 2, minFineRs := 0, maxFineRs := some 5000,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- Section 42(2): illegal practice (fine-only `≤ Rs. 2,000`). -/
def rs1976IllegalPracticeBand : SentenceBand :=
  { termUnit := .years, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 2000,
    reqKind := .eitherDescription, mode := .fineOnly }

/-- Section 43: assistance by Government servant (`≤ 2 yr`, or `≤ Rs. 2,000`, or both). -/
def rs1976GovtServantAssistanceBand : SentenceBand :=
  { termUnit := .years, minTerm := 0, maxTerm := 2, minFineRs := 0, maxFineRs := some 2000,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- **Reserved Seats Act 1976 ss. 41–43 sentencing hierarchy & zero-sentence rejection.** -/
theorem rs1976_offence_penalty_bands :
    sentenceWithinBand rs1976CorruptPracticeBand 2 .rigorous 5000 = true ∧
    sentenceWithinBand rs1976CorruptPracticeBand 2 .simple 5001 = false ∧
    sentenceWithinBand rs1976CorruptPracticeBand 3 .simple 0 = false ∧
    sentenceWithinBand rs1976IllegalPracticeBand 0 .simple 2000 = true ∧
    sentenceWithinBand rs1976IllegalPracticeBand 1 .simple 2000 = false ∧
    sentenceWithinBand rs1976GovtServantAssistanceBand 2 .rigorous 2000 = true ∧
    sentenceWithinBand rs1976GovtServantAssistanceBand 0 .simple 2001 = false ∧
    sentenceWithinBand rs1976CorruptPracticeBand 0 .simple 0 = false := by
  decide +kernel

def rs1976DisqualP15Text : StatutoryText :=
  { act := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)"
    citation := "s. 48(a)–(d)"
    pdfFile := reservedSeats1976Pdf
    pdfPage := 15
    verbatim := "48. Disqualifications. A person shall be disqualified from being elected as, and from being, a member of an Assembly, if:- (a) he has been, on conviction for any offence, sentenced to imprisonment for a term of not less than two years, unless a period of five years has elapsed since his release; or (b) he has been dismissed or removed or compulsorily retired from the service of Pakistan, unless a period of five years has elapsed since his dismissal or removal or compulsory retirement; or | (i) where the share or interest in the contract devolves on him by inheritance or succession or as a legatee executor or administrator, until the expiration of six months after it has so devolved on him; or | iii­ where he is a member of a Hindu undivided family and the contract has been entered into by any other member of that family in the course of carrying on a separate business in which he has no share or interest; (d) he is a managing agent, manager or secretary of, or holds any other office carrying the right to remuneration in any company or corporation (other than a cooperative society) in the capital of which the Government has not less than" }

def rs1976DisqualP16Text : StatutoryText :=
  { act := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)"
    citation := "ss. 48(d)–(e), 49"
    pdfFile := reservedSeats1976Pdf
    pdfPage := 16
    verbatim := "twenty­five per cent share or which is managed by the Government; or (e) he is found guilty of a corrupt or illegal practice under any other law for the time being in force, unless a period of five years has elapsed from the date on which that order takes effect; or | 49. Disqualification on account of certain offences. Where a person has been convicted for having exceeded the limit of election expenses laid down by section 9 or having failed to file the return of election expenses in accordance with section 10 or for any other offence under this Act or has been found guilty of any corrupt or illegal practice by a Tribunal, he shall, if the Commissioner makes an order to that effect, be disqualified, for such period not exceeding five years as may be specified in the order, from being, or being elected as, a member of an Assembly." }

def rs1976OusterP17Text : StatutoryText :=
  { act := "National and Provincial Assemblies (Elections to Reserved Seats) Act, 1976 (XVIII of 1976)"
    citation := "ss. 53, 54"
    pdfFile := reservedSeats1976Pdf
    pdfPage := 17
    verbatim := "53. Jurisdiction of courts barred. No court shall question the legality of any action taken in good faith by or under the authority of the Commission or the Commissioner, or any decision given by the Commission or the Commissioner. 54. Protection of action taken in good faith. No suit, prosecution or other legal proceeding shall lie against the Commission, the Commissioner or any officer or other person in respect of anything which is in good faith done or intended to be done under or in pursuance of this Act or of any rule or order made or any direction given thereunder." }

/-- Section 48(a): convicted and sentenced to `≥ 2` years imprisonment -> disqualified until
`5` completed years have elapsed since release (`currentYear < releaseYear + 5`, which remains
`true` both while still serving the sentence prior to release and for the 5 years after release). -/
def rs1976ConvictionDisqualified (sentenceYears releaseYear currentYear : Nat) : Bool :=
  decide (2 ≤ sentenceYears) && !atLeastAfter releaseYear currentYear 5

/-- Sections 48(b) & 48(e): dismissal/removal/compulsory retirement from service of Pakistan, or
finding of corrupt/illegal practice under another law -> disqualified until `5` completed years
have elapsed from dismissal or effective date of order. -/
def rs1976FiveYearEventDisqualified (eventYear currentYear : Nat) : Bool :=
  decide (eventYear ≤ currentYear) && !atLeastAfter eventYear currentYear 5

/-- Section 48(c) proviso (i): 6-month grace period for a Government-contract interest acquired
by inheritance/succession/administration (month indices anchored on devolution; see
`ceilUnitIndex`). -/
def rs1976InheritedContractGraceActive (devolutionMonth currentMonth : Nat) : Bool :=
  withinWindow devolutionMonth currentMonth 6

/-- Section 48(d): a person who is a managing agent, manager or secretary of, or holds any other
office carrying the right to remuneration in, a non-co-operative company/corporation in whose
capital Government holds `≥ 25%` (`1/4`) share or which is managed by Government. -/
def rs1976GovtCompanyOfficeDisqualified
    (isManagingAgentManagerSecretaryOrRemuneratedOffice isCooperative govtManaged : Bool)
    (govtShare totalCapital : Nat) : Bool :=
  isManagingAgentManagerSecretaryOrRemuneratedOffice && !isCooperative &&
    (govtManaged || fractionAtLeast govtShare totalCapital 1 4)

/-- Section 49: Commissioner's disqualification order period valid for `1..5` years. -/
def rs1976OrderDisqualificationValid (years : Nat) : Bool :=
  decide (0 < years) && decide (years ≤ 5)

/-- Section 53: statutory bar against courts questioning (i) the legality of any action taken in
good faith by or under the authority of the Commission or the Commissioner, or (ii) any decision
given by the Commission or the Commissioner (the decision limb carries no good-faith condition).
Constitutional overlay: an ordinary Act cannot oust High Court writ jurisdiction under
Constitution Art. 199 over acts without jurisdiction or mala fide. -/
def rs1976CourtBarApplies (isGoodFaithAction isDecisionOfCommissionOrCommissioner : Bool) : Bool :=
  isGoodFaithAction || isDecisionOfCommissionOrCommissioner

/-- **Reserved Seats Act 1976 ss. 48, 49, 53 disqualifications, 25% share threshold, and ouster.**
Verifies that a convict sentenced to `≥ 2` years remains disqualified both while still incarcerated
(`currentYear < releaseYear`) and for 5 years post-release, clearing at `releaseYear + 5`. -/
theorem rs1976_disqualifications_and_ouster :
    rs1976ConvictionDisqualified 1 10 10 = false ∧
    rs1976ConvictionDisqualified 2 10 9 = true ∧
    rs1976ConvictionDisqualified 2 10 14 = true ∧
    rs1976ConvictionDisqualified 2 10 15 = false ∧
    rs1976FiveYearEventDisqualified 10 14 = true ∧
    rs1976FiveYearEventDisqualified 10 15 = false ∧
    rs1976InheritedContractGraceActive 100 106 = true ∧
    rs1976InheritedContractGraceActive 100 107 = false ∧
    rs1976GovtCompanyOfficeDisqualified true false false 25 100 = true ∧
    rs1976GovtCompanyOfficeDisqualified true false false 24 100 = false ∧
    rs1976GovtCompanyOfficeDisqualified true true true 100 100 = false ∧
    rs1976GovtCompanyOfficeDisqualified false false true 100 100 = false ∧
    rs1976OrderDisqualificationValid 5 = true ∧
    rs1976OrderDisqualificationValid 6 = false ∧
    rs1976CourtBarApplies true false = true ∧
    rs1976CourtBarApplies false true = true ∧
    rs1976CourtBarApplies false false = false := by
  decide +kernel

/-! ## 2. Delimitation of Constituencies Act, 1974 (XXXIV of 1974)

*Historical/repeal note:* Last amended 2016-06-10 (by Act XXVI of 2016); subsequently repealed by
the Elections Act, 2017 (XXXIII of 2017) s. 241. -/

def delim1974CommissionP3Text : StatutoryText :=
  { act := "Delimitation of Constituencies Act, 1974 (XXXIV of 1974)"
    citation := "ss. 3A, 4(2)–(3), 5(1)–(2)"
    pdfFile := delimitation1974Pdf
    pdfPage := 3
    verbatim := "\"3A. Delimitaion of constituences for local government election. The Commission shall also delimit territoral constituencies for elections to the local governments in accordance with the provisions of the local government Law and the rules made thereunder of each Province.\" | (3) The Commission may exercise its powers and performs its functions notwithstanding that there is a vacancy in the office of any one of its members or that any one of its members is, for any reason, unable to attend its proceedings and the decision of the majority of the members of the Commission shall have the effect of the decision of the Commission: Provided that___ (a) where the members attending the proceedings of the Commission are four and they are equally divided in their opinion; or (b) where the members attending the proceedings of the Commission are three and there is difference of opinion amongst them; the matter shall be placed before the Commission for decision. “5. Delegation of powers, etc.___(1) The Commission may authorize three or more of its members, acting together, to exercise and perform all or any of its powers and functions under this Act. (2) Where four members are authorized under sub­section (1) the decision of majority shall prevail and where three members are authorized as aforesaid the decision shall be unanimous:" }

inductive Delim1974CommissionOutcome where
  | decided
  | mustReferToFullCommission
  | invalidPanel
  deriving DecidableEq, Repr

/-- Sections 4(2)–(3) & 5(1)–(2) (as substituted by Act XII of 2012):
* 5 members: strict majority prevails;
* 4 attending/authorized: majority (`3–1` or `4–0`) prevails; equal `2–2` split must be placed
  before the full Commission;
* 3 attending/authorized: decision MUST be unanimous (`3–0` or `0–3`); any `2–1` dissent must be
  placed before the full Commission;
* fewer than 3 or more than 5: invalid panel. -/
def delim1974CommissionDecision (panelSize yesVotes noVotes : Nat) : Delim1974CommissionOutcome :=
  if yesVotes + noVotes ≠ panelSize then .invalidPanel
  else match panelSize with
    | 5 => if yesVotes ≠ noVotes then .decided else .mustReferToFullCommission
    | 4 => if yesVotes ≠ noVotes then .decided else .mustReferToFullCommission
    | 3 => if yesVotes = 3 || noVotes = 3 then .decided else .mustReferToFullCommission
    | _ => .invalidPanel

/-- **Delimitation Act 1974 ss. 4–5 voting matrix:** 4-member panel decides 3–1 but deadlocks 2–2;
3-member panel requires 3–0 unanimity and refers any 2–1 split to the full Commission. -/
theorem delim1974_commission_and_delegation_voting :
    delim1974CommissionDecision 5 3 2 = .decided ∧
    delim1974CommissionDecision 4 3 1 = .decided ∧
    delim1974CommissionDecision 4 2 2 = .mustReferToFullCommission ∧
    delim1974CommissionDecision 3 3 0 = .decided ∧
    delim1974CommissionDecision 3 2 1 = .mustReferToFullCommission ∧
    delim1974CommissionDecision 2 2 0 = .invalidPanel := by
  decide +kernel

def delim1974NationalSeatsP4Text : StatutoryText :=
  { act := "Delimitation of Constituencies Act, 1974 (XXXIV of 1974)"
    citation := "ss. 7(1)–(2), 8(1)–(2)"
    pdfFile := delimitation1974Pdf
    pdfPage := 4
    verbatim := "7. Allocation of seats in the National Assembly. -(1) On the basis of population, the seats in the National Assembly for each Province, the Federally Administered Tribal Areas and the Federal Capital are allocated as set out in the table below:- S No. Province/Area General Seats Women Seats Total 1. Baluchistan 14 3 17 2. Khyber Pakhtunkhwa 35 08 43 3. Punjab 148 35 183 4. Sindh 61 14 75 5. Federally Administered Tribal Areas 12 ­ 12 6. Federal Capital 02 ­ 02 Total 272 60 332 Provided that in addition to the number of seats referred in the above table there shall be in the National Assembly ten seats reserved for non­Muslims as defined in Article 260 of the Constitution.” | (2) The seats allocated under sub­section (I) shall be reallocated after each succeeding census. | (2) The constituencies for the seats reserved for women in the National Assembly shall be such that each Province forms one constituency with as many such seats as are allocated to that Province under section 7." }

inductive Delim1974NAUnit where
  | baluchistan
  | khyberPakhtunkhwa
  | punjab
  | sindh
  | fata
  | federalCapital
  deriving DecidableEq, Repr

def delim1974NAGeneralSeats : Delim1974NAUnit → Nat
  | .baluchistan       => 14
  | .khyberPakhtunkhwa => 35
  | .punjab            => 148
  | .sindh             => 61
  | .fata              => 12
  | .federalCapital    => 2

def delim1974NAWomenSeats : Delim1974NAUnit → Nat
  | .baluchistan       => 3
  | .khyberPakhtunkhwa => 8
  | .punjab            => 35
  | .sindh             => 14
  | .fata              => 0
  | .federalCapital    => 0

def delim1974NATableTotal : Delim1974NAUnit → Nat
  | .baluchistan       => 17
  | .khyberPakhtunkhwa => 43
  | .punjab            => 183
  | .sindh             => 75
  | .fata              => 12
  | .federalCapital    => 2

def delim1974NANonMuslimSeats : Nat := 10

def delim1974AllNAUnits : List Delim1974NAUnit :=
  [.baluchistan, .khyberPakhtunkhwa, .punjab, .sindh, .fata, .federalCapital]

/-- **Delimitation Act 1974 s. 7(1) National Assembly seat-table arithmetic:** every row's
general + women equals its printed total; table totals sum to `272` general + `60` women = `332`,
and adding the `10` Article 260 non-Muslim seats yields the full `342`-seat National Assembly. -/
theorem delim1974_national_assembly_seat_arithmetic :
    (∀ u : Delim1974NAUnit,
      delim1974NAGeneralSeats u + delim1974NAWomenSeats u = delim1974NATableTotal u) ∧
    (delim1974AllNAUnits.map delim1974NAGeneralSeats).foldl (· + ·) 0 = 272 ∧
    (delim1974AllNAUnits.map delim1974NAWomenSeats).foldl (· + ·) 0 = 60 ∧
    (delim1974AllNAUnits.map delim1974NATableTotal).foldl (· + ·) 0 = 332 ∧
    (delim1974AllNAUnits.map delim1974NATableTotal).foldl (· + ·) 0 +
      delim1974NANonMuslimSeats = 342 := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro u
  cases u <;> rfl

def delim1974ProvincialAndRepP5Text : StatutoryText :=
  { act := "Delimitation of Constituencies Act, 1974 (XXXIV of 1974)"
    citation := "ss. 8(3)–(5), 9(1)–(2), 10(2)"
    pdfFile := delimitation1974Pdf
    pdfPage := 5
    verbatim := "(3) The constituency for all seats reserved for non­Muslims in the National Assembly under clause (4) of Article 51 shall be the whole country. (4) For the purpose of election to Provincial Assemblies, the Commission shall divide each Province into as many separate territorial constituencies as the number of general seats given below: Province/ Area General Seats Women Seats Non­Muslims Total Baluchistan 51 11 3 65 Khyber Pakhtunkhwa 99 22 3 124 Punjab 297 66 8 371 Sindh 130 29 9 168 (5) The constituencies for the seats reserved for women and non­Muslims in the Provincial Assemblies shall be such that each Province forms one constituency with as many such seats as are allocated to that Province under sub­section (4)”. | (2) As far as may be the constituencies for election to the same Assembly shall be equal among themselves in population. | (2) Any person entitled to vote at an election to the National Assembly or a local council may, within fifteen days of the publication of the report under sub­section (1), make a representation to the Commission in respect of the delimitation of constituencies." }

inductive Delim1974Province where
  | baluchistan
  | khyberPakhtunkhwa
  | punjab
  | sindh
  deriving DecidableEq, Repr

def delim1974ProvGeneral : Delim1974Province → Nat
  | .baluchistan       => 51
  | .khyberPakhtunkhwa => 99
  | .punjab            => 297
  | .sindh             => 130

def delim1974ProvWomen : Delim1974Province → Nat
  | .baluchistan       => 11
  | .khyberPakhtunkhwa => 22
  | .punjab            => 66
  | .sindh             => 29

def delim1974ProvNonMuslim : Delim1974Province → Nat
  | .baluchistan       => 3
  | .khyberPakhtunkhwa => 3
  | .punjab            => 8
  | .sindh             => 9

def delim1974ProvTotal : Delim1974Province → Nat
  | .baluchistan       => 65
  | .khyberPakhtunkhwa => 124
  | .punjab            => 371
  | .sindh             => 168

def delim1974AllProvinces : List Delim1974Province :=
  [.baluchistan, .khyberPakhtunkhwa, .punjab, .sindh]

/-- Section 10(2) (amended by Act III of 1989 s. 6 from 30 days to 15 days): representation
against preliminary delimitation report due within 15 days of Gazette publication (made to the
Commission, not a court: a strict clock not extended by Limitation Act, 1908 s. 29(2)). -/
def delim1974RepresentationTimely (pubDay repDay : Nat) : Bool :=
  withinWindow pubDay repDay 15

/-- Pre-1989 original s. 10(2) 30-day representation window (for exact statutory contraction theorem). -/
def delim1974Pre1989RepresentationTimely (pubDay repDay : Nat) : Bool :=
  withinWindow pubDay repDay 30

/-- **Delimitation Act 1974 s. 8(4) Provincial Assembly seat-table arithmetic & s. 10(2) 15-day
representation clock:** proves every provincial row sums exactly (`577 + 128 + 23 = 728`), proves
the 15-day boundary, and proves the 1989 amendment strictly contracted the original 30-day window. -/
theorem delim1974_provincial_seats_and_15day_clock (t : Nat) :
    (∀ p : Delim1974Province,
      delim1974ProvGeneral p + delim1974ProvWomen p + delim1974ProvNonMuslim p =
        delim1974ProvTotal p) ∧
    (delim1974AllProvinces.map delim1974ProvGeneral).foldl (· + ·) 0 = 577 ∧
    (delim1974AllProvinces.map delim1974ProvWomen).foldl (· + ·) 0 = 128 ∧
    (delim1974AllProvinces.map delim1974ProvNonMuslim).foldl (· + ·) 0 = 23 ∧
    (delim1974AllProvinces.map delim1974ProvTotal).foldl (· + ·) 0 = 728 ∧
    delim1974RepresentationTimely t (t + 15) = true ∧
    delim1974RepresentationTimely t (t + 16) = false ∧
    delim1974Pre1989RepresentationTimely t (t + 16) = true := by
  have h15 := withinWindow_boundary t 15
  have h16_in_30 : delim1974Pre1989RepresentationTimely t (t + 16) = true := by
    have hle : t + 16 ≤ t + 30 := Nat.add_le_add_left (by decide +kernel : 16 ≤ 30) t
    exact z_and_intro (decide_eq_true (z_le_add_right t 16)) (decide_eq_true hle)
  refine ⟨?_, rfl, rfl, rfl, rfl, h15.1, h15.2, h16_in_30⟩
  intro p
  cases p <;> rfl

def delim1974OusterP6Text : StatutoryText :=
  { act := "Delimitation of Constituencies Act, 1974 (XXXIV of 1974)"
    citation := "ss. 10A, 11"
    pdfFile := delimitation1974Pdf
    pdfPage := 6
    verbatim := "10A. Power of Commission to make amendment, alteration or modification in the final list of constituencies. Notwithstanding anything contained in this Act, the Commission may, at any time, of its own motion, make such amendments, alterations or modifications in the final list of constituencies published under sub­section (3), or in the areas included in a constituency, as it thinks, necessary. | 11. Bar of Jurisdiction. The validity of the delimitation of any constituency, or of any proceedings taken or anything done by or under the authority of the Commission, under this Act shall not be called in question in any court." }

/-- Section 11 statutory bar of court jurisdiction over delimitation validity (constitutional
overlay: subject to High Court constitutional review under Constitution Art. 199 for coram non
judice / mala fides; note also the dangling `"sub-section (3)"` in s. 10A omitting `"section 10"`). -/
def delim1974OrdinaryCourtChallengePermitted : Bool := false

theorem delim1974_ouster_bar :
    delim1974OrdinaryCourtChallengePermitted = false := rfl

/-! ## 3. Manoeuvres, Field Firing and Artillery Practice Act, 1938 (V of 1938) -/

def manoeuvres1938AuthP2Text : StatutoryText :=
  { act := "Manoeuvres, Field Firing and Artillery Practice Act, 1938 (V of 1938)"
    citation := "ss. 1(2), 2(1)–(3)"
    pdfFile := manoeuvres1938Pdf
    pdfPage := 2
    verbatim := "(2). It extends to the whole of Pakistan. | 2. Power of Federal Government to authorized manoeuvres.___(1) The Federal Government may, by notification in the local official Gazette, authorise the execution of military manoeuvres over any area specified in the notification during a specified period not exceeding three months: | (2) The Federal Government shall publish notice of its intention to issue a notification under sub-section (1) as early a possible in advance of the issue of the notification, and no such notification shall be issued until the expiry of six weeks from the date of the first publication of such notice in the local official Gazette. (3) The notice required by sub-section (2) shall be given by publication in the local official Gazette and shall also be given throughout the area which it is proposed to specify by the notification by publication in the manner prescribed by rule made under section 13, and shall be repeated by like publication one month and one week as nearly as may be before the commencement of the manoeuvres." }

/-- Section 2(1): authorized military manoeuvres period must not exceed 3 months (`1..3`). -/
def manoeuvres1938DurationValid (months : Nat) : Bool :=
  decide (0 < months) && decide (months ≤ 3)

/-- Section 2(2): mandatory 6-week (`42`-day) advance Gazette notice waiting period before
issuing a s. 2(1) authorization notification (amended by Act XVII of 1956 s. 2 from `"three months"`). -/
def manoeuvres1938GazetteNoticeMature (firstNoticeDay notifIssueDay : Nat) : Bool :=
  atLeastAfter firstNoticeDay notifIssueDay 42

/-- **Manoeuvres Act 1938 s. 2 duration cap (`≤ 3` months) & 6-week (`42`-day) Gazette notice clock.** -/
theorem manoeuvres1938_authorization_and_notice_clocks (t : Nat) :
    manoeuvres1938DurationValid 0 = false ∧
    manoeuvres1938DurationValid 3 = true ∧
    manoeuvres1938DurationValid 4 = false ∧
    manoeuvres1938GazetteNoticeMature t (t + 42) = true ∧
    manoeuvres1938GazetteNoticeMature t (t + 41) = false := by
  have h42 := atLeastAfter_boundary t 42 (by decide +kernel)
  exact ⟨rfl, rfl, rfl, h42.1, h42.2⟩

def manoeuvres1938WaterAndAppealP3Text : StatutoryText :=
  { act := "Manoeuvres, Field Firing and Artillery Practice Act, 1938 (V of 1938)"
    citation := "ss. 3(1) proviso, 3(2), 6(3)"
    pdfFile := manoeuvres1938Pdf
    pdfPage := 3
    verbatim := "Provided that nothing herein contained shall authorise the taking of water from any source of supply, whether belonging to a private owner or a public authority, of an amount in excess of the reasonable requirements of the military forces or of such amount as to curtail the supply ordinarily required by those entitled to the use of such water supply. (2) The provisions of sub-section (1) shall not authorise entry on or interference with any well or tank held sacred by any religious community or any place of worship or ground attached thereto except for the legitimate purpose of offering prayers or any place or building reserved or used for the disposal of the dead, or any dwelling house or premises attached thereto or any educational institution, factory, workshop or store or any premises used for the carrying on of any trade, business or manufacture or any garden or pleasure ground, or any national monument as defined in Antiquities Act, 1975 (VII of 1976). | (3) Any claimant, dissatisfied with a refusal of the Revenue Officer to award him compensation or with the amount of compensation awarded to him by the Revenue Officer, may, at any time within fifteen days from the communication to him of the decision of the Revenue Officer, give notice to the Revenue Officer, of his intention to appeal against the decision." }

/-- Section 3(1) proviso: military water abstraction must neither exceed the forces' reasonable
requirements nor curtail the supply ordinarily required by entitled users. -/
def manoeuvres1938WaterTakingLawful (taken reasonableNeed available ordinaryEntitledNeed : Nat) :
    Bool :=
  decide (taken ≤ reasonableNeed) && decide (ordinaryEntitledNeed + taken ≤ available)

/-- Section 3(2): entry on or interference with protected places (sacred wells/tanks, places of
worship, burial grounds, dwelling houses, schools, factories/trade premises, gardens, national
monuments under Antiquities Act 1975) is barred during manoeuvres EXCEPT entry into a place of
worship for the legitimate purpose of offering prayers. -/
def manoeuvres1938ProtectedPlaceEntryLawful (isPlaceOfWorship legitimatePrayerOnly : Bool) : Bool :=
  isPlaceOfWorship && legitimatePrayerOnly

/-- Section 6(3): claimant's notice of appeal against Revenue Officer's compensation decision
must be given within 15 days from communication of the decision (notice to the Revenue Officer,
not a court: a strict clock not extended by Limitation Act, 1908 s. 29(2)). -/
def manoeuvres1938CompensationAppealTimely (commDay noticeDay : Nat) : Bool :=
  withinWindow commDay noticeDay 15

/-- **Manoeuvres Act 1938 ss. 3 & 6(3) water-conservation proviso, protected-place rule, and
15-day appeal clock.** -/
theorem manoeuvres1938_water_proviso_and_appeal_clock (t : Nat) :
    manoeuvres1938WaterTakingLawful 30 50 100 70 = true ∧
    manoeuvres1938WaterTakingLawful 31 50 100 70 = false ∧
    manoeuvres1938WaterTakingLawful 51 50 200 70 = false ∧
    manoeuvres1938ProtectedPlaceEntryLawful true true = true ∧
    manoeuvres1938ProtectedPlaceEntryLawful true false = false ∧
    manoeuvres1938ProtectedPlaceEntryLawful false true = false ∧
    manoeuvres1938CompensationAppealTimely t (t + 15) = true ∧
    manoeuvres1938CompensationAppealTimely t (t + 16) = false := by
  have h15 := withinWindow_boundary t 15
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h15.1, h15.2⟩

def manoeuvres1938CommissionAndS7P4Text : StatutoryText :=
  { act := "Manoeuvres, Field Firing and Artillery Practice Act, 1938 (V of 1938)"
    citation := "ss. 6(4)–(7), 7"
    pdfFile := manoeuvres1938Pdf
    pdfPage := 4
    verbatim := "(4) Where any such notice has been given, the Collector of the district shall constitute a commission consisting of himself as chairman, a person nominated by the Officer Commanding the forces engaged in the manoeuvres and two persons nominated by the District Board, and the commission shall after giving to the claimant an opportunity of being heard, decide all appeals of which notice has been given. (5) The commission may exercise its powers notwithstanding the absence of any member of the commission, and the chairman of the commission shall have a casting vote in the case of an equal division of opinion. (6) The decision of the commission shall be final and no suit shall lie in any Civil Court in respect of any matter decided by the commission. (7) No fee shall be charged in connection with any claim, notice, appeal, application or document filed before the Revenue Officer, Collector or the commission under this section. 7. Offences. | he shall be punishable with fine which may extend to one thousand rupees." }

/-- Section 6(4): 4-member appellate compensation commission (Collector + 1 OC nominee + 2
District Board nominees). -/
def manoeuvres1938CommissionFullSize : Nat := 4

/-- Section 6(5): commission (1 to 4 voting members present, acting despite absences) decides
by majority; on an equal division the Collector-chairman's casting vote decides, but only if the
chairman is present. An equal division without the chairman present yields no decision allowing
the claim (`false`). -/
def manoeuvres1938CommissionAllowsClaim (allowVotes denyVotes : Nat)
    (chairmanPresent chairmanCastingFor : Bool) : Bool :=
  let total := allowVotes + denyVotes
  if total = 0 || 4 < total then false
  else if allowVotes < denyVotes then false
  else if denyVotes < allowVotes then true
  else chairmanPresent && chairmanCastingFor

/-- Section 6(7): zero statutory fee on any claim, notice, appeal, application, or document. -/
def manoeuvres1938ClaimFeeRs : Nat := 0

/-- Section 7: manoeuvres obstruction, unauthorized camp entry, or flag/mark/apparatus
interference (fine-only `≤ Rs. 1,000`, enhanced from Rs. 10 by Ord. XI of 1985 s. 3). -/
def manoeuvres1938S7Band : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 1000,
    reqKind := .eitherDescription, mode := .fineOnly }

/-- **Manoeuvres Act 1938 ss. 6(4)–(7) & 7 commission casting vote, zero fee, and Rs. 1,000 fine.** -/
theorem manoeuvres1938_commission_and_s7_penalty :
    manoeuvres1938CommissionFullSize = 4 ∧
    manoeuvres1938ClaimFeeRs = 0 ∧
    manoeuvres1938CommissionAllowsClaim 0 0 true true = false ∧
    manoeuvres1938CommissionAllowsClaim 3 2 true true = false ∧
    manoeuvres1938CommissionAllowsClaim 2 2 true true = true ∧
    manoeuvres1938CommissionAllowsClaim 2 2 true false = false ∧
    manoeuvres1938CommissionAllowsClaim 1 1 false true = false ∧
    manoeuvres1938CommissionAllowsClaim 3 1 false false = true ∧
    sentenceWithinBand manoeuvres1938S7Band 0 .simple 1000 = true ∧
    sentenceWithinBand manoeuvres1938S7Band 0 .simple 1001 = false ∧
    sentenceWithinBand manoeuvres1938S7Band 1 .simple 1000 = false := by
  decide +kernel

def manoeuvres1938FieldFiringP5Text : StatutoryText :=
  { act := "Manoeuvres, Field Firing and Artillery Practice Act, 1938 (V of 1938)"
    citation := "ss. 9(3)–(4), 10(1) provisos"
    pdfFile := manoeuvres1938Pdf
    pdfPage := 5
    verbatim := "9. Power of Provincial Government to authorise filed firing and artillery practice.__(1) The Federal Government may, by notification in the local official Gazette, define any area as an area within which the carrying out of field firing and artillery practice may be authorised. | (3) Before any notification under sub-section (2) is issued, the Federal Government shall publish notice of its intention to issue such notification as early as possible in advance of the issue of the notification, and no such notification shall be issued until the expiry of six weeks from the date of the first publication if the notice in the local official Gazette. | Provided that the fact of the said beat of drum and affixation shall be verified in writing by one headman and two other literate inhabitants of the locality and provided further that such notice by the beat of drum shall be given seven and two days as nearly as may be before the commencement of such field firing and artillery practice. | Provided further that in the case of a dwelling house occupied by women adequate warning shall be given through a local inhabitant and entry shall be effected after such warning in the presence of two respectable inhabitants of the locality." }

/-- Section 9(3): mandatory 6-week (`42`-day) advance Gazette notice waiting period for field
firing and artillery practice (amended by Act XVII of 1956 s. 3 from `"two months"`). Note the
primary-source heading anomaly retaining `"Provincial Government"` and `"filed firing"`. -/
def manoeuvres1938FieldFiringGazetteMature (firstNoticeDay notifIssueDay : Nat) : Bool :=
  atLeastAfter firstNoticeDay notifIssueDay 42

/-- Section 9(4) first proviso: beat-of-drum and affixation must be verified in writing by at
least 1 headman and 2 other literate inhabitants of the locality. -/
def manoeuvres1938DrumVerificationValid (headmen literateInhabitants : Nat) : Bool :=
  decide (1 ≤ headmen) && decide (2 ≤ literateInhabitants)

/-- Section 10(1) second proviso: entry into a danger-zone dwelling house occupied by women
requires prior adequate warning through a local inhabitant AND presence of `≥ 2` respectable
inhabitants of the locality. -/
def manoeuvres1938WomenDwellingEntryLawful (warnedThroughLocal : Bool)
    (respectableWitnesses : Nat) : Bool :=
  warnedThroughLocal && decide (2 ≤ respectableWitnesses)

/-- **Manoeuvres Act 1938 ss. 9–10 field-firing 6-week notice, drum verification, and women's
dwelling safeguard.** -/
theorem manoeuvres1938_field_firing_clocks_and_guards (t : Nat) :
    manoeuvres1938FieldFiringGazetteMature t (t + 42) = true ∧
    manoeuvres1938FieldFiringGazetteMature t (t + 41) = false ∧
    manoeuvres1938DrumVerificationValid 1 2 = true ∧
    manoeuvres1938DrumVerificationValid 0 2 = false ∧
    manoeuvres1938DrumVerificationValid 1 1 = false ∧
    manoeuvres1938WomenDwellingEntryLawful true 2 = true ∧
    manoeuvres1938WomenDwellingEntryLawful false 2 = false ∧
    manoeuvres1938WomenDwellingEntryLawful true 1 = false := by
  have h42 := atLeastAfter_boundary t 42 (by decide +kernel)
  exact ⟨h42.1, h42.2, rfl, rfl, rfl, rfl, rfl, rfl⟩

def manoeuvres1938DangerZoneP6Text : StatutoryText :=
  { act := "Manoeuvres, Field Firing and Artillery Practice Act, 1938 (V of 1938)"
    citation := "ss. 10A(2), 11 proviso, 12(1)"
    pdfFile := manoeuvres1938Pdf
    pdfPage := 6
    verbatim := "10A. Danger zone adjoining classification range.___(1) The Federal Government may, by notification in the official Gazette, declare any area adjoining a classification range as a danger zone. (2) Where any area has been declared as a danger zone under sub-section (1), the local Station Commander,__ (a) may prohibit construction of, or addition or alteration to, any building or structure except on such conditions as he may, in writing, impose; and (b) shall prohibit entry into, and secure the removal from, such zone of all persons and domestic animals during the times when classification firing is taking place or there is danger to life. 11. Compensation.-The provisions of sections 5 and 6 shall apply in the case of field firing and artillery practice and classification firing as they apply in the case of military manoeuvres; Provided that the compensation payable under this section shall include compensation for exclusion or removal from any place declared to be a danger zone of persons or domestic animals or for any loss suffered on account of the restrictions imposed under sub-section (2) of section 10A such compensation to be disbursed at not less than the minimum rates prescribed by rules made under section 13 before the exclusion or removal is enforced, | he shall be punishable with fine which may extend to one thousand rupees." }

def manoeuvres1938S12Sub2P7Text : StatutoryText :=
  { act := "Manoeuvres, Field Firing and Artillery Practice Act, 1938 (V of 1938)"
    citation := "s. 12(2)"
    pdfFile := manoeuvres1938Pdf
    pdfPage := 7
    verbatim := "(2) (2) Whoever wilfully contravenes the provisions of sub-section (2) of section 10A, or violates any of the conditions imposed thereunder, shall be punishable with imprisonment for a term which may extend to three months, or with fine which may extend to five thousand rupees, or with both, and any expenses incurred in removing the effects of the offence may be recovered from him in the manner provided by the law for the time being in force for the recovery of fines." }

/-- Section 11 proviso: danger-zone exclusion/removal cannot be enforced until compensation at
not less than the prescribed minimum rate has been disbursed. -/
def manoeuvres1938DangerZoneRemovalLawful (disbursedBeforeRemoval : Bool)
    (paidRs prescribedMinRateRs : Nat) : Bool :=
  disbursedBeforeRemoval && decide (prescribedMinRateRs ≤ paidRs)

/-- Section 12(1): field-firing obstruction / camp or danger-zone trespass (fine-only `≤ Rs. 1,000`). -/
def manoeuvres1938S12Sub1Band : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 1000,
    reqKind := .eitherDescription, mode := .fineOnly }

/-- Section 12(2): wilful contravention of classification-range danger zone `s. 10A(2)` (`≤ 3 mo`
or `≤ Rs. 5,000` or both, enhanced by Ord. XI of 1985 s. 4 from 1 month / Rs. 50; note duplicate
`"(2) (2)"` printed on p. 7). -/
def manoeuvres1938S12Sub2Band : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 3, minFineRs := 0, maxFineRs := some 5000,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- **Manoeuvres Act 1938 ss. 11–12 mandatory pre-removal payment and tiered s. 12 bands.** -/
theorem manoeuvres1938_danger_zone_and_s12_bands :
    manoeuvres1938DangerZoneRemovalLawful true 500 500 = true ∧
    manoeuvres1938DangerZoneRemovalLawful false 500 500 = false ∧
    manoeuvres1938DangerZoneRemovalLawful true 499 500 = false ∧
    sentenceWithinBand manoeuvres1938S12Sub1Band 0 .simple 1000 = true ∧
    sentenceWithinBand manoeuvres1938S12Sub1Band 1 .simple 0 = false ∧
    sentenceWithinBand manoeuvres1938S12Sub2Band 3 .rigorous 5000 = true ∧
    sentenceWithinBand manoeuvres1938S12Sub2Band 4 .simple 0 = false ∧
    sentenceWithinBand manoeuvres1938S12Sub2Band 0 .simple 5001 = false := by
  decide +kernel

/-! ## 4. Pakistan Territorial Force Act, 1950 (L of 1950) -/

def ptf1950EnrolmentP3Text : StatutoryText :=
  { act := "Pakistan Territorial Force Act, 1950 (L of 1950)"
    citation := "ss. 5(1), 6(1), 10"
    pdfFile := territorialForce1950Pdf
    pdfPage := 3
    verbatim := "5. Classes of officers.___(1) There shall be the following classes of officers in the Pakistan Territorial Force, namely:___ (a) commissioned officers, and (b) junior commissioned officers. | 6. Enrolment.___(1) Any male person who is a citizen of, or is domiciled in, Pakistan * * * may offer himself for enrolment in the Pakistan Territorial Force, and any such person who satisfies the prescribed conditions may be enrolled in the prescribed manner for such period, not exceeding six years, as may be prescribed. | 10. Discharges. ___Every person enrolled shall be entitled to receive his discharge from the Pakistan Territorial Force on the expiation of the period for which he was enrolled and any such person may, before the expiration of that period, be discharged from the said Force by such authority and subject to such conditions as may be prescribed, and shall be so discharged on a recommendation of the officer commanding the unit in this behalf: Provided that no person enrolled who is for the time being engaged in military service under the provisions of this Act shall be entitled to receive his discharge before the termination of such service." }

/-- Section 6(1): eligibility to offer for enrolment (male, citizen of or domiciled in Pakistan;
age thresholds are delegated to rules under s. 16(2)(a)). -/
def ptf1950EligibleToOfferEnrolment (isMale isCitizenOrDomiciled : Bool) : Bool :=
  isMale && isCitizenOrDomiciled

/-- Section 6(1): prescribed enrolment period cannot exceed 6 years (`1..6`). -/
def ptf1950EnrolmentPeriodValid (years : Nat) : Bool :=
  decide (0 < years) && decide (years ≤ 6)

/-- Section 10 & proviso: discharge right on expiration of enrolment period (printed `"expiation"`
on p. 3) is suspended while the enrolled person is engaged in military service under the Act. -/
def ptf1950EntitledToDischarge (periodExpired engagedInMilitaryService : Bool) : Bool :=
  periodExpired && !engagedInMilitaryService

/-- **Pakistan Territorial Force Act 1950 ss. 6 & 10 enrolment ceiling (`≤ 6` yr) and active-
service discharge bar.** -/
theorem ptf1950_enrolment_and_discharge_proviso :
    ptf1950EligibleToOfferEnrolment true true = true ∧
    ptf1950EligibleToOfferEnrolment false true = false ∧
    ptf1950EligibleToOfferEnrolment true false = false ∧
    ptf1950EnrolmentPeriodValid 0 = false ∧
    ptf1950EnrolmentPeriodValid 6 = true ∧
    ptf1950EnrolmentPeriodValid 7 = false ∧
    ptf1950EntitledToDischarge true false = true ∧
    ptf1950EntitledToDischarge true true = false := by
  decide +kernel

def ptf1950ServiceP4Text : StatutoryText :=
  { act := "Pakistan Territorial Force Act, 1950 (L of 1950)"
    citation := "ss. 11(2), 12, 13(1)–(2)"
    pdfFile := territorialForce1950Pdf
    pdfPage := 4
    verbatim := "(2) Every person enrolled in a corps or unit other than a university corps or unit shall be liable to perform military service___ (a) when called out with any portion of the Pakistan Territorial Force by an order of the senior military officer present either to act in support of the civil power or to provide guards, which, in the opinion of such officer, are essential; or (b) when any portion of the Pakistan Territorial Force to which he belongs has been embodied to support or supplement the Pakistan Army in the event of an emergency by a notification directing such embodiment issued by the Federal Government and published in the official Gazette; or (c) when attached at his own request to any unit of the Pakistan Army. 12. Territorial limits of liability to and duration of, military service. ___No person embodied under section 11 shall be required to perform military service beyond the limits of Pakistan save under a general or special order of the Federal Government. 13. Application of Act VIII of 1911.___(1) Every officer of the Pakistan Territorial Force when doing duty as such officer, shall be subject to the Pakistan Army Act, 1952 (XXXIX of 1952), and the rules and regulations made thereunder," }

def ptf1950PostCessationAndS14P5Text : StatutoryText :=
  { act := "Pakistan Territorial Force Act, 1950 (L of 1950)"
    citation := "ss. 13(2) 2nd proviso, 13(3) proviso, 14"
    pdfFile := territorialForce1950Pdf
    pdfPage := 5
    verbatim := "Provided further that non-commissioned officers and men of a university corps when undergoing training, shall, in respect of such training, be subject only to such disciplinary and other rules as may be prescribed. | Provided that no such person shall be kept in military custody after he has ceased to belong to the Pakistan Territorial Force, unless he has been taken into or kept in military custody on account of the offence before the date on which he ceased so to belong; nor shall he be kept in military custody or be tried or punished for the offence after the expiry of two months from that date, unless his trial has already commenced before such expiry. 14. Summary trial and punishments. ___In addition to, or in substitution for, any punishment or punishments to which he may be liable under the Pakistan Army Act, 1952 (XXXIX of 1952), a junior commissioned officer, non-commissioned officer or man of the Pakistan Territorial Force not being a member of a university corps, may be punished either by a criminal court or summarily by order of the prescribed authority for any offence under that Act, or for the contravention of any rule or regulation under this Act, with fine which may extend to fifty rupees, to be recovered in such manner and by such authority as may be prescribed: Provided that no court inferior to that of a magistrate of the first class shall try any offence made punishable by or under this Act." }

/-- Section 11(2): military-service liability applies only to non-university corps/units when
called out, embodied in an emergency, or attached at own request to the Pakistan Army. -/
def ptf1950LiableForMilitaryService (isUniversityCorps calledOut embodied attachedAtOwnRequest : Bool) :
    Bool :=
  !isUniversityCorps && (calledOut || embodied || attachedAtOwnRequest)

/-- Section 12: no person embodied under s. 11 may be required to perform military service
beyond the limits of Pakistan save under a general or special order of the Federal Government. -/
def ptf1950OverseasServiceLawful (hasFederalGovtOrder : Bool) : Bool :=
  hasFederalGovtOrder

/-- Section 13(3) proviso, first limb: after a person ceases to belong to the Force, he may be kept
in military custody only if he was taken into or kept in military custody on account of the
offence before cessation; second limb: no such custody after 2 months from cessation unless trial
already commenced before that expiry. `cessationMonth`/`currentMonth` are trigger-anchored month
indices (`currentMonth = ceilUnitIndex cessationMonth completedMonths extraDays`). -/
def ptf1950PostCessationCustodyLawful (inCustodyBeforeCessation : Bool)
    (cessationMonth currentMonth : Nat) (trialCommencedBeforeExpiry : Bool) : Bool :=
  inCustodyBeforeCessation &&
    (withinWindow cessationMonth currentMonth 2 || trialCommencedBeforeExpiry)

/-- Section 13(3) proviso, second limb: a person who has ceased to belong to the Force may be
tried or punished for the offence within 2 months from cessation, or later only if his trial
commenced before that expiry. Pre-cessation custody is NOT a condition of trial or punishment. -/
def ptf1950PostCessationTrialOrPunishmentLawful (cessationMonth currentMonth : Nat)
    (trialCommencedBeforeExpiry : Bool) : Bool :=
  withinWindow cessationMonth currentMonth 2 || trialCommencedBeforeExpiry

/-- Section 14: summary/criminal-court fine ceiling `≤ Rs. 50` (for JCO/NCO/man not of a
university corps; no court inferior to a Magistrate of the first class may try the offence). -/
def ptf1950S14Band : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 50,
    reqKind := .eitherDescription, mode := .fineOnly }

/-- Section 14 proviso: no court inferior to that of a magistrate of the first class shall try
any offence made punishable by or under the Act (first-class Magistrates and superior criminal
courts are competent). -/
def ptf1950CourtCompetent (court : CriminalCourtTier) : Bool :=
  courtNotInferiorToFirstClassMagistrate court

/-- **Pakistan Territorial Force Act 1950 ss. 11–14 university exemption, overseas Federal-order
gate, 2-month post-cessation custody/trial bar, and Rs. 50 / First-Class-Magistrate floor.** -/
theorem ptf1950_service_post_cessation_and_s14 :
    ptf1950LiableForMilitaryService true true true true = false ∧
    ptf1950LiableForMilitaryService false false true false = true ∧
    ptf1950OverseasServiceLawful false = false ∧
    ptf1950OverseasServiceLawful true = true ∧
    ptf1950PostCessationCustodyLawful false 10 11 false = false ∧
    ptf1950PostCessationCustodyLawful true 10 12 false = true ∧
    ptf1950PostCessationCustodyLawful true 10 13 false = false ∧
    ptf1950PostCessationCustodyLawful true 10 13 true = true ∧
    ptf1950PostCessationTrialOrPunishmentLawful 10 12 false = true ∧
    ptf1950PostCessationTrialOrPunishmentLawful 10 13 false = false ∧
    ptf1950PostCessationTrialOrPunishmentLawful 10 13 true = true ∧
    sentenceWithinBand ptf1950S14Band 0 .simple 50 = true ∧
    sentenceWithinBand ptf1950S14Band 0 .simple 51 = false ∧
    ptf1950CourtCompetent .superiorCourt = true ∧
    ptf1950CourtCompetent .magistrateFirstClass = true ∧
    ptf1950CourtCompetent .magistrateSecondClass = false ∧
    ptf1950CourtCompetent .magistrateThirdClass = false := by
  decide +kernel

def ptf1950TaxAndRegAnomalyP6Text : StatutoryText :=
  { act := "Pakistan Territorial Force Act, 1950 (L of 1950)"
    citation := "ss. 17(1), 19"
    pdfFile := territorialForce1950Pdf
    pdfPage := 6
    verbatim := "17. Power to make regulations.___(1) The Chief of the Army Staff may make regulations not inconsistent with this Act, and the rules made thereunder, providing generally for all details connected with the organization and personnel of the Pakistan Territorial Force and for the duties, military training, clothing, equipment, allowances and leave of persons enrolled. | 19. Exemption from local taxation. ___No person shall be liable to pay any municipal or other tax in respect of any horse, bicycle, motor bicycle, motor car, or other means of conveyance which he is authorised by regulations made under section 16 to maintain in his capacity as a person enrolled in or otherwise connected with the Pakistan Territorial Force." }

/-- **Primary-source cross-reference anomaly in PTF Act 1950 s. 19:** s. 19 grants local-tax
exemption for conveyances `"authorised by regulations made under section 16"`, but s. 16 confers
Federal Government **rule**-making power (`rules`), whereas **s. 17** confers the Chief of the
Army Staff's **regulation**-making power (`regulations`). -/
def ptf1950S19CitedRegulationSection : Nat := 16
def ptf1950ActualRegulationSection : Nat := 17

theorem ptf1950_s19_regulation_section_anomaly :
    ptf1950S19CitedRegulationSection ≠ ptf1950ActualRegulationSection ∧
    ptf1950S19CitedRegulationSection = 16 ∧
    ptf1950ActualRegulationSection = 17 := by
  decide +kernel

/-! ## 5. Civil Pioneer Force Ordinance, 1965 (XXVII of 1965)

*Primary-source note:* Every page of the official Pakistan Code PDF carries the header stamp
`"UNDER PROOF READING"` and retains several typographical errors (`"gazetted afficer"` in s. 2(i),
`"supress"` in s. 11(b), `"ineffciency"` in s. 17, `"forfeitue"` in s. 20(c), `"may be provided"`
for `"may be proved"` in s. 24, and missing `(1)` in s. 26). -/

def cpf1965EnrolmentP6Text : StatutoryText :=
  { act := "Civil Pioneer Force Ordinance, 1965 (XXVII of 1965)"
    citation := "ss. 7(1), 8 proviso, 10(1)"
    pdfFile := civilPioneer1965Pdf
    pdfPage := 6
    verbatim := "7. Enrolment and appointment to units.-(1) Any person who is or is deemed to be a citizen of Pakistan may, if he has attained the age of eighteen and is not employed in the Army, Navy or Air Force of Pakistan or in the Civil Armed Forces including their Reserves, the Pakistan National Guard, village defence or such functionary bodies as are planned to be co-opted by the Armed Forces in time of war, including Ansars, unless any of them is specifically allowed by the competent authority, or in any employment to which the Pakistan Essential Services (Maintenance) Act, 1952 (LIII of 1952), for the time being applies, offer himself for appointment to or enrolment in the Force, | Provided that a person who is not a gazetted officer shall not, without his own consent, be transferred to a unit constituted for a part other than that in which he was enrolled. | 10. Discharge and dismissal. __ (1) Every person subject to this Ordinance shall be entitled to receive his discharge from the Force on the expiration of the period for which he was enrolled or on his attaining the age of fifty; but any such person may, before he becomes so entitled, be discharged by such authority and subject to such conditions as may be prescribed." }

/-- Section 7(1): eligibility to offer for enrolment in the Civil Pioneer Force — citizen (or
deemed citizen) of Pakistan, age `≥ 18`, not employed in Armed Forces / Civil Armed Forces /
Reserves / PNG / village defence / war-co-opted bodies incl. Ansars (unless specifically allowed
by competent authority), and not in employment covered by the Pakistan Essential Services
(Maintenance) Act, 1952 (no competent-authority carve-out for the latter). -/
def cpf1965EligibleToOfferEnrolment (isCitizen : Bool) (ageYears : Nat)
    (inExcludedDefenceBody allowedByCompetentAuth inEssentialServices1952 : Bool) : Bool :=
  isCitizen && decide (18 ≤ ageYears) &&
    (!inExcludedDefenceBody || allowedByCompetentAuth) && !inEssentialServices1952

/-- Section 8 proviso: transfer to a unit constituted for another part of Pakistan requires the
person's own consent unless they are a gazetted officer. -/
def cpf1965InterPartTransferLawful (isGazettedOfficer hasOwnConsent : Bool) : Bool :=
  isGazettedOfficer || hasOwnConsent

/-- Section 10(1): statutory entitlement to discharge on expiration of enrolment period OR
attaining age 50. -/
def cpf1965EntitledToDischarge (periodExpired : Bool) (ageYears : Nat) : Bool :=
  periodExpired || decide (50 ≤ ageYears)

/-- **Civil Pioneer Force Ordinance 1965 ss. 7, 8, 10 age-18 enrolment, age-50 discharge, and
non-gazetted inter-part transfer shield.** -/
theorem cpf1965_enrolment_age_and_transfer_rules :
    cpf1965EligibleToOfferEnrolment true 17 false false false = false ∧
    cpf1965EligibleToOfferEnrolment true 18 false false false = true ∧
    cpf1965EligibleToOfferEnrolment true 25 true false false = false ∧
    cpf1965EligibleToOfferEnrolment true 25 true true false = true ∧
    cpf1965EligibleToOfferEnrolment true 25 false true true = false ∧
    cpf1965InterPartTransferLawful false false = false ∧
    cpf1965InterPartTransferLawful false true = true ∧
    cpf1965InterPartTransferLawful true false = true ∧
    cpf1965EntitledToDischarge false 49 = false ∧
    cpf1965EntitledToDischarge false 50 = true := by
  decide +kernel

def cpf1965MajorOffencesP7Text : StatutoryText :=
  { act := "Civil Pioneer Force Ordinance, 1965 (XXVII of 1965)"
    citation := "s. 11"
    pdfFile := civilPioneer1965Pdf
    pdfPage := 7
    verbatim := "(e) while on service in a war area,- (i) disobeys the lawful command of his superior officer, or (ii) deserts or attempts to desert the service, or (iii) quits his post or party without being relieved or without leave, or (iv) fails to perform his duty, or (v) intentionally causes or spreads a false alarm, or (vi) plunders, destroys or damages property of any kind, shall be punishable with imprisonment for a term which may extend to seven years and with fine which may extend to five hundred rupees." }

def cpf1965MinorAndSummaryP8Text : StatutoryText :=
  { act := "Civil Pioneer Force Ordinance, 1965 (XXVII of 1965)"
    citation := "ss. 12, 14, 15"
    pdfFile := civilPioneer1965Pdf
    pdfPage := 8
    verbatim := "shall be punishable with imprisonment for a term which may extend to one year, or with fine which may extend to five hundred rupees, or with both: Provided that offences under clause (a) shall be tried under the Prohibition (Enforcement of Hadd) Order, 1979 (P.O. No. 4 of 1979). | 14. Summary disposal of minor offences of Civil Pioneers. When a Civil Pioneer is charged with an offence punishable under section 12 except clause (a) thereof, the Controller or the gazetted officer commanding the detachment in which such person is serving if so authorized in writing by the Chief Controller, may dispose of the charge without formal trial and may award one or more of the following punishments, namely:- (a) confinement in such place as may be considered suitable for a period not exceeding seven days; (b) punishment drill, extra work, fatigue or other duty, for a period not exceeding thirty days, with or without confinement to quarters or lines; (c) forfeiture of pay and allowances for a period not exceeding one month. 15. Summary disposal of minor offences of non-gazetted officers. When a non-gazetted officer is charged with an offence punishable under section 12 except clause (a) thereof,, | (b) forfeiture of pay and allowances for a period not exceeding one month; (c) reprimand or severe reprimand; Provided that no such non-gazetted officer shall be reduced in grade, class or rank except by an order of the Controller." }

/-- Section 11: major offences — **CONJUNCTIVE** (`both`): imprisonment `≤ 7` years **AND** fine
`≤ Rs. 500` (neither imprisonment alone nor fine alone satisfies the statutory text!). -/
def cpf1965MajorOffenceBand : SentenceBand :=
  { termUnit := .years, minTerm := 0, maxTerm := 7, minFineRs := 0, maxFineRs := some 500,
    reqKind := .eitherDescription, mode := .both }

/-- Section 12: minor offences (other than clause (a) intoxication, diverted by Ord. XXX of 1983
to the Prohibition (Enforcement of Hadd) Order, 1979) — **DISJUNCTIVE** (`eitherOrBoth`):
imprisonment `≤ 1` year, or fine `≤ Rs. 500`, or both. -/
def cpf1965MinorOffenceBand : SentenceBand :=
  { termUnit := .years, minTerm := 0, maxTerm := 1, minFineRs := 0, maxFineRs := some 500,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- Section 12 proviso & ss. 14–16, 18 (1983 amendment): clause `(a)` (intoxication on duty) is
routed exclusively to the Prohibition (Enforcement of Hadd) Order, 1979 and barred from summary
disposal or Summary Court trial. -/
def cpf1965SummaryOrSummaryCourtPermitted (isClauseAIntoxication : Bool) : Bool :=
  !isClauseAIntoxication

/-- Section 14: summary disposal limits for a Civil Pioneer — one or more of: confinement
`≤ 7` days, punishment drill/fatigue `≤ 30` days, pay forfeiture `≤ 1` month (rejects all-zero). -/
def cpf1965CivilPioneerSummaryValid (confinementDays drillDays payForfeitureMonths : Nat) : Bool :=
  decide (confinementDays ≤ 7) && decide (drillDays ≤ 30) &&
    decide (payForfeitureMonths ≤ 1) &&
    decide (0 < confinementDays + drillDays + payForfeitureMonths)

/-- Section 15 proviso: reduction of a non-gazetted officer in grade, class, or rank may be
ordered ONLY by the Controller (not by a detachment commander). -/
def cpf1965NgoReductionLawful (orderedByController : Bool) : Bool :=
  orderedByController

/-- **Civil Pioneer Force Ordinance 1965 ss. 11–15 conjunctive vs. disjunctive sentencing,
1983 Hadd carve-out, summary ceilings, and Controller-only NGO reduction.** -/
theorem cpf1965_major_minor_hadd_and_summary_ceilings :
    sentenceWithinBand cpf1965MajorOffenceBand 7 .rigorous 500 = true ∧
    sentenceWithinBand cpf1965MajorOffenceBand 7 .rigorous 0 = false ∧
    sentenceWithinBand cpf1965MajorOffenceBand 0 .simple 500 = false ∧
    sentenceWithinBand cpf1965MinorOffenceBand 1 .simple 0 = true ∧
    sentenceWithinBand cpf1965MinorOffenceBand 0 .simple 500 = true ∧
    sentenceWithinBand cpf1965MinorOffenceBand 1 .rigorous 500 = true ∧
    sentenceWithinBand cpf1965MinorOffenceBand 2 .simple 0 = false ∧
    cpf1965SummaryOrSummaryCourtPermitted true = false ∧
    cpf1965SummaryOrSummaryCourtPermitted false = true ∧
    cpf1965CivilPioneerSummaryValid 7 30 1 = true ∧
    cpf1965CivilPioneerSummaryValid 8 0 0 = false ∧
    cpf1965CivilPioneerSummaryValid 0 31 0 = false ∧
    cpf1965CivilPioneerSummaryValid 0 0 0 = false ∧
    cpf1965NgoReductionLawful true = true ∧
    cpf1965NgoReductionLawful false = false := by
  decide +kernel

def cpf1965SummaryCourtP9Text : StatutoryText :=
  { act := "Civil Pioneer Force Ordinance, 1965 (XXVII of 1965)"
    citation := "ss. 18(1)–(2), 18(6)"
    pdfFile := civilPioneer1965Pdf
    pdfPage := 9
    verbatim := "18. Trial of minor offences. __ (1) An offence punishable under section 12 except clause (a) thereof, and not disposed of under section 14, 15 or 16 may be tried by the Summary Court, constituted as provided in sub-section (2). (2) A Summary Court shall consist of a Magistrate of the first class appointed by the District Magistrate, sitting with the Controller or a gazetted officer of the Force nominated by him and a third person to be selected by the Provincial Government. The Magistrate so appointed shall be president of the Court and, in the event of any difference of opinion, the opinion of the majority shall prevail. | (6) An appeal from a sentence passed by a Summary Court may be made within thirty days of the sentence to the authority appointed by the Provincial Government" }

def cpf1965PayCapP10Text : StatutoryText :=
  { act := "Civil Pioneer Force Ordinance, 1965 (XXVII of 1965)"
    citation := "s. 19 proviso"
    pdfFile := civilPioneer1965Pdf
    pdfPage := 10
    verbatim := "(d) all pay and allowances which may be forfeited under section 14 or 15; (e) any deduction from pay which may be ordered under clause (b) of section 20; (f) any sum required to defray any expenditure incurred as a consequence of misconduct by him or to make good any loss of, or of damage or destruction done by him to, any clothes, tools or equipment or to any building or property: Provided that the total deductions from the pay and allowances of any person under clauses (d) to (f) shall not in any one month exceed one-half of his pay and allowances for that month." }

/-- Section 18(2): 3-member Summary Court (1st Class Magistrate president + Controller/nominee +
Provincial Government nominee), majority prevails. -/
def cpf1965SummaryCourtSize : Nat := 3

/-- Section 18(6): appeal from Summary Court sentence due within 30 days of sentence. The appeal
lies to the authority appointed by the Provincial Government, not to a court, so the Limitation
Act, 1908 s. 29(2) overlay does not extend this clock. -/
def cpf1965SummaryAppealTimely (sentenceDay appealDay : Nat) : Bool :=
  withinWindow sentenceDay appealDay 30

/-- Section 19 proviso: total monthly pay deductions under clauses `(d)` to `(f)` must not exceed
one-half (`1/2`) of monthly pay and allowances, i.e. `2 * deduction ≤ monthlyPay` (so a zero
deduction from zero pay is lawful; clauses `(a)` to `(c)` — desertion/AWOL/custody/offence-induced
sickness — lie outside the half-pay cap). -/
def cpf1965MonthlyDToFDeductionLawful (clausesDToFDeductionRs monthlyPayRs : Nat) : Bool :=
  decide (2 * clausesDToFDeductionRs ≤ monthlyPayRs)

/-- **Civil Pioneer Force Ordinance 1965 ss. 18–19 Summary Court 30-day appeal & half-pay cap.** -/
theorem cpf1965_summary_court_appeal_and_half_pay_cap (t : Nat) :
    cpf1965SummaryCourtSize = 3 ∧
    cpf1965SummaryAppealTimely t (t + 30) = true ∧
    cpf1965SummaryAppealTimely t (t + 31) = false ∧
    cpf1965MonthlyDToFDeductionLawful 500 1000 = true ∧
    cpf1965MonthlyDToFDeductionLawful 501 1000 = false ∧
    cpf1965MonthlyDToFDeductionLawful 0 0 = true ∧
    cpf1965MonthlyDToFDeductionLawful 1 0 = false := by
  have h30 := withinWindow_boundary t 30
  exact ⟨rfl, h30.1, h30.2, rfl, rfl, rfl, rfl⟩

/-! ## 6. Naval Armament Act, 1923 (VII of 1923)

*Critical primary-source verification:* The official Pakistan Code title is singular (`"Naval
Armament Act, 1923"`, printing `"ACT No. VII or 1923"` on p. 2). Originally enacted for the 1922
Washington Naval Treaty, it was amended by Act II of 1937 to implement the **London Naval Treaty
signed 25th March, 1936** (`s. 2(c)`), and **THE SCHEDULE (former Washington Treaty warship
tonnage/calibre restrictions) was REPEALED by Act II of 1937, s. 6** (p. 6). Accordingly, no
numeric warship tonnage or gun-calibre limits appear in the operative Pakistan Code PDF. -/

def naval1923TreatyP2Text : StatutoryText :=
  { act := "Naval Armament Act, 1923 (VII of 1923)"
    citation := "Title, ss. 1(2), 2(c), 3(a)"
    pdfFile := navalArmament1923Pdf
    pdfPage := 2
    verbatim := "THE NAVAL ARMAMENT ACT, 1923 ACT No. VII or | (2) It extends to the whole of Pakistan. | “the Treaty” means the Treaty for the Limitation of Naval Armament and for the Exchange of Information concerning Naval Construction signed in London on behalf of His Majesty on the twenty-fifth day of March, 1936. | 3. Restriction on building or equipping vessels of war.___No person shall, except under and in accordance with the conditions of a licence granted under this Act, ___ (a) build any vessel of war, or alter, arm or equip any ship so as to adapt her for use as a vessel of war; or" }

def naval1923LicenceAndS5P3Text : StatutoryText :=
  { act := "Naval Armament Act, 1923 (VII of 1923)"
    citation := "ss. 4(1), 5(1)–(3), 6"
    pdfFile := navalArmament1923Pdf
    pdfPage := 3
    verbatim := "4. Licences.___(1) A licence under this Act for any of the purposes specified in section 3 may be granted by the Federal Government, and shall not be refused unless it appears to the Federal Government that such refusal is necessary for the purpose of securing the observance of the obligations imposed by the Treaty; | 5. Offences against the Act.___(1) If any person contravenes any of the provisions, of section 3 or fails to comply with the provisions of sub-section (3) of section 4, he shall be punishable with imprisonment for a term which may extend to two years, or with fine which may extend to one thousand rupees, or with both. (2) Where an offence punishable under sub-section (1) has been committed by a company or corporation, every director and manager of such company or corporation shall be punishable thereunder unless he proves that the act constituting the offence took place without his knowledge and consent. (3) Nothing contained in section 517 or section 518 or section 520 of the Code of Criminal Procedure, 1898 (V of 1898), shall be deemed to authorise the destruction or confiscation under the order of any Criminal Court of any ship which is liable to forfeiture under this Act or of any part of such ship. 6. Liability of ships to forfeiture.___Any ship which has been, either wholly or partly, built, altered, armed, or equipped as a vessel of war in Pakistan in contravention of section 3, * * * shall, if found in Pakistan, be liable to forfeiture under this Act." }

/-- Section 2(c): operative treaty date — 25 March 1936 London Naval Treaty. -/
def naval1923LondonTreatyDate : GregorianDate := GregorianDate.mk 1936 3 25

/-- Section 4(1): a s. 3 licence shall NOT be refused unless necessary for securing observance
of the Treaty's obligations. -/
def naval1923LicenceRefusalLawful (necessaryForTreatyObservance : Bool) : Bool :=
  necessaryForTreatyObservance

/-- Section 5(1): contravention of s. 3 or s. 4(3) (`≤ 2 yr`, or `≤ Rs. 1,000`, or both). -/
def naval1923S5Band : SentenceBand :=
  { termUnit := .years, minTerm := 0, maxTerm := 2, minFineRs := 0, maxFineRs := some 1000,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- Section 5(2): corporate director/manager escapes vicarious liability ONLY by proving BOTH
absence of knowledge AND absence of consent. -/
def naval1923CorporateOfficerLiable (provedWithoutKnowledge provedWithoutConsent : Bool) : Bool :=
  !(provedWithoutKnowledge && provedWithoutConsent)

/-- Section 5(3): Criminal Court confiscation/destruction under CrPC ss. 517, 518, or 520 is
barred for any ship liable to forfeiture under this Act. -/
def naval1923CrPCConfiscationPermitted (liableToForfeitureUnderAct : Bool) : Bool :=
  !liableToForfeitureUnderAct

/-- **Naval Armament Act 1923 ss. 2–5 1936 London Treaty date, licence-refusal constraint,
s. 5 sentencing band, and conjunctive knowledge+consent corporate defence.** -/
theorem naval1923_treaty_licence_and_s5_rules :
    naval1923LondonTreatyDate.isValid = true ∧
    naval1923LicenceRefusalLawful true = true ∧
    naval1923LicenceRefusalLawful false = false ∧
    sentenceWithinBand naval1923S5Band 2 .rigorous 1000 = true ∧
    sentenceWithinBand naval1923S5Band 3 .simple 0 = false ∧
    sentenceWithinBand naval1923S5Band 0 .simple 1001 = false ∧
    naval1923CorporateOfficerLiable true true = false ∧
    naval1923CorporateOfficerLiable true false = true ∧
    naval1923CorporateOfficerLiable false true = true ∧
    naval1923CrPCConfiscationPermitted true = false ∧
    naval1923CrPCConfiscationPermitted false = true := by
  decide +kernel

def naval1923SeizureP4Text : StatutoryText :=
  { act := "Naval Armament Act, 1923 (VII of 1923)"
    citation := "ss. 7(3), 8(4) 1st proviso"
    pdfFile := navalArmament1923Pdf
    pdfPage := 4
    verbatim := "(3) The Federal Government shall, within thirty days of the seizure, either cause the ship to be released or make or cause to be made, in the manner, hereinafter provided, an application for the forfeiture thereof, and may make such orders for the temporary disposal of the ship as it thinks suitable. | Provided that, where any person having an interest in the ship proves to the satisfaction of the Court that he has not abetted, or connived at, or by his negligence facilitated, in any way, a contravention of section 3 in respect of the ship, and such ship has not been built as a vessel of war, it may pass such other order as it thinks fit in respect of the ship or, if it be sold, of the sale proceeds thereof:" }

def naval1923AppealAndS11P5Text : StatutoryText :=
  { act := "Naval Armament Act, 1923 (VII of 1923)"
    citation := "ss. 8(4) 2nd proviso, 8(5), 10, 11(1)–(2)"
    pdfFile := navalArmament1923Pdf
    pdfPage := 5
    verbatim := "Provided further, that in no case shall any ship which has been altered, armed or equipped as a vessel of war be released until it has been restored, to the satisfaction of the Federal Government, to such condition as not to render it liable to forfeiture under this Act. (5) The Federal Government or any person aggrieved by any order of a Court, other than a High Court, under this section may, within three months of the date of such order, appeal to the High Court. | 10. Special proof of relevant facts.___If, in any trial, appeal or other proceeding under the foregoing provisions of this Act, any question arises as to whether a ship is a vessel of war or whether any alteration, arming or equipping of a ship is such as to adapt it for use as a vessel of war, the question shall be referred to and determined by the Federal Government, whose decision shall be final and shall not be questioned in any Court. 11. Penalties for proceeding to sea after seizure.___(1) Where a ship which has been seized or detained under section 7 or section 8 and has not been released by competent authority under this Act proceeds to sea the master of the ship shall be punishable with fine which may extend to one thousand rupees, and the owner and any person who sends the ship to sea shall be likewise so punishable unless such owner or person proves that the offence was committed without his knowledge and consent. (2) Where any ship so proceeding to sea takes to sea, when on board thereof in the execution of his duty, any officer empowered by this Act to seize and detain the ship, the owner and master shall further each be liable, on the order of the Court trying an offence punishable under sub-section (1), to pay all the expenses of and incidental to such officer being taken to sea, and shall further be punishable with fine which may extend to one hundred rupees for every day until such officer returns or until such time as would enable him after leaving the ship to return to the port from which he was taken." }

def naval1923TrialAndScheduleP6Text : StatutoryText :=
  { act := "Naval Armament Act, 1923 (VII of 1923)"
    citation := "ss. 13, 14, The Schedule [Repealed]"
    pdfFile := navalArmament1923Pdf
    pdfPage := 6
    verbatim := "13. Courts by which and conditions subject to which offences may be tried.___No Court inferior to that of a * * * Magistrate of the first class shall proceed to the trial of any offence punishable under this Act, and no Court shall proceed to the trial of any such offence except on complaint made by, or under authority from, the Federal Government. 14. Indemnity.___No prosecution, suit or other legal proceeding shall lie against any person for anything in good faith done or intended to be done under this Act. _______ THE SCHEDULE Repealed" }

/-- Section 7(3): Federal Government must release the seized ship OR apply for forfeiture within
30 days of seizure. -/
def naval1923SeizureActionTimely (seizureDay actionDay : Nat) : Bool :=
  withinWindow seizureDay actionDay 30

/-- Section 8(4) first proviso: innocent-interest alternative order is available ONLY if the
claimant proves no abetment/connivance/negligence AND the ship was NOT built as a vessel of war. -/
def naval1923InnocentInterestReliefEligible (innocentOfContravention builtAsVesselOfWar : Bool) :
    Bool :=
  innocentOfContravention && !builtAsVesselOfWar

/-- Section 8(4) second proviso: an altered/armed/equipped ship may NEVER be released until
restored to non-forfeitable condition to the Federal Government's satisfaction. -/
def naval1923AlteredShipReleasePermitted (restoredToFederalSatisfaction : Bool) : Bool :=
  restoredToFederalSatisfaction

/-- Section 8(5): High Court appeal from a non-High-Court competent court forfeiture order must
be filed within 3 months of the order. Being an appeal to a court, it is the one clock in this
module to which the Limitation Act, 1908 ss. 4, 12, 29(2) overlay applies
(`withinSpecialLimitationWindow`). `orderMonth`/`appealMonth` are trigger-anchored month indices
(`appealMonth = ceilUnitIndex orderMonth completedMonths extraDays`). -/
def naval1923ForfeitureAppealTimely (orderMonth appealMonth : Nat) : Bool :=
  withinWindow orderMonth appealMonth 3

/-- Section 11(1): proceeding to sea after seizure without release — fine-only `≤ Rs. 1,000`. -/
def naval1923S11Sub1Band : SentenceBand :=
  { termUnit := .days, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 1000,
    reqKind := .eitherDescription, mode := .fineOnly }

/-- Section 11(1)–(2): taking an empowered seizing officer to sea — base fine `≤ Rs. 1,000`
plus continuing fine `≤ Rs. 100/day` until the officer returns (or could return) to original port. -/
def naval1923S11Sub2FineValid (baseFineRs perDayFineRs daysUntilReturn : Nat) : Bool :=
  continuingDailyFineValid baseFineRs 1000 perDayFineRs 100 daysUntilReturn

/-- Section 13: trial requires BOTH a court not inferior to that of a Magistrate of the first
class (first-class Magistrate or superior criminal court) AND a complaint made by or under
authority from the Federal Government. -/
def naval1923TrialJurisdictionValid (court : CriminalCourtTier) (hasFederalComplaint : Bool) :
    Bool :=
  courtNotInferiorToFirstClassMagistrate court && hasFederalComplaint

/-- The Schedule (former Washington Treaty tonnage/calibre restrictions) was repealed by Act II
of 1937 s. 6 (p. 6). -/
def naval1923ScheduleRepealedByActIIOf1937 : Bool := true

/-- **Naval Armament Act 1923 ss. 7–13 30-day seizure clock, 3-month appeal, continuing daily
fine ceiling, trial gate, and repealed Schedule.** -/
theorem naval1923_seizure_appeal_continuing_fine_and_schedule (t days : Nat) :
    naval1923SeizureActionTimely t (t + 30) = true ∧
    naval1923SeizureActionTimely t (t + 31) = false ∧
    naval1923InnocentInterestReliefEligible true false = true ∧
    naval1923InnocentInterestReliefEligible true true = false ∧
    naval1923AlteredShipReleasePermitted false = false ∧
    naval1923ForfeitureAppealTimely t (t + 3) = true ∧
    naval1923ForfeitureAppealTimely t (t + 4) = false ∧
    naval1923S11Sub2FineValid 1000 100 10 = true ∧
    naval1923S11Sub2FineValid 1000 101 10 = false ∧
    naval1923S11Sub2FineValid 1000 0 10 = false ∧
    (∀ b p, naval1923S11Sub2FineValid b p days = true → b + p * days ≤ 1000 + 100 * days) ∧
    naval1923TrialJurisdictionValid .magistrateFirstClass true = true ∧
    naval1923TrialJurisdictionValid .superiorCourt true = true ∧
    naval1923TrialJurisdictionValid .magistrateFirstClass false = false ∧
    naval1923TrialJurisdictionValid .magistrateSecondClass true = false ∧
    naval1923ScheduleRepealedByActIIOf1937 = true := by
  have h30 := withinWindow_boundary t 30
  have h3 := withinWindow_boundary t 3
  refine ⟨h30.1, h30.2, rfl, rfl, rfl, h3.1, h3.2, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro b p h
  exact continuingDailyFineValid_total_bound h

/-! ## 7. Enemy Agents Ordinance, 1943 (I of 1943)

*Statutory note:* Section 3 prescribes **mandatory death only** (not life imprisonment or 10 years).
Joined ordinary offences tried together under s. 4(2) may attract other sentences authorised by law
(s. 8), triggering mandatory High Court Judge review under s. 9(1)(a) for **death** or
**transportation for life** (construed as imprisonment for life under PPC s. 53A / Law Reforms
Ordinance, 1972). -/

def ea1943ScopeAndDeathP2Text : StatutoryText :=
  { act := "Enemy Agents Ordinance, 1943 (I of 1943)"
    citation := "ss. 1(2), 2(a)–(b), 3"
    pdfFile := enemyAgents1943Pdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan and applies also__ (i) to all citizens of Pakistan and persons in the service of Government wherever they may be; and (ii) to persons on board any ship or aircraft registered in Pakistan. | (a) “enemy” means any State at war with Pakistan ; (b) “enemy agent” means a person, not operating as a member of an enemy armed force, who is employed by, or works for, or acts on instructions received from, the enemy. 3. Penalty for aiding the enemy. Whoever is an enemy agent, or, with intent to aid the enemy, does, or attempts or conspires with any other person to do, any act which is designed or likely to give assistance to the naval, military or air operations of the enemy or to impede the naval, military or air operations of the Armed Forces of Pakistan or the forces of a foreign power allied with Pakistan * * * or to endanger life, shall be punishable with death." }

/-- Section 2(b): an `"enemy agent"` must NOT be operating as a member of an enemy armed force
(uniformed enemy combatants are excluded) and must be employed by, work for, or act on
instructions from a State at war with Pakistan. -/
def ea1943IsEnemyAgent (operatingAsEnemyArmedForceMember employedOrInstructedByEnemy : Bool) :
    Bool :=
  !operatingAsEnemyArmedForceMember && employedOrInstructedByEnemy

inductive Ea1943SentenceKind where
  | death
  | transportationForLife
  | imprisonmentTerm (years : Nat)
  deriving DecidableEq, Repr

/-- Section 3: mandatory punishment is **death only** (not imprisonment for life or a term). -/
def ea1943S3SentenceLawful (s : Ea1943SentenceKind) : Bool :=
  s == .death

/-- **Enemy Agents Ordinance 1943 ss. 2–3 enemy-agent exclusion and mandatory death penalty.** -/
theorem ea1943_enemy_agent_and_mandatory_death :
    ea1943IsEnemyAgent false true = true ∧
    ea1943IsEnemyAgent true true = false ∧
    ea1943S3SentenceLawful .death = true ∧
    ea1943S3SentenceLawful .transportationForLife = false ∧
    ea1943S3SentenceLawful (.imprisonmentTerm 10) = false := by
  decide +kernel

def ea1943CutoffAndJudgeP3Text : StatutoryText :=
  { act := "Enemy Agents Ordinance, 1943 (I of 1943)"
    citation := "ss. 4(1), 5(1), 8"
    pdfFile := enemyAgents1943Pdf
    pdfPage := 3
    verbatim := "4. Offences triable under this Ordinance.__(1) Any offence punishable under section 3 committed at any time after the 2nd day of September, 1939, whether committed before or after the commencement of this Ordinance, shall be triable under the provisions of this Ordinance. | 5. Appointment and jurisdiction of Special Judges.__(1) For the trial of offences punishable under section 3, the Federal Government may appoint as Special Judges, having jurisdiction throughout Pakistan, any persons who have acted for a period of not less than two years in the exercise of the powers of a Sessions Judge or an Assistant Sessions Judge under the Code of Criminal Procedure, 1898 (V of 1898). | 8. Sentences by Special Judges. A Special Judge may pass any sentence authorised by law." }

def ea1943ReviewP4Text : StatutoryText :=
  { act := "Enemy Agents Ordinance, 1943 (I of 1943)"
    citation := "s. 9(1)(a)–(b)"
    pdfFile := enemyAgents1943Pdf
    pdfPage := 4
    verbatim := "(a) a person convicted is sentenced to death, or to transportation for life, or (b) though no person is so sentenced, the Special Judge certifies that in his opinion the case has involved questions of special difficulty, whether of law or fact, or is one which for any other reason ought properly to be reviewed, the proceedings shall be submitted for review by a person appointed in this behalf by the Federal Government, which person shall be chosen from the Jugdes of a High Court in Pakistan, and the decision of that person shall be final." }

/-- Section 4(1): retrospective date cutoff — strictly after 2 September 1939. -/
def ea1943RetrospectiveCutoff : GregorianDate := GregorianDate.mk 1939 9 2

def ea1943OffenceDateTriable (d : GregorianDate) : Bool :=
  d.isValid && GregorianDate.lt ea1943RetrospectiveCutoff d

/-- Section 5(1): Special Judge must have acted for `≥ 2` years exercising the powers of a
Sessions Judge or Assistant Sessions Judge under CrPC 1898. -/
def ea1943SpecialJudgeQualified (actedAsSessionsOrAsstSessions : Bool) (yearsActed : Nat) : Bool :=
  actedAsSessionsOrAsstSessions && decide (2 ≤ yearsActed)

/-- Section 9(1): mandatory review by a Federal-Govt-appointed High Court Judge (note `"Jugdes"`
misprint on p. 4) is triggered ONLY by (a) sentence of death or transportation for life (construed
as imprisonment for life under PPC s. 53A / Law Reforms Ord. 1972), OR (b) Special Judge
certificate of special difficulty / review propriety (NOT merely a 7-year or 10-year sentence on
a joined s. 4(2) offence without certification). -/
def ea1943MandatoryReviewTriggered (s : Ea1943SentenceKind) (specialJudgeCertified : Bool) : Bool :=
  match s with
  | .death                 => true
  | .transportationForLife => true
  | .imprisonmentTerm _    => specialJudgeCertified

/-- **Enemy Agents Ordinance 1943 ss. 4, 5, 9 retrospective cutoff, 2-year Sessions qualification,
and exact mandatory review triggers.** -/
theorem ea1943_cutoff_judge_qual_and_review_trigger :
    ea1943OffenceDateTriable (GregorianDate.mk 1939 9 2) = false ∧
    ea1943OffenceDateTriable (GregorianDate.mk 1939 9 3) = true ∧
    ea1943OffenceDateTriable (GregorianDate.mk 1939 9 31) = false ∧
    ea1943SpecialJudgeQualified true 1 = false ∧
    ea1943SpecialJudgeQualified true 2 = true ∧
    ea1943SpecialJudgeQualified false 10 = false ∧
    ea1943MandatoryReviewTriggered .death false = true ∧
    ea1943MandatoryReviewTriggered .transportationForLife false = true ∧
    ea1943MandatoryReviewTriggered (.imprisonmentTerm 7) false = false ∧
    ea1943MandatoryReviewTriggered (.imprisonmentTerm 7) true = true := by
  decide +kernel

def ea1943OusterP5Text : StatutoryText :=
  { act := "Enemy Agents Ordinance, 1943 (I of 1943)"
    citation := "ss. 13(2), 14, 14A(1)"
    pdfFile := enemyAgents1943Pdf
    pdfPage := 5
    verbatim := "(2) Where a plea is required in answer to a charge from an accused whose attendance has been dispensed with under sub-section (1), such accused shall be deemed not to plead guilty. | 14. Exclusion of interference of other Courts. Notwithstanding the provisions of the Code of Criminal Procedure, 1898 (V of 1898), or of any other law for the time being in force, or of anything having the force of law by whatsoever authority made or done, there shall be no appeal from any order or sentence made or passed by a Special Judge, or a reviewing Judge under this Ordinance and, save as provided in this Ordinance, no Court shall have authority to revise such order or sentence or to transfer any case from the Court of a Special Judge, or to make any order under section 491 of the Code of Criminal Procedure, 1898 (V of 1898), or have any jurisdiction of any kind in respect of any proceedings under this Ordinance. 14A. Copies of proceedings.__(1) Notwithstanding the provisions of the Code of Criminal Procedure, 1898 (V of 1898), or of any other law for the time being in force, or of anything having the force of law by whatsoever authority made or done, no person other than the accused or his pleader shall be entitled to be furnished with a copy of any part of the records of, or of any document relating to, any proceedings under this Ordinance." }

def ea1943CopyReturnAndS16P6Text : StatutoryText :=
  { act := "Enemy Agents Ordinance, 1943 (I of 1943)"
    citation := "ss. 14A(2)–(3), 16"
    pdfFile := enemyAgents1943Pdf
    pdfPage := 6
    verbatim := "(2) Any such copy furnished to the accused or his pleader shall be kept by the person to whom it was furnished in his personal custody, and it shall be an offence punishable under section 16 for that person to show it to any person other than his pleader or his client as the case may be, or to divulge its contents except in the course of the proceedings for the purpose of which is was obtained. (3) Any such copy shall be returned to the authority from which it was obtained within ten days of the conclusion of the proceedings for the purpose of which it was furnished, and any failure so to do shall be punishable with the punishment provided for an offence under section 16. | 16. Disclosure of information relating to proceedings under this Ordinance. Any person who, without the previous authorisation of the Federal Government, discloses or publishes any information with respect to any proceedings or with respect to any person proceeded against under this Ordinance, shall be punishable with imprisonment for a term which may extend to two years or with fine or with both." }

/-- Section 14A(3): copy of proceedings furnished to accused or pleader must be returned within
10 days of conclusion of proceedings, failing which s. 16 punishment applies. -/
def ea1943CopyReturnTimely (conclusionDay returnDay : Nat) : Bool :=
  withinWindow conclusionDay returnDay 10

/-- Section 14A(1): only the accused or his pleader is entitled to copies of proceedings. -/
def ea1943CopyEntitled (isAccused isAccusedPleader : Bool) : Bool :=
  isAccused || isAccusedPleader

/-- Section 14 statutory bar of appeal, revision, transfer, and CrPC s. 491 habeas corpus
(constitutional overlay: sub-constitutional ouster cannot displace High Court constitutional
jurisdiction under Constitution Art. 199). -/
def ea1943StatutoryAppealOrCrPC491Permitted : Bool := false

/-- Section 16 (and s. 14A(2)–(3)): unauthorized disclosure / copy retention — imprisonment
`≤ 2` years, OR **uncapped fine** (`maxFineRs = none`; General Clauses Act, 1897 s. 25 + PPC
s. 63 non-excessiveness governs), OR both. -/
def ea1943S16Band : SentenceBand :=
  { termUnit := .years, minTerm := 0, maxTerm := 2, minFineRs := 0, maxFineRs := none,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- **Enemy Agents Ordinance 1943 ss. 14–16 10-day copy-return clock, uncapped fine under
GCA s. 25 / PPC s. 63, and ouster bar.** -/
theorem ea1943_copy_return_s16_and_ouster (t : Nat) :
    ea1943CopyReturnTimely t (t + 10) = true ∧
    ea1943CopyReturnTimely t (t + 11) = false ∧
    ea1943CopyEntitled true false = true ∧
    ea1943CopyEntitled false false = false ∧
    ea1943StatutoryAppealOrCrPC491Permitted = false ∧
    ea1943S16Band.maxFineRs = none ∧
    sentenceWithinBand ea1943S16Band 2 .rigorous 100000 = true ∧
    sentenceWithinBand ea1943S16Band 3 .simple 0 = false ∧
    sentenceWithinBand ea1943S16Band 0 .simple 0 = false := by
  have h10 := withinWindow_boundary t 10
  exact ⟨h10.1, h10.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 8. War Injuries Ordinance, 1941 (VII of 1941) -/

def wi1941DefsP3Text : StatutoryText :=
  { act := "War Injuries Ordinance, 1941 (VII of 1941)"
    citation := "s. 2(4), 2(7)"
    pdfFile := warInjuries1941Pdf
    pdfPage := 3
    verbatim := "(4) “gainfully occupied person” means a person who is engaged in any trade, business, profession, office, employment or vocation and is wholly or substantially dependent thereon for a livelihood, or a person who, though temporarily unemployed is normally so engaged and dependent; | “war service injury”, in relation to a civil defence volunteer, means any physical injury shown to the satisfaction of the Federal Government or other authority authorised to make payments under a scheme to have arisen out of and in the course of the performance by the volunteer of his duties as a member of the civil defence organisation to which he belonged at the time the injury was sustained, and (except in the case of a war injury) not to have arisen out of and in the course of his employment in any other capacity: Provided that before being so satisfied the Federal Government or other authority authorised to make payments under a scheme shall have received from the civil defence organisation of which the volunteer concerned was a member at the time the injury was sustained, a report, by an officer of the organisation authorised by the Federal Government to make such reports, about the injury in question." }

def wi1941SchemeP4Text : StatutoryText :=
  { act := "War Injuries Ordinance, 1941 (VII of 1941)"
    citation := "ss. 3(1)–(2), 3(6), 4(1)"
    pdfFile := warInjuries1941Pdf
    pdfPage := 4
    verbatim := "(a) war injuries sustained by gainfully occupied persons (with such exceptions, if any, as may be specified in the scheme) and by persons of such other classes as may be so specified; and (b) war service injuries sustained by civil defence volunteers. | (a) payments by way of temporary allowance, which shall be payable only so long as the person injured is incapacitated for work by the injury and has not received any such payment as is mentioned in clause (b); (b) payments otherwise than by way of temporary allowance, which shall be payable only where the injury causes serious and prolonged disablement or death; | (6) Any decision of the Federal Government or other authority empowered to make payments under a scheme as to the making, refusal or amount, or as to the continuance or discontinuance, of a payment under a scheme may be varied from time to time by a subsequent decision of the Federal Government or such authority as the case may be, but save in so far as it is so varied shall be final and conclusive." }

/-- Section 2(4): gainfully occupied person includes someone temporarily unemployed if normally
engaged in a trade/employment and wholly or substantially dependent thereon for livelihood. -/
def wi1941GainfullyOccupied (currentlyEngagedAndDependent tempUnemployedNormallyDependent : Bool) :
    Bool :=
  currentlyEngagedAndDependent || tempUnemployedNormallyDependent

/-- Section 2(7) & proviso: civil defence volunteer `"war service injury"` requires arising out
of CD duties, NOT arising out of other employment (except where it is also a war injury), AND
receipt of a report from a Federal-Govt-authorized officer of that civil defence organisation. -/
def wi1941WarServiceInjuryQualifies (isCDVolunteer aroseFromCDDuties isWarInjury
    aroseFromOtherEmployment hasAuthorizedOfficerReport : Bool) : Bool :=
  isCDVolunteer && aroseFromCDDuties && (isWarInjury || !aroseFromOtherEmployment) &&
    hasAuthorizedOfficerReport

/-- Section 3(2)(a)–(b): temporary allowance is mutually exclusive with receiving a permanent
(serious-and-prolonged disablement or death) payment under clause `(b)`. -/
def wi1941TemporaryAllowancePayable (incapacitatedForWork receivedClauseBPayment : Bool) : Bool :=
  incapacitatedForWork && !receivedClauseBPayment

def wi1941PermanentPaymentEligible (seriousAndProlongedDisablement died : Bool) : Bool :=
  seriousAndProlongedDisablement || died

/-- **War Injuries Ordinance 1941 ss. 2–3 injury qualification, CD officer report gate, and
temporary vs. permanent allowance mutual exclusion.** -/
theorem wi1941_injury_scope_and_allowance_exclusivity :
    wi1941GainfullyOccupied false true = true ∧
    wi1941WarServiceInjuryQualifies true true false false true = true ∧
    wi1941WarServiceInjuryQualifies true true false false false = false ∧
    wi1941WarServiceInjuryQualifies true true false true true = false ∧
    wi1941WarServiceInjuryQualifies true true true true true = true ∧
    wi1941TemporaryAllowancePayable true false = true ∧
    wi1941TemporaryAllowancePayable true true = false ∧
    wi1941PermanentPaymentEligible false false = false ∧
    wi1941PermanentPaymentEligible true false = true := by
  decide +kernel

def wi1941LiabilityAndSavingP5Text : StatutoryText :=
  { act := "War Injuries Ordinance, 1941 (VII of 1941)"
    citation := "ss. 4(1)(a)–(b), 4(2)"
    pdfFile := warInjuries1941Pdf
    pdfPage := 5
    verbatim := "(a) would be payable under the Workmen’s Compensation Act, 1923 (VIII of 1923); or (b) would, whether by virtue of any enactment or by virtue of any contract or at common law, be payable ⸻ (i) in the case of a war injury, by any person, or (ii) in the case of a war service injury sustained by a civil defence volunteer, by the employer of the volunteer, or by any person who has responsibility in connection with the volunteer’s duties as such or by any other civil defence volunteer, on the ground that the injury in question was attributable to some negligence, nuisance or breach of duty for which the person by whom the compensation or damages would be payable is responsible. (2) The failure to give a notice or make a claim or commence proceedings within the time required by any enactment shall not be a bar to the maintenance of proceedings in respect of any personal injury, if ⸻ (a) an application for a payment under a scheme has been duly made to the Federal Government or other authority empowered to make payments under the scheme in respect of the injury; and (b) the Court or other authority before which the proceedings are brought is satisfied that the said application was made in the reasonable belief that the injury was such that a payment could be made under the scheme; and (c) the Federal Government or other authority empowered to make payments under the scheme certifies that the application was rejected, or that payments made in pursuance of the application, were discontinued, on the ground that the injury was not such an injury; and (d) the proceedings are commenced within one month from the date of the said certificate." }

def wi1941PenaltiesAndS7P6Text : StatutoryText :=
  { act := "War Injuries Ordinance, 1941 (VII of 1941)"
    citation := "ss. 5(2), 5A(2), 6, 7"
    pdfFile := warInjuries1941Pdf
    pdfPage := 6
    verbatim := "he shall be punishable with fine which may extend to three hundred rupees. | (2) If any person fails to comply when so required with the provisions of this section he shall be punishable with fine which may extend to one thousand rupees. 6. Penalty for false statement.-Any person, who for the purpose of obtaining a payment or grant under a scheme either for himself or for any other person, knowingly makes any untrue statement or untrue representation, shall be punishable with imprisonment for a term which may extend to three months. 7. Assignment or charges to be void.-Any assignment of, or charge on, and any agreement to assign or charge any payment awarded or to be awarded under a scheme shall be void, and, on the insolvency of any person to whom such a payment has been awarded, the payment shall not pass to any trustee or other person acting on behalf of the creditors." }

inductive Wi1941InjuryKind where
  | warInjury
  | warServiceInjury
  deriving DecidableEq, Repr

inductive Wi1941ClaimKind where
  | workmensCompensation1923
  | negligenceNuisanceOrBreachOfDuty
  deriving DecidableEq, Repr

/-- Section 4(1): bars Workmen's Compensation Act, 1923 claims for both injury types; bars
negligence/nuisance/breach-of-duty claims against **any person** for a war injury, and against
employer / CD-duty-responsible person / fellow CD volunteer for a war service injury. -/
def wi1941LiabilityBarred (inj : Wi1941InjuryKind) (claim : Wi1941ClaimKind)
    (defendantInProtectedCDClass : Bool) : Bool :=
  match claim with
  | .workmensCompensation1923 => true
  | .negligenceNuisanceOrBreachOfDuty =>
      match inj with
      | .warInjury        => true
      | .warServiceInjury => defendantInProtectedCDClass

/-- Section 4(2): 1-month limitation-saving bridge after rejection/discontinuance certificate
when all three statutory good-faith conditions `(a)–(c)` hold (`certMonth`/`suitMonth` are
trigger-anchored month indices: `suitMonth = ceilUnitIndex certMonth completedMonths extraDays`). -/
def wi1941LimitationSaved (dulyApplied reasonableBelief certifiedNotCovered : Bool)
    (certMonth suitMonth : Nat) : Bool :=
  dulyApplied && reasonableBelief && certifiedNotCovered && withinWindow certMonth suitMonth 1

/-- Section 5(2): default or false statement on earnings-information notice — fine-only `≤ Rs. 300`. -/
def wi1941S5EarningsBand : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 300,
    reqKind := .eitherDescription, mode := .fineOnly }

/-- Section 5A(2): hospital/dispensary manager failing to treat or keep records when ordered —
fine-only `≤ Rs. 1,000`. -/
def wi1941S5AHospitalBand : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 1000,
    reqKind := .eitherDescription, mode := .fineOnly }

/-- Section 6: knowingly making untrue statement to obtain scheme payment — **imprisonment-only**
`≤ 3` months (NO fine option; `maxFineRs = some 0`, since `none` would denote an uncapped PPC
s. 63 fine). -/
def wi1941S6FalseStatementBand : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 3, minFineRs := 0, maxFineRs := some 0,
    reqKind := .eitherDescription, mode := .imprisonmentOnly }

/-- Section 7: any assignment/charge on a scheme payment is void and passes to no insolvency trustee. -/
def wi1941AssignmentOrInsolvencyPassValid : Bool := false

/-- **War Injuries Ordinance 1941 ss. 4–7 tort immunity asymmetry, 1-month saving bridge,
three-tier penal bands (including imprisonment-only s. 6), and s. 7 assignment nullity.** -/
theorem wi1941_liability_saving_and_penalties (t : Nat) :
    wi1941LiabilityBarred .warInjury .negligenceNuisanceOrBreachOfDuty false = true ∧
    wi1941LiabilityBarred .warServiceInjury .negligenceNuisanceOrBreachOfDuty false = false ∧
    wi1941LiabilityBarred .warServiceInjury .negligenceNuisanceOrBreachOfDuty true = true ∧
    wi1941LiabilityBarred .warServiceInjury .workmensCompensation1923 false = true ∧
    wi1941LimitationSaved true true true t (t + 1) = true ∧
    wi1941LimitationSaved true true true t (t + 2) = false ∧
    wi1941LimitationSaved true false true t (t + 1) = false ∧
    sentenceWithinBand wi1941S5EarningsBand 0 .simple 300 = true ∧
    sentenceWithinBand wi1941S5EarningsBand 0 .simple 301 = false ∧
    sentenceWithinBand wi1941S5AHospitalBand 0 .simple 1000 = true ∧
    sentenceWithinBand wi1941S5AHospitalBand 0 .simple 1001 = false ∧
    sentenceWithinBand wi1941S6FalseStatementBand 3 .rigorous 0 = true ∧
    sentenceWithinBand wi1941S6FalseStatementBand 3 .simple 100 = false ∧
    sentenceWithinBand wi1941S6FalseStatementBand 0 .simple 100 = false ∧
    sentenceWithinBand wi1941S6FalseStatementBand 4 .simple 0 = false ∧
    wi1941S6FalseStatementBand.maxFineRs = some 0 ∧
    wi1941AssignmentOrInsolvencyPassValid = false := by
  have h1 := withinWindow_boundary t 1
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact z_and_intro rfl h1.1
  · show (true && withinWindow t (t + 2) 1) = false
    rw [h1.2]; rfl

/-! ## 9. The Vaccination Act, 1880 (XIII of 1880)

*Historical/repeal note:* Footnote 1 on p. 3 records that this Act "has been repealed in its
application to the Province of West Pakistan by West Pakistan Ordinance 27 of 1958, s. 16". Section
16 of that Ordinance is unqualified; the Ordinance's own extent (s. 1(2), as substituted in 1969)
excludes the Tribal Areas. Section 1 still names `"the district of Sylhet"`. -/

def vac1880ExtAndInocP4Text : StatutoryText :=
  { act := "Vaccination Act, 1880 (XIII of 1880)"
    citation := "ss. 3, 6"
    pdfFile := vaccination1880Pdf
    pdfPage := 4
    verbatim := "Any inhabitant of such municipality or part thereof who objects to such extension may within six weeks from the date of such publication, send his objection in writing to the Secretary to the Provincial Government, and the Provincial Government shall take such objection into consideration. When six weeks from the said publication have expired, the Provincial Government, If no such objections have been sent as aforesaid, or (when such objections have been so sent) if in its opinion they are insufficient, may by like notification effect the proposed extension. | 6. Prohibition of inoculation. In any local area to which the provisions of this Act apply, inoculation shall be prohibited; and Inoculated persons not to enter, without certificate, local area subject to Act. No person who has undergone inoculation shall enter such area before the lapse of forty days from the date of the operation, without a certificate from a medical practitioner, of such class as the Provincial Government may from time to time by written order authorize to grant such certificates, stating that such person is no longer likely to produce small-pox by contact or near approach." }

/-- Section 3: inhabitant's written objection to municipal extension due within 6 weeks (`42` days)
of Gazette publication; extension notification cannot take effect until 6 weeks have expired. -/
def vac1880ExtensionObjectionTimely (pubDay objDay : Nat) : Bool :=
  withinWindow pubDay objDay 42

def vac1880ExtensionOrderMature (pubDay orderDay : Nat) : Bool :=
  atLeastAfter pubDay orderDay 42

/-- Section 6: inoculated person barred from entering a local area under the Act before the
lapse of 40 days from inoculation unless holding a certificate from an authorized medical
practitioner (chronological guard `inocDay ≤ entryDay`). -/
def vac1880InoculatedEntryLawful (inocDay entryDay : Nat) (hasAuthorizedMedCert : Bool) : Bool :=
  decide (inocDay ≤ entryDay) && (hasAuthorizedMedCert || atLeastAfter inocDay entryDay 40)

/-- **Vaccination Act 1880 ss. 3 & 6 6-week (`42`-day) extension clock and 40-day inoculation
entry quarantine.** -/
theorem vac1880_extension_and_inoculation_quarantine (t : Nat) :
    vac1880ExtensionObjectionTimely t (t + 42) = true ∧
    vac1880ExtensionObjectionTimely t (t + 43) = false ∧
    vac1880ExtensionOrderMature t (t + 42) = true ∧
    vac1880ExtensionOrderMature t (t + 41) = false ∧
    vac1880InoculatedEntryLawful t (t + 39) false = false ∧
    vac1880InoculatedEntryLawful t (t + 39) true = true ∧
    vac1880InoculatedEntryLawful t (t + 40) false = true := by
  have hw := withinWindow_boundary t 42
  have ha42 := atLeastAfter_boundary t 42 (by decide +kernel)
  have ha40 := atLeastAfter_boundary t 40 (by decide +kernel)
  refine ⟨hw.1, hw.2, ha42.1, ha42.2, ?_, ?_, ?_⟩
  · show (decide (t ≤ t + 39) && (false || atLeastAfter t (t + 39) 40)) = false
    rw [decide_eq_true (z_le_add_right t 39)]; exact ha40.2
  · show (decide (t ≤ t + 39) && true) = true
    rw [decide_eq_true (z_le_add_right t 39)]; rfl
  · show (decide (t ≤ t + 40) && (false || atLeastAfter t (t + 40) 40)) = true
    rw [decide_eq_true (z_le_add_right t 40)]; exact ha40.1

def vac1880ChildAgeP5Text : StatutoryText :=
  { act := "Vaccination Act, 1880 (XIII of 1880)"
    citation := "s. 9"
    pdfFile := vaccination1880Pdf
    pdfPage := 5
    verbatim := "9. Unprotected children to be vaccinated. When any unprotected child, having attained the age of 6 months, has resided for a period of one month during the vaccination-season in any local area to which the provisions of this Act apply, and has not at the expiration of such period attained the age, if a boy, of fourteen years, and if a girl, of eight years, the parent or guardian of such child shall take it, or cause it be taken, to a vaccinator to be vaccinated, or send for vaccinator to vaccinate it." }

def vac1880InsusceptAndFeesP6Text : StatutoryText :=
  { act := "Vaccination Act, 1880 (XIII of 1880)"
    citation := "ss. 14, 15 2nd proviso, 16"
    pdfFile := vaccination1880Pdf
    pdfPage := 6
    verbatim := "14. Certificates of insusceptibility of successful vaccination. If the Superintendent of vaccination is of opinion that a child which has been three times unsuccessfully vaccinated is insusceptible of successful vaccination, he shall deliver to the parent or guardian of such child a certificate under his hand to that effect; and the parent or guardian shall thenceforth not be required to cause the child to be vaccinated. | and tenders to the vaccinator the amount of such fee, not exceeding one rupee, as may be fixed by such rules in this behalf, such child shall be so vaccinated. 16. No fee to be charged except by private vaccinator. No fee shall be charged by any vaccinator except a private vaccinator to the parent or guardian of any child for any of the duties imposed on such vaccinator by or under the provisions of this Act: Proviso. Provided that it shall be lawful for a vaccinator to accept a fee for vaccinating a child by request of the parent or guardian elsewhere than in the circle for which such vaccinator is appointed." }

inductive Vac1880ChildSex where
  | boy
  | girl
  deriving DecidableEq, Repr

/-- Section 9 upper age ceiling in completed months: boys `< 14` years (`168` months),
girls `< 8` years (`96` months). -/
def vac1880UpperAgeMonths : Vac1880ChildSex → Nat
  | .boy  => 14 * 12
  | .girl => 8 * 12

/-- Section 9 compulsory child-vaccination trigger: unprotected child, age `≥ 6` months,
resided `≥ 1` month during vaccination-season in the local area, and still strictly under the
sex-differentiated upper age ceiling (`< 14` yr boy / `< 8` yr girl). -/
def vac1880CompulsoryChildVaccination (unprotected : Bool)
    (ageMonths residenceMonthsInSeason : Nat) (sex : Vac1880ChildSex) : Bool :=
  unprotected && decide (1 ≤ residenceMonthsInSeason) &&
    inHalfOpenAgeRange ageMonths 6 (vac1880UpperAgeMonths sex)

/-- Section 14: insusceptibility certificate threshold — `≥ 3` unsuccessful vaccinations. -/
def vac1880InsusceptibilityEligible (failedVaccinations : Nat) : Bool :=
  decide (3 ≤ failedVaccinations)

/-- Section 15 2nd proviso: animal-lymph fee ceiling (`≤ Re. 1`). -/
def vac1880AnimalLymphFeeValid (feeRs : Nat) : Bool :=
  decide (feeRs ≤ 1)

/-- **Vaccination Act 1880 ss. 9, 14, 15 sex-differentiated age window (boy `< 14` yr vs.
girl `< 8` yr), 1-month residence gate, 3-failure insusceptibility, and Re. 1 lymph fee cap.** -/
theorem vac1880_age_window_and_insusceptibility :
    vac1880CompulsoryChildVaccination true 5 1 .boy = false ∧
    vac1880CompulsoryChildVaccination true 6 0 .boy = false ∧
    vac1880CompulsoryChildVaccination true 6 1 .boy = true ∧
    vac1880CompulsoryChildVaccination true 95 1 .girl = true ∧
    vac1880CompulsoryChildVaccination true 96 1 .girl = false ∧
    vac1880CompulsoryChildVaccination true 96 1 .boy = true ∧
    vac1880CompulsoryChildVaccination true 167 1 .boy = true ∧
    vac1880CompulsoryChildVaccination true 168 1 .boy = false ∧
    vac1880InsusceptibilityEligible 2 = false ∧
    vac1880InsusceptibilityEligible 3 = true ∧
    vac1880AnimalLymphFeeValid 1 = true ∧
    vac1880AnimalLymphFeeValid 2 = false := by
  decide +kernel

def vac1880PenaltiesP8Text : StatutoryText :=
  { act := "Vaccination Act, 1880 (XIII of 1880)"
    citation := "s. 22(a)–(d)"
    pdfFile := vaccination1880Pdf
    pdfPage := 8
    verbatim := "22. Punishment of offences. Whoever commits any of the undermentioned offences (that is to say):__ (a) violates the provisions of section six, (b) neglects without just excuse to obey an order made under section eighteen, (c) breaks any of the rules made under section nineteen or twenty, or (d) neglects without just cause to obey an order made under section eighteen after having been previously convicted of so neglecting to obey a similar order made in respect of the same child, shall be punished as follows (that is to say):- in the case of the offence mentioned in clause (a), with simple imprisonment for a term which may extend to three months, or with fine which may extend to two hundred rupees, or with both;" }

def vac1880PenaltiesP9Text : StatutoryText :=
  { act := "Vaccination Act, 1880 (XIII of 1880)"
    citation := "s. 22 (clauses (b), (c), (d))"
    pdfFile := vaccination1880Pdf
    pdfPage := 9
    verbatim := "in the case of the offences mentioned in clauses (b) and (c), with fine which may extend to fifty rupees; and in the case of the offence mentioned in clause (d), with simple imprisonment for a term which may extend to six months, or with fine which may extend to one thousand rupees, or with both." }

/-- Section 22(a): violation of s. 6 inoculation prohibition / 40-day entry quarantine —
**simple imprisonment only** `≤ 3` months, or fine `≤ Rs. 200`, or both. -/
def vac1880S22aInoculationBand : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 3, minFineRs := 0, maxFineRs := some 200,
    reqKind := .simpleOnly, mode := .eitherOrBoth }

/-- Section 22(b)–(c): first-time neglect to obey s. 18 Magistrate order or breach of s. 19/20
rules — fine-only `≤ Rs. 50`. -/
def vac1880S22bcOrderOrRuleBand : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 50,
    reqKind := .simpleOnly, mode := .fineOnly }

/-- Section 22(d): repeat disobedience of s. 18 Magistrate order in respect of the same child
after previous conviction — **simple imprisonment only** `≤ 6` months, or fine `≤ Rs. 1,000`,
or both. -/
def vac1880S22dRepeatOrderBand : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 6, minFineRs := 0, maxFineRs := some 1000,
    reqKind := .simpleOnly, mode := .eitherOrBoth }

/-- **Vaccination Act 1880 s. 22 three-tier sentencing bands:** strict simple-imprisonment-only
guard rejects rigorous imprisonment across all tiers. -/
theorem vac1880_s22_three_tier_bands :
    sentenceWithinBand vac1880S22aInoculationBand 3 .simple 200 = true ∧
    sentenceWithinBand vac1880S22aInoculationBand 3 .rigorous 0 = false ∧
    sentenceWithinBand vac1880S22bcOrderOrRuleBand 0 .simple 50 = true ∧
    sentenceWithinBand vac1880S22bcOrderOrRuleBand 0 .simple 51 = false ∧
    sentenceWithinBand vac1880S22bcOrderOrRuleBand 1 .simple 0 = false ∧
    sentenceWithinBand vac1880S22dRepeatOrderBand 6 .simple 1000 = true ∧
    sentenceWithinBand vac1880S22dRepeatOrderBand 6 .rigorous 1000 = false ∧
    sentenceWithinBand vac1880S22dRepeatOrderBand 7 .simple 0 = false := by
  decide +kernel

/-! ## 10. West Pakistan Vaccination Ordinance, 1958 (W.P. Ord. XXVII of 1958)

*Primary-source drafting anomaly & repeal note:* Section 16(a) repeals the Vaccination Act, 1880
(XIII of 1880) in unqualified terms; the Ordinance's extent under s. 1(2) (substituted by W.P. Ord.
XVI of 1969 s. 2(2)) is the whole of the Province of West Pakistan except the Tribal Areas. In the
official Pakistan Code PDF, s. 2(f) is printed, as substituted by W.P. Ord. XVI of 1969 s. 3(iii),
with a **double negative**: `"who has not been protected from smallpox by having had that disease,
or by having not been successfully vaccinated"`, which read literally inverts the vaccinated-child
clause. -/

def wpVac1958DefsP2Text : StatutoryText :=
  { act := "West Pakistan Vaccination Ordinance, 1958 (W.P. Ord. XXVII of 1958)"
    citation := "ss. 1(2), 2(a), 2(f)"
    pdfFile := wpVaccination1958Pdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of the Province of West Pakistan, except the Tribal Areas. | ‘child’ means a person who has not completed the age of sixteen years; | “unprotected child” and “unprotected person” mean respectively a child or a person who has not been protected from smallpox by having had that disease, or by having not been successfully vaccinated, and who has not been certified" }

def wpVac1958InfantP3Text : StatutoryText :=
  { act := "West Pakistan Vaccination Ordinance, 1958 (W.P. Ord. XXVII of 1958)"
    citation := "s. 4(1)"
    pdfFile := wpVaccination1958Pdf
    pdfPage := 3
    verbatim := "4. (1) After an unprotected child has attained the age of six months and before the child is one year of age, the parent or guardian of such child shall take it or cause it to be taken to a vaccinator or any other person authorised by Government in this behalf, to be vaccinated, or send for a vaccinator, or other authorised person to vaccinate it." }

/-- Section 2(a): gender-neutral `"child"` means a person who has not completed age 16. -/
def wpVac1958IsChild (ageYears : Nat) : Bool :=
  decide (ageYears < 16)

/-- Intended legal meaning of s. 2(f) `"unprotected"`: neither had smallpox, nor successfully
vaccinated, nor certified insusceptible. -/
def wpVac1958UnprotectedIntended (hadSmallpox successfullyVaccinated certifiedInsusceptible : Bool) :
    Bool :=
  !hadSmallpox && !successfullyVaccinated && !certifiedInsusceptible

/-- **Literal reading of s. 2(f) as printed** (text substituted by W.P. Ord. XVI of 1969
s. 3(iii): `"not been protected from
smallpox by having had that disease, or by having not been successfully vaccinated"`): negating
`"having not been successfully vaccinated"` flips the vaccination branch to `successfullyVaccinated`,
contradicting `wpVac1958UnprotectedIntended` whenever `hadSmallpox = false ∧ certifiedInsusceptible = false`! -/
def wpVac1958UnprotectedLiteral1969Bug (hadSmallpox successfullyVaccinated
    certifiedInsusceptible : Bool) : Bool :=
  !hadSmallpox && successfullyVaccinated && !certifiedInsusceptible

/-- Section 4(1) (substituted by W.P. Ord. XVI of 1969 s. 5): gender-neutral infant primary
vaccination window `[6, 12)` months (no 1-month residence requirement). -/
def wpVac1958InfantCompulsory (unprotected : Bool) (ageMonths : Nat) : Bool :=
  unprotected && inHalfOpenAgeRange ageMonths 6 12

/-- **W.P. Vaccination Ordinance 1958 ss. 2 & 4 child `< 16` definition, infant `[6, 12)` month
window, and exact proof of the literal inversion produced by the s. 2(f) double negative as
printed.** -/
theorem wpVac1958_s2f_bug_and_infant_window :
    wpVac1958IsChild 15 = true ∧
    wpVac1958IsChild 16 = false ∧
    wpVac1958UnprotectedIntended false true false = false ∧
    wpVac1958UnprotectedLiteral1969Bug false true false = true ∧
    wpVac1958UnprotectedIntended false false false = true ∧
    wpVac1958UnprotectedLiteral1969Bug false false false = false ∧
    wpVac1958InfantCompulsory true 5 = false ∧
    wpVac1958InfantCompulsory true 6 = true ∧
    wpVac1958InfantCompulsory true 11 = true ∧
    wpVac1958InfantCompulsory true 12 = false := by
  decide +kernel

def wpVac1958RevacP4Text : StatutoryText :=
  { act := "West Pakistan Vaccination Ordinance, 1958 (W.P. Ord. XXVII of 1958)"
    citation := "ss. 9, 9-A, 9-B(1)"
    pdfFile := wpVaccination1958Pdf
    pdfPage := 4
    verbatim := "9. Certificate of insusceptibility.- If the Superintendent of Vaccination or any other officer authorised in this behalf by Government is of the opinion that a child which has been three times unsuccessfully vaccinated is insusceptible of successful vaccination, he shall deliver to the parent or guardian of such child a certificate under his hand to that effect and the parent or guardian shall thenceforth not be required to cause the child to be vaccinated. 9-A. Vaccination of un-protected persons._ Every un-protected person shall, within six months of the coming into force of the West Pakistan Vaccination (Amendment) Ordinance, 1969, get himself vaccinated by a vaccinator or other person authorised in this behalf by Government. 9-B. Periodic re-vaccination._ (1) Every child or other person who has been vaccinated and to whom a certificate of insusceptibility has not been granted under section 9, shall after three years of its or his last vaccination, and within sixty days of the expiry of the said period, get itself or himself re-vaccinated by a vaccinator or other person authorised in this behalf by Government." }

def wpVac1958PenaltiesP5Text : StatutoryText :=
  { act := "West Pakistan Vaccination Ordinance, 1958 (W.P. Ord. XXVII of 1958)"
    citation := "ss. 11, 13(1)–(2), 14"
    pdfFile := wpVaccination1958Pdf
    pdfPage := 5
    verbatim := "11. Fees.- No fee shall be charged by any vaccinator for vaccination: | 13. Report to the sub-Divisional Magistrate and punishment.- (1) If the notice delivered under the last preceding section is not complied with, the Superintendent of Vaccination or other person authorised under section 12 shall report the matter to a Magistrate of the first class who shall thereupon summon the person, parent or guardian to whom the notice was issued to comply with the notice within a time to be fixed by the Magistrate. (2) If such person, parent or guardian fails to comply with the orders of the Magistrate passed under sub-section (1), then the Magistrate may punish such person, parent or guardian with simple imprisonment for a term which may extend to three months or with fine which may extend to one hundred rupees, or with both. 14. Punishment.- Whoever commits a breach of the provisions of this Ordinance and the rules made thereunder shall be punished with simple imprisonment which may extend to three months, or with fine which may extend to one hundred rupees, or with both." }

def wpVac1958RepealP6Text : StatutoryText :=
  { act := "West Pakistan Vaccination Ordinance, 1958 (W.P. Ord. XXVII of 1958)"
    citation := "s. 16(a)"
    pdfFile := wpVaccination1958Pdf
    pdfPage := 6
    verbatim := "16. Repeal.- The following enactments are hereby repealed:__ (a) the Vaccination Act, 1880 (XIII of 1880);" }

/-- Section 9: insusceptibility threshold — `≥ 3` unsuccessful vaccinations. -/
def wpVac1958InsusceptibilityEligible (failedVaccinations : Nat) : Bool :=
  decide (3 ≤ failedVaccinations)

/-- Section 9-A: every unprotected person must be vaccinated within 6 months of commencement
of the 1969 Amendment Ordinance. -/
def wpVac1958AdultCatchupTimely (commencementMonth vacMonth : Nat) : Bool :=
  withinWindow commencementMonth vacMonth 6

/-- Section 9-B(1): periodic re-vaccination interval (3 years) and 60-day compliance window
following expiry of those 3 years (exempt if certified insusceptible under s. 9). -/
def wpVac1958RevacIntervalYears : Nat := 3

def wpVac1958PeriodicRevacTimely (threeYearExpiryDay revacDay : Nat)
    (certifiedInsusceptible : Bool) : Bool :=
  certifiedInsusceptible || withinWindow threeYearExpiryDay revacDay 60

/-- Section 11: strictly zero fee charged by any vaccinator. -/
def wpVac1958VaccinationFeeRs : Nat := 0

/-- Sections 13(2) & 14: uniform **simple imprisonment only** `≤ 3` months, or fine `≤ Rs. 100`,
or both (note s. 13 stale heading `"sub-Divisional Magistrate"` vs. body `"Magistrate of the
first class"`). -/
def wpVac1958PenaltyBand : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 3, minFineRs := 0, maxFineRs := some 100,
    reqKind := .simpleOnly, mode := .eitherOrBoth }

/-- Section 16(a): repeals the Vaccination Act, 1880 (XIII of 1880) (unqualified repeal clause;
the Ordinance extends to West Pakistan except the Tribal Areas under s. 1(2)). -/
def wpVac1958Repeals1880Act : Bool := true

/-- The 1958 Ordinance (ss. 1–16, as amended in 1959 and 1969) contains no counterpart to 1880
Act s. 6: it neither prohibits inoculation nor restricts entry of an inoculated person into a
local area (the word `"inoculat-"` does not occur in its text). Under the 1958 regime, such entry
is therefore unrestricted by vaccination law, for every inoculation day, entry day, and
certificate status. -/
def wpVac1958InoculatedEntryLawful (_inocDay _entryDay : Nat) (_hasAuthorizedMedCert : Bool) :
    Bool :=
  true

/-- **W.P. Vaccination Ordinance 1958 ss. 9–16 re-vaccination clocks, zero fee, and uniform
simple-imprisonment penalty band.** -/
theorem wpVac1958_revaccination_and_penalty_band (t : Nat) :
    wpVac1958RevacIntervalYears = 3 ∧
    wpVac1958VaccinationFeeRs = 0 ∧
    wpVac1958AdultCatchupTimely t (t + 6) = true ∧
    wpVac1958AdultCatchupTimely t (t + 7) = false ∧
    wpVac1958PeriodicRevacTimely t (t + 60) false = true ∧
    wpVac1958PeriodicRevacTimely t (t + 61) false = false ∧
    wpVac1958PeriodicRevacTimely t (t + 61) true = true ∧
    sentenceWithinBand wpVac1958PenaltyBand 3 .simple 100 = true ∧
    sentenceWithinBand wpVac1958PenaltyBand 3 .rigorous 0 = false ∧
    sentenceWithinBand wpVac1958PenaltyBand 4 .simple 0 = false ∧
    sentenceWithinBand wpVac1958PenaltyBand 0 .simple 101 = false ∧
    wpVac1958Repeals1880Act = true := by
  have h6 := withinWindow_boundary t 6
  have h60 := withinWindow_boundary t 60
  exact ⟨rfl, rfl, h6.1, h6.2, h60.1, h60.2, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Cross-Statute Comparison Theorem: Vaccination Act, 1880 (XIII of 1880) vs. West Pakistan
Vaccination Ordinance, 1958 (W.P. Ord. XXVII of 1958):**
Proves five exact legal divergences and invariants between the repealed 1880 Act and its 1958/1969
West Pakistan successor:
1. **First-offence vs. repeat-offence penalty inversion:** for a *first-time* failure to obey a
   Magistrate's vaccination order (or rule breach), the 1958 Ordinance (`≤ 3 mo` simple / `≤ Rs. 100`)
   is strictly harsher than the 1880 Act (`fineOnly ≤ Rs. 50`), whereas for a *repeat* disobedience
   for the same child, the 1880 Act (`≤ 6 mo` simple / `≤ Rs. 1,000`) is strictly harsher (`2×`
   term ceiling and `10×` fine ceiling);
2. **Sex-differentiated ceiling abolished:** at age 10 years (`120` months, 1 month residence),
   the 1880 Act compels boys but excludes girls, whereas the 1958 Ordinance is gender-neutral;
3. **Identical 3-failure insusceptibility rule:** `1880 s. 14` and `1958 s. 9` agree for every `n`;
4. **Simple-imprisonment-only invariant:** rigorous imprisonment is universally forbidden under
   every penal band of both enactments — 1880 s. 22(a), s. 22(b)–(c), and s. 22(d), and 1958
   ss. 13(2) & 14;
5. **Inoculation-prohibition repeal gap:** the 1958 Ordinance repeals the 1880 Act (`s. 16(a)`)
   without re-enacting s. 6's inoculation ban or 40-day entry quarantine: under the 1880 Act an
   uncertified inoculated person entering on any day `d < 40` after inoculation is unlawful,
   whereas the 1958 regime restricts no such entry. -/
theorem vaccination_1880_vs_1958_cross_statute_comparison :
    -- (1) First-offence vs. repeat-offence penalty inversion
    (sentenceWithinBand vac1880S22bcOrderOrRuleBand 3 .simple 100 = false ∧
     sentenceWithinBand wpVac1958PenaltyBand 3 .simple 100 = true) ∧
    (sentenceWithinBand wpVac1958PenaltyBand 6 .simple 1000 = false ∧
     sentenceWithinBand vac1880S22dRepeatOrderBand 6 .simple 1000 = true) ∧
    -- (2) Gender asymmetry at age 10 years (120 months) in 1880 Act
    (vac1880CompulsoryChildVaccination true 120 1 .boy = true ∧
     vac1880CompulsoryChildVaccination true 120 1 .girl = false) ∧
    -- (3) Exact universal agreement on 3-failure insusceptibility
    (∀ n : Nat, vac1880InsusceptibilityEligible n = wpVac1958InsusceptibilityEligible n) ∧
    -- (4) Universal rejection of rigorous imprisonment across all four bands of both statutes
    (∀ t f : Nat,
      sentenceWithinBand vac1880S22aInoculationBand t .rigorous f = false ∨ t = 0) ∧
    (∀ t f : Nat,
      sentenceWithinBand vac1880S22bcOrderOrRuleBand t .rigorous f = false ∨ t = 0) ∧
    (∀ t f : Nat,
      sentenceWithinBand vac1880S22dRepeatOrderBand t .rigorous f = false ∨ t = 0) ∧
    (∀ t f : Nat,
      sentenceWithinBand wpVac1958PenaltyBand t .rigorous f = false ∨ t = 0) ∧
    -- (5) Repeal gap: 1880 s. 6 40-day quarantine vs. no 1958 counterpart
    (wpVac1958Repeals1880Act = true ∧
     (∀ i d : Nat, d < 40 → vac1880InoculatedEntryLawful i (i + d) false = false) ∧
     (∀ i e : Nat, ∀ c : Bool, wpVac1958InoculatedEntryLawful i e c = true) ∧
     vac1880InoculatedEntryLawful 0 39 false = false ∧
     wpVac1958InoculatedEntryLawful 0 39 false = true) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_,
    sentenceWithinBand_simpleOnly_rejects_rigorous _ rfl,
    sentenceWithinBand_simpleOnly_rejects_rigorous _ rfl,
    sentenceWithinBand_simpleOnly_rejects_rigorous _ rfl,
    sentenceWithinBand_simpleOnly_rejects_rigorous _ rfl,
    ⟨rfl, ?_, fun _ _ _ => rfl, rfl, rfl⟩⟩
  · intro n; rfl
  · intro i d hd
    show (decide (i ≤ i + d) && (false || decide (i + 40 ≤ i + d))) = false
    rw [decide_eq_false (Nat.not_le_of_gt (Nat.add_lt_add_left hd i))]
    exact z_and_false_right _

/-! ## 11. The Lepers Act, 1898 (III of 1898)

*Primary-source anomalies:* (i) `CONTENTS` (p. 1) lists Schedule Forms `A, B, C, D` only, omitting
`E. ORDER OF DISCHARGE BY BOARD (Section 14)` printed on p. 8; (ii) s. 8(1) 2nd proviso (p. 4)
cites CrPC as `"(X of 1898)"` instead of `"(V of 1898)"`; (iii) s. 19 fn. 4 (p. 6) misprints
`"Ord. no. 27 of 1985"` for `"1981"` (Federal Laws (Revision and Declaration) Ordinance, 1981);
(iv) Schedule Form C prints `"WARRANT 0F DETENTION"` with digit `0`. -/

def lepers1898BoardAndTriageP3Text : StatutoryText :=
  { act := "Lepers Act, 1898 (III of 1898)"
    citation := "ss. 5, 7(a)–(b)"
    pdfFile := lepers1898Pdf
    pdfPage := 3
    verbatim := "5. Constitution of Board. The Provincial Government shall constitute for every leper asylum appointed under section 3 a Board consisting of not less than three members, one of whom at least shall be a Medical Officer of the Government. | 7. Person arrested how to be dealt with. Every person brought to a police-station under the last foregoing section shall, without unnecessary delay, be taken before an Inspector of Lepers, who,- (a) if he finds that such person is not a leper within the meaning of section 2, shall give him a certificate in Form A set forth in the schedule, whereupon such person shall be forthwith released from arrest ; (b) if he finds that such person is a leper within the meaning of section 2, shall give to the police-officer, in whose custody the leper is, a certificate in Form B set forth in the schedule, whereupon the leper shall, without unnecessary delay, be taken before a Magistrate having jurisdiction under this Act." }

/-- Section 5: Asylum Board must consist of `≥ 3` members, at least `1` of whom is a Medical
Officer of the Government. -/
def lepers1898BoardValid (totalMembers medicalOfficers : Nat) : Bool :=
  decide (3 ≤ totalMembers) && decide (1 ≤ medicalOfficers) && decide (medicalOfficers ≤ totalMembers)

inductive Lepers1898InspectorOutcome where
  | formAReleaseForthwith
  | formBTakeBeforeMagistrate
  deriving DecidableEq, Repr

/-- Section 7: Inspector of Lepers issues Form A (forthwith release) if not a leper, or Form B
(take before Magistrate) if a leper. -/
def lepers1898InspectorTriage (isLeper : Bool) : Lepers1898InspectorOutcome :=
  if isLeper then .formBTakeBeforeMagistrate else .formAReleaseForthwith

/-- **Lepers Act 1898 ss. 5 & 7 Board composition and Form A / Form B inspector triage.** -/
theorem lepers1898_board_and_triage :
    lepers1898BoardValid 3 1 = true ∧
    lepers1898BoardValid 2 1 = false ∧
    lepers1898BoardValid 3 0 = false ∧
    lepers1898BoardValid 3 4 = false ∧
    lepers1898InspectorTriage false = .formAReleaseForthwith ∧
    lepers1898InspectorTriage true = .formBTakeBeforeMagistrate := by
  decide +kernel

def lepers1898DetentionAndTradesP4Text : StatutoryText :=
  { act := "Lepers Act, 1898 (III of 1898)"
    citation := "ss. 8(1)–(2), 9(1)–(3)"
    pdfFile := lepers1898Pdf
    pdfPage := 4
    verbatim := "Provided also that if any friend or relative of any person found to be a pauper leper shall undertake in writing to the satisfaction of the Magistrate that such pauper leper shall be properly taken care of and shall be prevented from publicly begging in any area specified under section 3, the Magistrate, instead of sending the leper to an asylum, may make the leper over to the care of such friend or relative, requiring him, if he thinks fit, to enter into a bond with one or more sureties, to which the provisions of section 514 of the Code of Criminal Procedure (X of 1898) shall be applicable. (2) If the Magistrate finds that such person is not a leper, or that, if a leper, he is not a pauper leper, he shall forthwith discharge him. 9. Power to prohibit lepers from following certain trades and doing certain acts.-(1) The Provincial Government may, by notification in the official Gazette, order that no leper shall, within any area specified under section 3,- (a) personally prepare for sale or sell any article of food or drink or any drugs or clothing intended for human use ; or (b) bathe, wash clothes or take water from any public well or tank debarred by any municipal or local bye­law from use by lepers ; or (c) drive, conduct or ride in any public carriage plying for hire other than a railway carriage; or (d) exercise any trade or calling which may by such notification be prohibited to lepers. | (3) Whoever disobeys any order made pursuant to the powers conferred by this section shall be punishable with fine which may extend to twenty rupees:" }

def lepers1898RepeatEmpAndBoardP5Text : StatutoryText :=
  { act := "Lepers Act, 1898 (III of 1898)"
    citation := "ss. 9(3) proviso, 10(2)–(3), 11, 13, 14"
    pdfFile := lepers1898Pdf
    pdfPage := 5
    verbatim := "Provided that, when any person is accused of an offence under this section, the Magistrate before whom he is accused shall cause him to be examined by an Inspector of Lepers, and shall not proceed with the case unless such Inspector furnishes a certificate, in Form B set forth in the schedule, in respect of such person. | (3) The powers conferred by this section shall only be exercised by a * * * Magistrate of the first class. 11. Penalty on person employing lepers in prohibited trade. Any person who, within any area specified under section 3, knowingly employs a leper in any trade or calling prohibited by order under section 9 shall be punishable with fine which may extend to fifty rupees: Provided that the alleged leper shall be produced before the Magistrate and the Magistrate shall cause him to be examined by an Inspector of Lepers, and shall not proceed with the case unless such Inspector furnishes a certificate in Form B set forth in the schedule in respect of such alleged leper. | 13.Inspection by Board. Two or more members of the Board, one of whom shall be the Medical Officer, shall, once at least in every three months, together inspect the leper asylum for which they are constituted, | 14. Order of discharge by Board. Any two members of the Board, one of whom shall be the Medical Officer, may at any time, by an order in writing in Form E set forth in the schedule and signed by them, direct the discharge from the leper asylum of any leper detained therein under the provisions of this Act." }

def lepers1898AppealP6Text : StatutoryText :=
  { act := "Lepers Act, 1898 (III of 1898)"
    citation := "ss. 15, 18"
    pdfFile := lepers1898Pdf
    pdfPage := 6
    verbatim := "15. Appeals. Any person, other than a pauper leper, in respect of whom an Inspector of Lepers has issued a certificate, in Form B set forth in the schedule, declaring him to be a leper, or has refused to issue a certificate in Form A set forth in the schedule, may appeal against the issue or refusal of any such certificate to such officer as may be appointed by the Provincial Government in this behalf, and the decision of such officer shall be final. | 18. Protection to persons acting bona fide under Act. No suit, prosecution or other legal proceeding shall lie against any officer or person in respect of anything in good faith done or intended to be done under, or in pursuance of, the provisions of this Act." }

/-- Section 8(1)–(2): Form C asylum detention requires Form B + finding of pauper leper, and
is displaced if a friend/relative's satisfactory written undertaking is accepted. -/
def lepers1898AsylumDetentionPermitted (hasFormB isPauperLeper friendUndertakingAccepted : Bool) :
    Bool :=
  hasFormB && isPauperLeper && !friendUndertakingAccepted

/-- Section 9(1)(c): public carriage plying for hire prohibition explicitly carves out railway
carriages (`isRailwayCarriage = true` is NOT prohibitable under clause (c)). -/
def lepers1898CarriageProhibitableUnderS9c (isPublicCarriageForHire isRailwayCarriage : Bool) :
    Bool :=
  isPublicCarriageForHire && !isRailwayCarriage

/-- Sections 9(3) proviso & 11 proviso: mandatory Form B precondition — Magistrate SHALL NOT
proceed with either a s. 9 or a s. 11 prosecution unless an Inspector of Lepers furnishes Form B. -/
def lepers1898ProsecutionMayProceed (inspectorFurnishedFormB : Bool) : Bool :=
  inspectorFurnishedFormB

/-- Section 9(3): disobedience of prohibited-trade/act notification — fine-only `≤ Rs. 20`. -/
def lepers1898S9Band : SentenceBand :=
  { termUnit := .days, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 20,
    reqKind := .eitherDescription, mode := .fineOnly }

/-- Section 11: knowingly employing a leper in a prohibited trade — fine-only `≤ Rs. 50`. -/
def lepers1898S11EmployerBand : SentenceBand :=
  { termUnit := .days, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 50,
    reqKind := .eitherDescription, mode := .fineOnly }

/-- Section 10(3): repeat-conviction departure bond / Form D asylum detention powers are
exercisable ONLY by a Magistrate of the first class. -/
def lepers1898S10MagistrateCompetent (magistrateClass : Nat) : Bool :=
  decide (magistrateClass = 1)

/-- Sections 13 & 14: Board inspection (`s. 13`, at least once every 3 months) and Form E
discharge (`s. 14`) require `≥ 2` Board members, at least `1` of whom is the Medical Officer. -/
def lepers1898BoardPanelValid (membersActing medicalOfficersActing : Nat) : Bool :=
  decide (2 ≤ membersActing) && decide (1 ≤ medicalOfficersActing) &&
    decide (medicalOfficersActing ≤ membersActing)

def lepers1898InspectionTimely (lastInspMonth nextInspMonth : Nat) : Bool :=
  withinWindow lastInspMonth nextInspMonth 3

/-- Section 15: statutory appeal against Form B issue or Form A refusal is open ONLY to a person
**other than a pauper leper** (decision final; subject to Constitution Art. 199 writ review). -/
def lepers1898S15AppealEligible (isPauperLeper formBIssuedOrFormARefused : Bool) : Bool :=
  !isPauperLeper && formBIssuedOrFormARefused

/-- **Lepers Act 1898 ss. 8–15 Form B gate, railway-carriage carve-out, Rs. 20 vs. Rs. 50 bands,
quarterly Board inspection, and s. 15 pauper-leper appeal exclusion.** -/
theorem lepers1898_trades_board_inspection_and_appeal (t : Nat) :
    lepers1898AsylumDetentionPermitted true true false = true ∧
    lepers1898AsylumDetentionPermitted true true true = false ∧
    lepers1898AsylumDetentionPermitted true false false = false ∧
    lepers1898CarriageProhibitableUnderS9c true true = false ∧
    lepers1898CarriageProhibitableUnderS9c true false = true ∧
    lepers1898ProsecutionMayProceed false = false ∧
    sentenceWithinBand lepers1898S9Band 0 .simple 20 = true ∧
    sentenceWithinBand lepers1898S9Band 0 .simple 21 = false ∧
    sentenceWithinBand lepers1898S11EmployerBand 0 .simple 50 = true ∧
    sentenceWithinBand lepers1898S11EmployerBand 0 .simple 51 = false ∧
    lepers1898S10MagistrateCompetent 1 = true ∧
    lepers1898S10MagistrateCompetent 2 = false ∧
    lepers1898BoardPanelValid 2 1 = true ∧
    lepers1898BoardPanelValid 2 0 = false ∧
    lepers1898InspectionTimely t (t + 3) = true ∧
    lepers1898InspectionTimely t (t + 4) = false ∧
    lepers1898S15AppealEligible false true = true ∧
    lepers1898S15AppealEligible true true = false := by
  have h3 := withinWindow_boundary t 3
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h3.1, h3.2, rfl, rfl⟩

/-! ## 12. The Public Health (Emergency Provisions) Ordinance, 1944 (XXI of 1944)

*Primary-source anomalies:* (i) s. 2(a) p. 2 prints orphan superscript `3[Federal Government]`
where p. 2 has only footnotes 1 and 2; (ii) s. 4(1) p. 3 prints `"it if"` for `"if it"`; (iii)
s. 7(2) p. 4 prints `"therefore"` for `"therefor"`. -/

def ph1944DefsP2Text : StatutoryText :=
  { act := "Public Health (Emergency Provisions) Ordinance, 1944 (XXI of 1944)"
    citation := "ss. 1(2), 2(a), 2(c)"
    pdfFile := publicHealth1944Pdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan. | (a) “appropriate Government” means in relation to cantonment authorities and to port authorities in major ports, the Federal Government, and in relation to all other local authorities, the Provincial Government; | (c) “local authority” in this section and sections 7 to 10 and 14 includes, any body, whether incorporated or not, engaged in providing a supply of water;" }

inductive Ph1944AuthorityKind where
  | cantonmentAuthority
  | majorPortAuthority
  | otherLocalAuthority
  deriving DecidableEq, Repr

inductive Ph1944GovtLevel where
  | federal
  | provincial
  deriving DecidableEq, Repr

/-- Section 2(a): Federal Government for cantonment authorities and port authorities in major
ports; Provincial Government for all other local authorities. -/
def ph1944AppropriateGovt : Ph1944AuthorityKind → Ph1944GovtLevel
  | .cantonmentAuthority => .federal
  | .majorPortAuthority  => .federal
  | .otherLocalAuthority => .provincial

/-- Section 2(c): `"local authority"` includes any body (incorporated or not) engaged in
providing a supply of water ONLY in ss. 2, 7, 8, 9, 10, and 14 (not in ss. 3–6 or 11). -/
def ph1944WaterBodyIncludedAsLocalAuthority (sectionNum : Nat) : Bool :=
  match sectionNum with
  | 2 | 7 | 8 | 9 | 10 | 14 => true
  | _                       => false

/-- **Public Health (Emergency Provisions) Ordinance 1944 s. 2 Federal/Provincial split and
section-scoped water-body inclusion.** -/
theorem ph1944_appropriate_govt_and_water_body_scope :
    ph1944AppropriateGovt .cantonmentAuthority = .federal ∧
    ph1944AppropriateGovt .majorPortAuthority = .federal ∧
    ph1944AppropriateGovt .otherLocalAuthority = .provincial ∧
    ph1944WaterBodyIncludedAsLocalAuthority 7 = true ∧
    ph1944WaterBodyIncludedAsLocalAuthority 10 = true ∧
    ph1944WaterBodyIncludedAsLocalAuthority 14 = true ∧
    ph1944WaterBodyIncludedAsLocalAuthority 3 = false ∧
    ph1944WaterBodyIncludedAsLocalAuthority 6 = false ∧
    ph1944WaterBodyIncludedAsLocalAuthority 11 = false := by
  decide +kernel

def ph1944MeasuresAndCostsP3Text : StatutoryText :=
  { act := "Public Health (Emergency Provisions) Ordinance, 1944 (XXI of 1944)"
    citation := "ss. 3(3), 4(1)–(2)"
    pdfFile := publicHealth1944Pdf
    pdfPage := 3
    verbatim := "(3) All charges and expenses incurred by a local authority in complying with an order under sub-section (1) or by a person authorised under sub-section (2) shall, except to such extent, if any, as the appropriate Government may direct to be paid out of its revenues, be paid out of the funds of the local authority. 4. Powers to appoint additional health staff.-(1) The appropriate Government may, it if considers it necessary for any purpose of this Ordinance, appoint in any local area additional medical or public health establishment to perform such duties and exercise such functions as the appropriate Government may direct. (2) Such additional establishment shall, unless and to such extent as the appropriate Government otherwise directs, be under the control of the appropriate Government, but its salaries and allowances or any specified portion thereof shall, if the appropriate Government so orders, be paid out of the funds of the local authority." }

def ph1944SuperintendenceP4Text : StatutoryText :=
  { act := "Public Health (Emergency Provisions) Ordinance, 1944 (XXI of 1944)"
    citation := "ss. 5(2)(e), 6"
    pdfFile := publicHealth1944Pdf
    pdfPage := 4
    verbatim := "(e) the costs of and incidental to the services and establishments concerned shall continue to be paid out of the funds of the local authority. 6. Power to take over administration of services. | and all charges and expenses incurred by the person authorised under this section shall, except to such extent, if any, as the appropriate Government may direct to be paid out of its revenues, be paid out of the funds of the local authority." }

def ph1944SupersessionAndGcaP5Text : StatutoryText :=
  { act := "Public Health (Emergency Provisions) Ordinance, 1944 (XXI of 1944)"
    citation := "ss. 9(3)(b), 10 1st proviso"
    pdfFile := publicHealth1944Pdf
    pdfPage := 5
    verbatim := "(b) direct that the local authority shall be reconstituted in the manner provided for its constitution by or under the law relating thereto, and in such case any persons who vacated their offices under clause (a) of sub-section (2) shall not be deemed to be disqualified thereby for election, appointment or nomination; | Provided that, notwithstanding anything to the contrary in any other law, it shall not be necessary when issuing any such notification to comply with the provisions of section 23 of the General Clauses Act, 1897 (X of 1897) or the similar provisions of any local law or with any law providing for any procedure preliminary to the making of any such rule, bye-law, regulation or order:" }

def ph1944PenaltiesAndPublicServantsP6Text : StatutoryText :=
  { act := "Public Health (Emergency Provisions) Ordinance, 1944 (XXI of 1944)"
    citation := "ss. 11(2), 12, 13, 14"
    pdfFile := publicHealth1944Pdf
    pdfPage := 6
    verbatim := "(2) In making rules under this section, the appropriate Government may provide that a breach of any of the rules shall be punishable with imprisonment which may extend to three months or with fine or with both. 12. Certain persons deemed to be public servants. All persons authorised under sub-section (2) of section 3, clause (d) of sub-section (2) of section 5, section 6 or clause (b) of sub-section (2) of section 9 shall be deemed to be public servants within the meaning of the Pakistan Penal Code (XLV of 1860). 13. Protection of action taken under this Ordinance. No suit, prosecution or other legal proceeding shall lie against any person for anything in good faith done or intended to be done under this Ordinance. 14. Effect of other laws. The provisions of this Ordinance and of any rules and orders made thereunder shall have effect notwithstanding anything contained in any law defining the powers, duties or obligations of a local authority." }

/-- Sections 3(3) & 6: portion of emergency charges/expenses borne by local-authority funds
after deducting any share directed by the appropriate Government to be paid from its revenues. -/
def ph1944LocalAuthorityExpenseShare (totalExpenses govtRevenueDirected : Nat) : Nat :=
  totalExpenses - govtRevenueDirected

/-- Section 9(3)(b): vacated members of a superseded local authority are NOT disqualified by
supersession from subsequent election, appointment, or nomination upon reconstitution. -/
def ph1944VacatedMemberDisqualifiedOnReconstitution : Bool := false

/-- Section 10 first proviso: appropriate Government rule/bye-law notifications expressly
dispense with General Clauses Act, 1897 s. 23 prior-publication requirements. -/
def ph1944GcaS23PriorPublicationRequired : Bool := false

/-- Section 11(2): maximum rule-breach punishment — imprisonment `≤ 3` months, OR **uncapped
fine** (`maxFineRs = none`; General Clauses Act, 1897 s. 25 + PPC s. 63 non-excessiveness
governs), OR both. -/
def ph1944S11RuleBreachBand : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 3, minFineRs := 0, maxFineRs := none,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

inductive Ph1944AuthorizationSource where
  | s3Sub2DefaultExecutor
  | s5Sub2dSuperintendenceInspector
  | s6TakeoverAdministrator
  | s9Sub2bSupersessionAdministrator
  | s4AdditionalHealthStaff
  deriving DecidableEq, Repr

/-- Section 12: exact four statutory authorization clauses deemed public servants within PPC 1860. -/
def ph1944DeemedPublicServantUnderS12 : Ph1944AuthorizationSource → Bool
  | .s3Sub2DefaultExecutor           => true
  | .s5Sub2dSuperintendenceInspector => true
  | .s6TakeoverAdministrator         => true
  | .s9Sub2bSupersessionAdministrator => true
  | .s4AdditionalHealthStaff         => false

/-- **Public Health (Emergency Provisions) Ordinance 1944 ss. 3–12 cost-split conservation law,
GCA s. 23 dispensation, uncapped-fine s. 11(2) band, and s. 12 public-servant scope.** -/
theorem ph1944_cost_conservation_gca23_and_s11_band (total govtDirected : Nat)
    (hle : govtDirected ≤ total) :
    ph1944LocalAuthorityExpenseShare total govtDirected + govtDirected = total ∧
    ph1944VacatedMemberDisqualifiedOnReconstitution = false ∧
    ph1944GcaS23PriorPublicationRequired = false ∧
    ph1944S11RuleBreachBand.maxFineRs = none ∧
    sentenceWithinBand ph1944S11RuleBreachBand 3 .rigorous 50000 = true ∧
    sentenceWithinBand ph1944S11RuleBreachBand 4 .simple 0 = false ∧
    sentenceWithinBand ph1944S11RuleBreachBand 0 .simple 0 = false ∧
    ph1944DeemedPublicServantUnderS12 .s3Sub2DefaultExecutor = true ∧
    ph1944DeemedPublicServantUnderS12 .s9Sub2bSupersessionAdministrator = true ∧
    ph1944DeemedPublicServantUnderS12 .s4AdditionalHealthStaff = false := by
  exact ⟨Statutes.z_sub_add_cancel hle, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 13. Cross-Statute Structural Theorems Across the 12-Statute Corpus -/

/-- **Cross-Statute Uncapped-Fine Parity (General Clauses Act, 1897 s. 25 + PPC s. 63):**
Both Enemy Agents Ordinance, 1943 s. 16 and Public Health (Emergency Provisions) Ordinance, 1944
s. 11(2) leave fines numerically uncapped (`maxFineRs = none`, governed by PPC s. 63 non-
excessiveness via GCA s. 25) in `eitherOrBoth` / `eitherDescription` mode, while diverging on
their imprisonment ceilings (`2 years` vs. `3 months`). -/
theorem corpus_uncapped_fine_ppc63_parity :
    ea1943S16Band.maxFineRs = none ∧
    ph1944S11RuleBreachBand.maxFineRs = none ∧
    ea1943S16Band.mode = .eitherOrBoth ∧
    ph1944S11RuleBreachBand.mode = .eitherOrBoth ∧
    ea1943S16Band.termUnit = .years ∧ ea1943S16Band.maxTerm = 2 ∧
    ph1944S11RuleBreachBand.termUnit = .months ∧ ph1944S11RuleBreachBand.maxTerm = 3 := by
  decide +kernel

/-- **Cross-Statute Sentencing-Mode Taxonomy:**
Demonstrates all five distinct statutory sentencing architectures verified directly in the 12
primary-source PDFs — (i) mandatory death only (`Enemy Agents s. 3`), (ii) conjunctive
imprisonment AND fine (`Civil Pioneer Force s. 11`), (iii) imprisonment ONLY without fine option
(`War Injuries s. 6`), (iv) simple-imprisonment-only (`Vaccination 1880 s. 22`, `W.P. Vaccination
1958 ss. 13–14`), and (v) fine-only (`Reserved Seats s. 42(2)`, `Manoeuvres ss. 7, 12(1)`,
`PTF s. 14`, `Naval Armament s. 11(1)`, `War Injuries ss. 5(2), 5A(2)`, `Lepers ss. 9(3), 11`) —
together with universal zero-sentence rejection. -/
theorem corpus_sentencing_mode_taxonomy :
    ea1943S3SentenceLawful .death = true ∧
    ea1943S3SentenceLawful .transportationForLife = false ∧
    cpf1965MajorOffenceBand.mode = .both ∧
    wi1941S6FalseStatementBand.mode = .imprisonmentOnly ∧
    vac1880S22dRepeatOrderBand.reqKind = .simpleOnly ∧
    wpVac1958PenaltyBand.reqKind = .simpleOnly ∧
    ptf1950S14Band.mode = .fineOnly ∧
    lepers1898S9Band.mode = .fineOnly ∧
    lepers1898S11EmployerBand.mode = .fineOnly ∧
    (∀ (b : SentenceBand) (k : ImprisonmentKind), sentenceWithinBand b 0 k 0 = false) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact sentenceWithinBand_rejects_zero

/-- **Cross-Statute Election Commission Quorum Evolution (1976 Reserved Seats Act s. 3 vs.
post-2012 Delimitation of Constituencies Act, 1974 ss. 4–5):**
Under the 1976 3-member Election Commission, a 2–1 split of 3 members decides the matter and even
a 2-member sitting decides (with the Chief Election Commissioner breaking a 1–1 tie). Under the
post-2012 5-member Commission in the Delimitation Act, a 2-member panel is invalid altogether, a
3-member panel CANNOT decide on a 2–1 split (strict 3–0 unanimity required), and a 4-member panel
refers any 2–2 tie to the full Commission with no Chairman casting vote. -/
theorem corpus_election_commission_quorum_evolution :
    rs1976CommissionDecision 3 2 1 true = .decided ∧
    delim1974CommissionDecision 3 2 1 = .mustReferToFullCommission ∧
    rs1976CommissionDecision 2 2 0 true = .decided ∧
    delim1974CommissionDecision 2 2 0 = .invalidPanel ∧
    rs1976CommissionDecision 2 1 1 true = .decided ∧
    delim1974CommissionDecision 4 2 2 = .mustReferToFullCommission := by
  decide +kernel

/-- **Cross-Statute Special-Limitation Clocks: Court vs. Non-Court Deadlines (Limitation Act, 1908
`ss. 4, 12, 15(2), 29(2)`):**
Limitation Act, 1908 s. 29(2) imports ss. 4, 9–18 and 22 only for a suit, appeal or application
before a **court**. Of the five special clocks in this corpus, only the Naval Armament Act 1923
s. 8(5) 3-month appeal lies to a court (the High Court); a filing timely under that bare clock
remains timely under the s. 29(2) overlay with s. 12 exclusions and s. 4 closed-court carry-over,
and the overlay never validates a pre-order filing. The other four clocks are non-court deadlines
and are NOT extended by s. 29(2): Reserved Seats Act 1976 ss. 12(2)/13(2) (45-day petition to the
Commissioner, who must dismiss a late petition forthwith under s. 16(1)), Delimitation Act 1974
s. 10(2) (15-day representation to the Commission), Manoeuvres Act 1938 s. 6(3) (15-day notice to
the Revenue Officer), and Civil Pioneer Force Ord. 1965 s. 18(6) (30-day appeal to the authority
appointed by the Provincial Government). For each, a filing one day past the strict limit is out of
time (and a Reserved Seats petition so filed fails the s. 16(1) gate). -/
theorem corpus_special_limitation_clocks_overlay (t : Nat)
    {f excl carry : Nat} {closed : Bool} :
    -- Court appeal (High Court): Limitation Act s. 29(2) overlay applies
    (naval1923ForfeitureAppealTimely t f = true →
      withinSpecialLimitationWindow t f 3 excl closed carry = true) ∧
    (f < t → withinSpecialLimitationWindow t f 3 excl closed carry = false) ∧
    -- Non-court clocks: strict limits, no s. 29(2) extension
    rs1976PetitionTimely t (t + 46) false 0 = false ∧
    rs1976PetitionSurvivesCommissionerGate (rs1976PetitionTimely t (t + 46) false 0) true true =
      false ∧
    delim1974RepresentationTimely t (t + 16) = false ∧
    manoeuvres1938CompensationAppealTimely t (t + 16) = false ∧
    cpf1965SummaryAppealTimely t (t + 31) = false := by
  have h45 := withinWindow_boundary t 45
  have h15 := withinWindow_boundary t 15
  have h30 := withinWindow_boundary t 30
  have hrs : rs1976PetitionTimely t (t + 46) false 0 = false := h45.2
  refine ⟨withinSpecialLimitationWindow_extends_plain,
    withinSpecialLimitationWindow_before_trigger, hrs, ?_, h15.2, h15.2, h30.2⟩
  rw [hrs]; rfl

end Statutes.PublicHealthElectionsAndDefenceLegacy
