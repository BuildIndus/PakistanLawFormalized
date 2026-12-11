import Statutes.Source

/-! # International Privileges and Immunities, Legacy Labour Welfare, National Service and Federal Regulatory Statutes

Formalization of exact statutory immunity / waiver matrices, wage-relief slabs, maternity
clocks, plantation labour thresholds, call-up ages, reinstatement clocks, penalty ceilings and
treaty clocks across **twelve federal statutes**, each rule anchored to the official
primary-source Pakistan Code PDF (with the Pakistan Penal Code, s. 63 and General Clauses Act,
1897, s. 25 overlay quoted where a fine ceiling is unexpressed). Where the PDF differs from a
commonly cited figure, **the PDF text is formalized and the difference is recorded**.

1. **United Nations (Privileges and Immunities) Act, 1948 (XX of 1948)** — s. 2(1), s. 3,
   Schedule (Convention of 13 February 1946) ss. 2–3, 5, 7–8, 11–15, 18–20, 22–23, 29–30:
   express waiver only, **no waiver extends to execution**, s. 15 own-State carve-out (both
   arrest and legal-process immunity), s. 12 continuing immunity for words **and acts**, waiver
   authority matrix (Member / Secretary-General / **Security Council** for the Secretary-General).
2. **Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (XV of 1977)**
   — ss. 2–3 (conclusive Federal certificate), Schedule Arts. 2–3, 5, 7, 10–11, 13–14, 16,
   19–21, 23–24, 30–31: Secretary-General decides waiver; Art. 3 inviolability against
   **executive action only**; Art. 11 continues former-representative immunity **only for words
   spoken or written** (not acts done — diverging from UN s. 12); Art. 19(c)(4) **one-year**
   duty-free furniture window for non-host-national officials; Art. 21 senior officials waivable
   **only by the Conference**; Art. 23(a) expert arrest-immunity emergency exception.
3. **International Monetary Fund and Bank Act, 1950 (XLIII of 1950)** — ss. 3, 4(3), 4(5), 5
   proviso, 5A, Schedule Part I (Fund Art. VIII s. 2(b) exchange contracts; Art. IX ss. 3–4,
   8–9) and Part II (Bank Art. VII ss. 3–4, 8–9): the Fund's waiver **may** reach execution;
   the Bank is suable in member courts, but its assets are immune from pre-judgment seizure;
   guaranteed-security asymmetry in Bank s. 9(d).
4. **Employees' Cost of Living (Relief) Act, 1974 (I of 1974)** — s. 3(1) (`Rs. 35` /
   `Rs. 735`), s. 3(2) (`max(Rs. 50, 10%)` / `Rs. 1,100`), s. 3(3) (`Rs. 25`, **no wage
   ceiling**), s. 3(4)–(5) (`Rs. 40` each, `≤ Rs. 1,500`), s. 3(6) (`13.5%`), s. 3(7) (`18%`),
   s. 3A, Explanation (`26`-day / `48`-hour month), s. 5 (`30` days), s. 7, s. 8 proviso
   (set-off), s. 9 (`≤ 6` months simple / `≤ Rs. 2,000` / both), s. 10.
5. **Mines Maternity Benefit Act, 1941 (XIX of 1941)** — s. 3(1) (`6` weeks), s. 3(2)
   below-ground bars (`10` / `26` / `10` weeks; `4` hours), s. 4, s. 5(1) (`6` months;
   **`twelve annas` a day**, `6 + 6` weeks), s. 5(2) (`90` days; `Rs. 6` a week, `10 + 6`
   weeks), ss. 6–10, ss. 12–16 (fines `Rs. 10` / `Rs. 500` / `Rs. 50` / `Rs. 100`).
6. **Tea Plantations Labour Ordinance, 1962 (XXXIX of 1962)** — `25` acres / `30` persons,
   age classes (`15` / `17`), minimum age `12`, `6 A.M.–7 P.M.`, **s. 18 prints no hour
   ceiling at all** (it only empowers rules), leave `1/30` adult, `1/20` young, cap `30`,
   penalties (`3` months / `Rs. 500`; `1` month / `Rs. 50`; repeat `6` months / `Rs. 1,000`),
   s. 40 (`3` / `6` months).
7. **Control of Employment Ordinance, 1965 (XXXII of 1965)** — Board (`8` seats; quorum `3`
   with Chairman), Advisory Committee (quorum `3`), Tribunal (`1 + 2`), s. 7 (`3` months /
   `7` days / `≥ 6` months' remuneration / fine `≤ Rs. 1,000` plus `≤ 6` months'), s. 13
   (`6` months / `Rs. 1,000` / both; s. 13(2) unconditionally cognizable; s. 13(3) court
   cognizance requires Board sanction), s. 16(2), s. 17.
8. **Compulsory Service in the Armed Forces Ordinance, 1971 (XXXI of 1971)** — s. 1(2)
   essential-person / ex-serviceman scope & exclusions, s. 3 (`not over the age of sixty`;
   medical practitioners `2` years), s. 4(3), s. 8, s. 9 (`3` months / `7` days / `6..12`
   months' remuneration within `3` months; court `≤ 12` months more), s. 9A (`2` years),
   s. 10 (rigorous `≤ 7` years / `≤ Rs. 10,000` / both).
9. **Pakistan National Service Ordinance, 1970 (XXII of 1970)** — s. 3 (male, `18 ≤ age < 20`,
   matriculate; `1`-month offer), s. 4(2) (deferment extends the age), s. 5(4) (`1` year),
   ss. 6–8 (Reserve to `35`; `15..30` training days), ss. 10–13, s. 14 (`3` years /
   `Rs. 15,000` / both; permanent disqualification), s. 16 (face-of-Ordinance ouster with
   1973 Constitution Arts. 184(3), 185, 199 & *mala fide* / *coram non judice* overlay).
10. **Civil Defence Act, 1952 (XXXI of 1952)** — s. 1A(1), s. 2(3)(b) (rules: `≤ 5` years /
    `≤ Rs. 5,000` / both), ss. 3–4 (s. 4(1) face-of-Act ouster with constitutional &
    jurisdictional-defect overlay), s. 6 (arbitrator; **valuation at requisition date**;
    rule-fixed no-appeal threshold), s. 7, s. 8(2).
11. **Regulation of Mines and Oil-fields and Mineral Development (Government Control) Act, 1948
    (XXIV of 1948)** — s. 1 (printed title: **`Government Control`**, not `Federal Control`),
    s. 3 (rules: `≤ 3` years / **uncapped** fine / both — PPC s. 63 via General Clauses Act,
    1897, s. 25), ss. 3B, 4, 6, Schedule paras. 2 (`12.5%` royalty, `40%` tax), 11
    (`US $ 1,200`), 12 (`6` months; `10%`), 13 (`3` years), 17 (offshore, `5` years from
    1 January 1998).
12. **Claims for Maintenance (Recovery Abroad) Ordinance, 1959 (L of 1959)** — Preamble
    (accession 14 July 1959), ss. 2(b), 4, Schedule (UN Convention of 20 June 1956) Arts. 1(2),
    3–4, 6(3), 7 (letters-of-request precondition; 7(c) `4` months; 7(e) closed refusal grounds),
    9 (equal treatment; 9(2) no security solely as alien/non-resident; 9(3) no agency fees), 10,
    13(1), 14 (`30`th day), 15(2) (`1` year), 17(1) (`90` days + late-accession objection), 18.

Every hand-written public theorem is kernel-checked with **zero axioms** (no `sorry`, no
`axiom`, no `native_decide`, no `Classical.*`, no `simp`/`dsimp`, no `omega`). -/

namespace Statutes.InternationalPrivilegesAndLabourLegacy

private def unPdf : String :=
  "pdfs/administrator2e1201b88294a777514d9ef976e152d8-3fe9822c0b10.pdf"

private def oicPdf : String :=
  "pdfs/administrator546f97580c4012deb22e096dd05242b4-db6e0523162b.pdf"

private def imfPdf : String :=
  "pdfs/administrator66dfa07a1720a9d25939d82bc7cee5d6-d5c60ebf4338.pdf"

private def colaPdf : String :=
  "pdfs/administratorc04599707559bad586492e3c473cf142-c56b0ddaf3b0.pdf"

private def mmbPdf : String :=
  "pdfs/administrator0316da7d3863efa4378a3c4e87a9e42f-f3a3ecc9b1d6.pdf"

private def teaPdf : String :=
  "pdfs/administratorfb5b5de2c74da5146d5e23b94b3f4489-79ddff75c292.pdf"

private def coePdf : String :=
  "pdfs/administratorbffe013013f133d371bfd6edc4e48396-10d9f7deb907.pdf"

private def csafPdf : String :=
  "pdfs/administratorc6faf80add606fb12965f8fc8ed71823-3f804e5f5ae2.pdf"

private def nsoPdf : String :=
  "pdfs/administrator26067ba220b033040ae07ffdeced81c9-f1f58e025bb5.pdf"

private def cdPdf : String :=
  "pdfs/administratore30ef38868e5116d72022d5c3983d341-14071d30e7de.pdf"

private def mofPdf : String :=
  "pdfs/administrator3c0b4994cddecb135e5abf2b1c626d39-d85baf9a5405.pdf"

private def mraPdf : String :=
  "pdfs/administratorce8e5467178e4ff59ec8ba8d8b92f939-963ddce0cabb.pdf"

private def ppcPdf : String :=
  "pdfs/administratord5622ea3f15bfa00b17d2cf7770a8434-2e8ffbdbe21c.pdf"

private def gcaPdf : String :=
  "pdfs/administratore8a332cad1093952d0ecb86288b38c75-ded5b433181b.pdf"


/-! ## 0. Shared vocabulary, clock predicates, PPC s. 63 / GCA s. 25 overlay and zero-axiom helpers -/

/-- How a statutory penalty clause combines imprisonment and fine, recorded verbatim. -/
inductive PenaltyMode where
  /-- Only a fine is printed; no imprisonment is authorized. -/
  | fineOnly
  /-- "imprisonment ..., or with fine ..., or with both" (fine alone, imprisonment alone, or both). -/
  | orBoth
  deriving DecidableEq, Repr

/-- Kind of imprisonment printed by the penalty clause. -/
inductive ImprisonmentKind where
  | none
  | unspecified
  | simple
  | rigorous
  deriving DecidableEq, Repr

/-- A statutory punishment band. Imprisonment ceilings are in months; fines are in rupees.
`fineCap = none` means the clause expresses no sum to which the fine may extend. -/
structure Penalty where
  maxMonths        : Nat := 0
  imprisonmentKind : ImprisonmentKind := .unspecified
  fineCap          : Option Nat
  mode             : PenaltyMode
  deriving DecidableEq, Repr

/-- Is an imprisonment term of `months` (0 = none imposed) authorized by the clause? -/
def Penalty.imprisonmentLawful (p : Penalty) (months : Nat) : Bool :=
  match p.mode with
  | .fineOnly => decide (months = 0)
  | .orBoth => decide (months ≤ p.maxMonths)

/-- Is a fine of `rupees` within the ceiling the clause itself expresses (if any)? -/
def Penalty.fineWithinCap (p : Penalty) (rupees : Nat) : Bool :=
  match p.fineCap with
  | none => true
  | some cap => decide (rupees ≤ cap)

/-- Convert whole years to months. -/
def years (n : Nat) : Nat := 12 * n

/-- Convert whole weeks to days. -/
def weeks (n : Nat) : Nat := 7 * n

/-- A calendar date encoded as `yyyymmdd`, so that `≤` is chronological order. -/
def ymd (y m d : Nat) : Nat := y * 10000 + m * 100 + d

/-- An action on day `action` falls within `window` days of a trigger on day `trigger`.
Enforces the chronological lower bound `trigger ≤ action` (inclusive closed day interval). -/
def withinDays (window trigger action : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + window)

/-- An action in month `action` falls within `window` elapsed whole months of a trigger in month
`trigger` (inclusive closed elapsed-month boundary `trigger ≤ action ≤ trigger + window`; used
consistently by all sub-year month-granular clocks in this module). -/
def withinMonths (window trigger action : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + window)

/-- An action on calendar date `actionDate` (encoded `yyyymmdd` via `ymd`) falls within
`nYears` calendar years from `startDate`, inclusive of the `nYears`-th calendar anniversary
(`startDate ≤ actionDate ≤ startDate + nYears * 10000`, reflecting General Clauses Act, 1897,
s. 3(59) British-calendar years and s. 9 `"from"` reckoning). Used uniformly across OIC
Art. 19(c)(4) (`1` year), Tea Plantations Labour Ordinance s. 24(2) (`12` months), and Mines
and Oil-fields Schedule para. 13 (`3` years) to avoid intra-month rounding discrepancies. -/
def withinCalendarYears (nYears startDate actionDate : Nat) : Bool :=
  decide (startDate ≤ actionDate) && decide (actionDate ≤ startDate + nYears * 10000)

private theorem band_intro {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  rw [ha, hb]; rfl

private theorem band_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact h
  · rfl

private theorem band_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem z_min_eq_right {a b : Nat} (h : b ≤ a) : min a b = b := by
  rw [Nat.min_def]
  by_cases hab : a ≤ b
  · rw [if_pos hab]; exact Nat.le_antisymm hab h
  · rw [if_neg hab]

private theorem z_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction b generalizing a with
  | zero => rw [Nat.le_zero.mp h]
  | succ b ih =>
    cases a with
    | zero => exact Nat.zero_sub _
    | succ a => rw [Nat.succ_sub_succ]; exact ih (Nat.le_of_succ_le_succ h)

private theorem z_add_sub_cancel (n m : Nat) : n + m - m = n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, Nat.succ_sub_succ]; exact ih

theorem withinDays_bounds {window trigger action : Nat}
    (h : withinDays window trigger action = true) :
    trigger ≤ action ∧ action ≤ trigger + window :=
  ⟨of_decide_eq_true (band_left h), of_decide_eq_true (band_right h)⟩

theorem withinDays_not_before_trigger (window trigger action : Nat) (h : action < trigger) :
    withinDays window trigger action = false := by
  change (decide (trigger ≤ action) && decide (action ≤ trigger + window)) = false
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

theorem withinDays_last_day (window trigger : Nat) :
    withinDays window trigger (trigger + window) = true :=
  band_intro (decide_eq_true (Nat.le_add_right trigger window)) (decide_eq_true (Nat.le_refl _))

theorem withinDays_day_after (window trigger : Nat) :
    withinDays window trigger (trigger + window + 1) = false := by
  change (decide (trigger ≤ trigger + window + 1) &&
    decide (trigger + window + 1 ≤ trigger + window)) = false
  rw [decide_eq_false (Nat.not_succ_le_self (trigger + window))]
  exact Bool.and_false _

theorem withinMonths_not_before_trigger (window trigger action : Nat) (h : action < trigger) :
    withinMonths window trigger action = false := by
  change (decide (trigger ≤ action) && decide (action ≤ trigger + window)) = false
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

theorem withinMonths_last_month (window trigger : Nat) :
    withinMonths window trigger (trigger + window) = true :=
  band_intro (decide_eq_true (Nat.le_add_right trigger window)) (decide_eq_true (Nat.le_refl _))

theorem withinMonths_month_after (window trigger : Nat) :
    withinMonths window trigger (trigger + window + 1) = false := by
  change (decide (trigger ≤ trigger + window + 1) &&
    decide (trigger + window + 1 ≤ trigger + window)) = false
  rw [decide_eq_false (Nat.not_succ_le_self (trigger + window))]
  exact Bool.and_false _

theorem withinCalendarYears_not_before_start (nYears startDate actionDate : Nat)
    (h : actionDate < startDate) :
    withinCalendarYears nYears startDate actionDate = false := by
  change (decide (startDate ≤ actionDate) &&
    decide (actionDate ≤ startDate + nYears * 10000)) = false
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  rfl

theorem withinCalendarYears_anniversary (nYears startDate : Nat) :
    withinCalendarYears nYears startDate (startDate + nYears * 10000) = true :=
  band_intro (decide_eq_true (Nat.le_add_right startDate (nYears * 10000)))
    (decide_eq_true (Nat.le_refl _))

theorem withinCalendarYears_day_after_anniversary (nYears startDate : Nat) :
    withinCalendarYears nYears startDate (startDate + nYears * 10000 + 1) = false := by
  change (decide (startDate ≤ startDate + nYears * 10000 + 1) &&
    decide (startDate + nYears * 10000 + 1 ≤ startDate + nYears * 10000)) = false
  rw [decide_eq_false (Nat.not_succ_le_self (startDate + nYears * 10000))]
  exact Bool.and_false _

/-! ### 0.1 Pakistan Penal Code, s. 63 & General Clauses Act, 1897, s. 25 overlay on uncapped fines

The Mines and Oil-fields Act, s. 3(b) lets rules punish a breach `"with imprisonment ... which
may extend to three years, or with fine, or with both"` — **no sum is expressed**. Under
**General Clauses Act, 1897, s. 25** (extended to Presidential Ordinances by s. 30), sections
63 to 70 of the Pakistan Penal Code apply to all fines imposed under any Act, Regulation, rule
or bye-law unless expressly provided to the contrary. By **PPC s. 63**, the fine is unlimited,
but shall not be excessive. Whether an amount is excessive is a judicial evaluation supplied by
the caller (`notExcessive`); it is never computed here. -/

def ppcS63Text : StatutoryText :=
  { act := "Pakistan Penal Code, 1860 (Act XLV of 1860)"
    citation := "Section 63"
    pdfFile := ppcPdf
    pdfPage := 41
    verbatim := "63. Amount of fine. Where no sum is expressed to which a fine may extend, the amount of fine to which the offender is liable is unlimited, but shall not be excessive." }

def gcaS25Text : StatutoryText :=
  { act := "General Clauses Act, 1897 (Act No. X of 1897)"
    citation := "Section 25"
    pdfFile := gcaPdf
    pdfPage := 22
    verbatim := "25. Recovery of fines. Sections 63 to 70 of the Pakistan Penal Code and the | provisions of the Code of Criminal Procedure for the time being in force in relation to the issue and the execution of warrants for the levy of fines shall apply to all fines imposed under any Act Regulation, rule or bye-law unless the Act, Regulation, rule or bye-law contains an express provision to the contrary." }

/-- A fine is lawful if it lies within any ceiling the clause expresses and, where none is
expressed, is additionally not excessive (PPC s. 63, applied via General Clauses Act, 1897,
s. 25). -/
def Penalty.fineLawful (p : Penalty) (rupees : Nat) (notExcessive : Bool) : Bool :=
  p.fineWithinCap rupees && (p.fineCap.isSome || notExcessive)

/-- **PPC s. 63 / GCA s. 25:** where no ceiling is expressed, no amount is lawful once the court
finds it excessive — an unexpressed ceiling is not a licence for any sum. -/
theorem ppc63_excessive_fine_never_lawful (p : Penalty) (h : p.fineCap = none) (rupees : Nat) :
    p.fineLawful rupees false = false := by
  change (p.fineWithinCap rupees && (p.fineCap.isSome || false)) = false
  rw [h]
  exact Bool.and_false _

/-- **PPC s. 63 does not bite where a ceiling is expressed.** -/
theorem ppc63_irrelevant_when_ceiling_expressed (p : Penalty) (cap : Nat)
    (h : p.fineCap = some cap) (rupees : Nat) (e : Bool) :
    p.fineLawful rupees e = p.fineWithinCap rupees := by
  change (p.fineWithinCap rupees && (p.fineCap.isSome || e)) = p.fineWithinCap rupees
  rw [h]
  exact Bool.and_true _

/-! ### 0.2 Common immunity vocabulary and pre-1973 ouster overlay -/

/-- Kind of official-capacity conduct for which functional immunity from legal process is
claimed. Required to separate UN Schedule s. 12 (continuing immunity for words **and** acts)
from OIC Schedule Art. 11 (continuing immunity for **words spoken or written only**). -/
inductive OfficialConduct where
  | wordsSpokenOrWritten
  | actDone
  deriving DecidableEq, Repr

/-- Context for evaluating a pre-1973 statutory ouster clause (NSO 1970 s. 16; Civil Defence
Act 1952 s. 4(1)) alongside Pakistan's 1973 constitutional framework. On the face of the
pre-1973 sub-constitutional statute alone, orders are barred from being called in question in
any court; however, a pre-1973 Ordinance or Act cannot curtail the constitutional jurisdiction
conferred by Articles 184(3), 185 and 199 of the 1973 Constitution, and settled Pakistani
jurisprudence holds that ouster clauses do not shield acts that are *mala fide*,
*coram non judice*, or without jurisdiction. -/
structure OusterReviewContext where
  /-- Proceeding invokes constitutional jurisdiction (1973 Constitution Arts. 184(3), 185, 199). -/
  constitutionalJurisdiction : Bool
  /-- Impugned order or proceeding is *mala fide*, *coram non judice*, or without jurisdiction. -/
  malaFideOrCoramNonJudiceOrWithoutJurisdiction : Bool
  deriving DecidableEq, Repr

/-- Kind of measure sought against an international organization or its property. -/
inductive LegalMeasure where
  /-- Any form of legal (judicial) process short of execution. -/
  | adjudication
  /-- Any measure of execution (attachment, seizure in execution of a judgment, etc.). -/
  | execution
  deriving DecidableEq, Repr

/-- A waiver of immunity, as described by its form and its own terms. -/
structure Waiver where
  /-- Was the waiver made expressly (UN: "expressly waived" in the particular case; OIC: the
  Secretary General "decides to waive it expressly"; Fund: "expressly waives")? -/
  express         : Bool
  /-- Do the waiver's own terms purport to extend to execution? -/
  coversExecution : Bool
  deriving DecidableEq, Repr

/-- The organ of the State whose interference with an organization's property is in issue. -/
inductive StateOrgan where
  | executive
  | administrative
  | judicial
  | legislative
  deriving DecidableEq, Repr

/-- Who may waive a given person's immunity. -/
inductive WaivingAuthority where
  | memberState
  | secretaryGeneral
  | securityCouncil
  | islamicConference
  deriving DecidableEq, Repr

/-- The waiver-duty test common to UN Schedule ss. 14, 20, 23 and OIC Arts. 13, 21, 24: the
immunity would impede the course (administration) of justice **and** it can be waived without
prejudice to the purpose / interests for which it is accorded. -/
def waiverDuty (wouldImpedeJustice waivableWithoutPrejudice : Bool) : Bool :=
  wouldImpedeJustice && waivableWithoutPrejudice

theorem waiverDuty_requires_no_prejudice (impede : Bool) : waiverDuty impede false = false := by
  cases impede <;> rfl

theorem waiverDuty_requires_impediment (noPrejudice : Bool) :
    waiverDuty false noPrejudice = false := rfl


/-! ## 1. United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)

Verification notes against the official PDF (`Date: 29-05-2025`):
- **s. 2(1)** gives the Schedule (the Convention adopted on `13th day of February 1946`) the
  force of law `"Notwithstanding anything to the contrary contained in any other law"`.
- **Schedule s. 2:** immunity from **every** form of legal process unless the UN has
  **expressly** waived it **in the particular case**; `"no waiver of immunity shall extend to any
  measure of execution"`.
- **s. 3 / s. 15 / s. 18:** inviolability against executive, administrative, judicial **and**
  legislative action; ss. 11–13 do not apply against the State of nationality; ordinary
  officials have only *functional* (official-capacity) immunity — the Schedule prints **no
  personal-arrest immunity for them** (only s. 19 gives the Secretary-General and Assistant
  Secretaries-General diplomatic-envoy status).
- **Printing anomalies:** s. 11(d) reads `"visiting of through which"`; s. 18(b) reads
  `"Unite Nations"`; s. 22(b) reads `"mission’ immunity"`. The Schedule ends at s. 30 (the
  Convention's final clauses are not reproduced). -/

def unS2Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Section 2(1)"
    pdfFile := unPdf
    pdfPage := 2
    verbatim := "2. Conferment on United Nations and its representatives and officers of certain privileges and immunities. (1) Notwithstanding anything to the contrary contained in any other law, the provisions set out in the Schedule to this Act of the Convention on the Privileges and Immunities, adopted by the General Assembly of the United Nations on the 13th day of February 1946, shall have the force of law in Pakistan." }

/-- s. 2(1): the Schedule overrides any contrary law in Pakistan. -/
def unScheduleOverridesContraryLaw : Bool := true

theorem un_schedule_overrides_contrary_law : unScheduleOverridesContraryLaw = true := rfl

def unS3Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Section 3"
    pdfFile := unPdf
    pdfPage := 2
    verbatim := "3. Power to confer certain privileges and immunities on other international organisations and their representatives and officers. Where in pursuance of any international Agreement, convention or other instrument it is necessary to accord to any international organisation and its representatives and officers privileges and immunities in Pakistan similar to those contained in the provision set out in the Schedule, the Federal Government may, by notification in the official Gazette, declare that the provisions set out in the Schedule shall, subject to such modifications, if any, as it may consider necessary or expedient for giving effect to the said agreement, convention or other instrument apply mutatis mutandis to the international organisation specified in the notification and its representatives and officers, and thereupon the said provision shall apply accordingly and, notwithstanding anything to the contrary contained in any other law, shall in such application have the force of law in Pakistan." }

/-- s. 3: the Federal Government may extend the Schedule `mutatis mutandis` to another
international organisation only (i) where an international instrument makes it necessary and
(ii) by notification in the official Gazette. -/
def unS3ExtensionValid (instrumentRequiresIt gazetteNotification : Bool) : Bool :=
  instrumentRequiresIt && gazetteNotification

theorem un_s3_no_extension_without_gazette (i : Bool) : unS3ExtensionValid i false = false := by
  cases i <;> rfl

def unSchS2Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article II, Section 2"
    pdfFile := unPdf
    pdfPage := 3
    verbatim := "SECTION 2. The United Nations, its property and assets wherever located and by whomsoever held, shall enjoy immunity from every form of legal process except in so far as in any particular case it has expressly waived its immunity. It is, however, understood that no waiver of immunity shall extend to any measure of execution." }

/-- **UN Schedule s. 2:** is the Organization immune from the measure, given the waiver (if
any)? Only an **express** waiver lifts adjudicative immunity, and **no** waiver reaches
execution — whatever its terms. -/
def unOrganizationImmune (waiver : Option Waiver) : LegalMeasure → Bool
  | .adjudication => match waiver with
    | none => true
    | some w => !w.express
  | .execution => true

/-- **No waiver of immunity shall extend to any measure of execution**, even a waiver that
expressly purports to cover execution. -/
theorem un_execution_immune_despite_any_waiver (w : Option Waiver) :
    unOrganizationImmune w .execution = true := rfl

/-- An express waiver lifts immunity from adjudication. -/
theorem un_express_waiver_lifts_adjudication (c : Bool) :
    unOrganizationImmune (some ⟨true, c⟩) .adjudication = false := rfl

/-- An implied (non-express) waiver lifts nothing. -/
theorem un_implied_waiver_ineffective (c : Bool) (m : LegalMeasure) :
    unOrganizationImmune (some ⟨false, c⟩) m = true := by
  cases m <;> rfl

/-- Absent any waiver the Organization is immune from every measure. -/
theorem un_unwaived_immune (m : LegalMeasure) : unOrganizationImmune none m = true := by
  cases m <;> rfl

def unSchS3Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article II, Section 3"
    pdfFile := unPdf
    pdfPage := 3
    verbatim := "SECTION 3. The premises of the United Nations shall be inviolable. The property and assets of the United Nations, wherever located and by whomsoever held, shall be immune from search, requisition, confiscation, expropriation and any other form of interference, whether by executive, administrative, Judicial or legislative action." }

/-- **UN Schedule s. 3:** UN property is shielded from interference by **every** organ. -/
def unPropertyShielded (_ : StateOrgan) : Bool := true

theorem un_property_shielded_from_all_organs (o : StateOrgan) : unPropertyShielded o = true := rfl

def unSchS5Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article II, Section 5"
    pdfFile := unPdf
    pdfPage := 3
    verbatim := "SECTION 5. Without being restricted by financial controls, regulations or moratoria of any kind, (a) the United Nations may hold funds, gold or currency of any kind and operate accounts in any currency; (b) the United Nations shall be free to transfer its funds, gold or currency from one country to another or within any country and to convert any currency held by it into any other currency." }

/-- **UN Schedule s. 5:** transfers are `"Without being restricted by financial controls,
regulations or moratoria of any kind"` — no amount limit applies. -/
def unTransferPermitted (_amountOut _amountBroughtIn : Nat) : Bool := true

theorem un_transfer_unrestricted (o b : Nat) : unTransferPermitted o b = true := rfl

def unSchS7aText : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article II, Section 7(a)"
    pdfFile := unPdf
    pdfPage := 3
    verbatim := "SECTION 7. The United Nations, its assets, income and other property shall be:__ (a) exempt from all direct taxes; it is understood, however, that the United Nations will not claim exemption from taxes which are, in fact, no more than charges for public utility services;" }

/-- Kind of tax or charge levied on the Organization or its property. -/
inductive LevyKind where
  | directTax
  | publicUtilityCharge
  | customsOnOfficialImports
  | customsOnPublications
  | exciseOrSalesTaxInPrice
  deriving DecidableEq, Repr

def unSchS7bText : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article II, Section 7(b)-(c)"
    pdfFile := unPdf
    pdfPage := 4
    verbatim := "(b) exempt from customs duties and prohibitions and restrictions on imports and exports in respect of articles imported or exported by the United Nations for its official use. It is understood, however, that articles imported under such exemption will not be sold in the country into which they were imported except under conditions agreed with the Government of that country; (c) exempt from customs duties and prohibitions and restrictions on imports and exports in respect of its publications." }

def unSchS8Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article II, Section 8"
    pdfFile := unPdf
    pdfPage := 4
    verbatim := "SECTION 8. While the United Nations will not, as a general rule, claim exemption from excise duties and from taxes on the sale of movable and immovable property which form part of the price to be paid nevertheless when the United Nations is making important purchases for official use of property on which such duties and taxes have been charged or are chargeable, Members will, whenever possible, make appropriate administrative arrangements for the remission or return of the amount of duty or tax." }

/-- **UN Schedule ss. 7–8:** is the Organization exempt from the levy? Public-utility charges are
not claimed; excise / sales taxes forming part of the price are, as a general rule, not claimed
(s. 8 only asks Members, `"whenever possible"`, to arrange remission on important purchases). -/
def unLevyExempt : LevyKind → Bool
  | .directTax => true
  | .publicUtilityCharge => false
  | .customsOnOfficialImports => true
  | .customsOnPublications => true
  | .exciseOrSalesTaxInPrice => false

theorem un_direct_tax_exempt : unLevyExempt .directTax = true := rfl

theorem un_utility_charges_not_exempt : unLevyExempt .publicUtilityCharge = false := rfl

theorem un_excise_in_price_not_claimed : unLevyExempt .exciseOrSalesTaxInPrice = false := rfl

/-- Persons protected by the UN Schedule (Articles IV–VI). -/
inductive UNPerson where
  | memberRepresentative
  | official
  | secretaryGeneral
  | assistantSecretaryGeneral
  | expertOnMission
  deriving DecidableEq, Repr

/-- Form of protection from personal arrest. -/
inductive ArrestShield where
  /-- An express immunity from personal arrest or detention printed in the Schedule. -/
  | express
  /-- The privileges and immunities of diplomatic envoys, in accordance with international law. -/
  | asDiplomaticEnvoy
  /-- No immunity from personal arrest is printed. -/
  | none
  deriving DecidableEq, Repr

def unSchS11Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article IV, Section 11(a)"
    pdfFile := unPdf
    pdfPage := 4
    verbatim := "SECTION 11. Representatives of Members to the principal and subsidiary organs of the United Nations and to conferences convened by the United Nations, shall, while exercising their functions and during their journey to and from the place of meeting, enjoy the following privileges and immunities:__ (a) immunity from personal arrest or detention and from seizure of their personal baggage, and, in respect of words spoken or written and all acts done by them in their capacity as representatives, immunity from legal process of every kind;" }

def unSchS11gText : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article IV, Section 11(d), (g)"
    pdfFile := unPdf
    pdfPage := 5
    verbatim := "(d) exemption in respect of themselves and their spouses from immigration restrictions, aliens registration or national service obligations in the state they are visiting of through which they are passing in the exercise of their functions; | (g) such other privileges, immunities and facilities not inconsistent with the foregoing as diplomatic envoys enjoy, except that they shall have no right to claim exemption from customs duties on goods imported (otherwise than as part of their personal baggage) or from excise duties or sales taxes." }

def unSchS19Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article V, Section 19"
    pdfFile := unPdf
    pdfPage := 6
    verbatim := "SECTION 19. In addition to the immunities and privileges specified in section 18, the Secretary-General and all Assistant Secretaries-General shall be accorded in respect of themselves their spouses and minor children, the privileges and immunities, exemptions and facilities accorded to diplomatic envoys, in accordance with international law." }

def unSchS22Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article VI, Section 22(a)"
    pdfFile := unPdf
    pdfPage := 6
    verbatim := "SECTION 22. Experts (other than officials coming within the scope of Article V) performing missions for the United Nations shall be accorded such privileges and immunities as are necessary for the independent exercise of their functions during the period of their missions, including the time spent on journeys in connection with their missions. In particular they shall be accorded: (a) immunity from personal arrest or detention and from seizure of their personal baggage;" }

/-- **UN Schedule ss. 11(a), 15, 18, 19, 22(a):** protection from personal arrest.
Representatives are shielded `"while exercising their functions and during their journey"`,
**except** that under **s. 15** sections 11–13 do not apply against the authorities of the
State of which the representative is a national or which he represents or has represented;
experts are shielded `"during the period of their missions, including the time spent on
journeys"`; the Secretary-General and Assistant Secretaries-General hold diplomatic-envoy
status; s. 18 prints **no** arrest immunity for other officials. -/
def unArrestShield (p : UNPerson) (onFunctionsOrJourney againstOwnOrRepresentedState : Bool) :
    ArrestShield :=
  match p with
  | .memberRepresentative =>
    if onFunctionsOrJourney && !againstOwnOrRepresentedState then .express else .none
  | .expertOnMission => if onFunctionsOrJourney then .express else .none
  | .official => .none
  | .secretaryGeneral => .asDiplomaticEnvoy
  | .assistantSecretaryGeneral => .asDiplomaticEnvoy

theorem un_ordinary_official_no_arrest_immunity (b s : Bool) :
    unArrestShield .official b s = .none := rfl

theorem un_representative_arrest_immunity_only_on_functions :
    unArrestShield .memberRepresentative true false = .express ∧
      unArrestShield .memberRepresentative false false = .none := ⟨rfl, rfl⟩

/-- **UN Schedule s. 15:** arrest immunity under s. 11(a) is not applicable against the
representative's own State of nationality or the State he represents / has represented. -/
theorem un_s15_no_arrest_immunity_against_own_state (b : Bool) :
    unArrestShield .memberRepresentative b true = .none := by
  cases b <;> rfl

theorem un_secretary_general_diplomatic_status (b s : Bool) :
    unArrestShield .secretaryGeneral b s = .asDiplomaticEnvoy := rfl

/-- **UN Schedule s. 11(g):** representatives may claim no customs exemption on goods imported
otherwise than as part of their personal baggage. -/
def unRepresentativeCustomsExempt (partOfPersonalBaggage : Bool) : Bool := partOfPersonalBaggage

theorem un_representative_no_customs_exemption_on_other_goods :
    unRepresentativeCustomsExempt false = false := rfl

def unSchS12Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article IV, Section 12"
    pdfFile := unPdf
    pdfPage := 5
    verbatim := "SECTION 12. In order to secure, for the representatives of Members to the principal and subsidiary organs of the United Nations and to conferences convened by the United Nations, complete freedom of speech and independence in the discharge of their duties, the immunity from legal process in respect of words spoken or written and all acts done by them in discharging their duties shall continue to be accorded, notwithstanding that the persons concerned are no longer the representatives of Members." }

def unSchS15Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article IV, Section 15"
    pdfFile := unPdf
    pdfPage := 5
    verbatim := "SECTION 15. The provisions of sections 11, 12 and 13 are not applicable as between a representative and the authorities of the state of which he is a national or of which he is or has been the representative." }

def unSchS18Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article V, Section 18"
    pdfFile := unPdf
    pdfPage := 6
    verbatim := "SECTION 18. Officials of the United Nations shall:- (a) be immune from legal process in respect of words spoken or written and all acts performed by them in their official capacity; (b) be exempt from taxation on the salaries and emoluments paid to them by the Unite Nations; (c) be immune from national service obligations; (d) be immune, together with their spouses and relatives dependent on them, from immigration restrictions and alien registration; (e) be accorded the same privileges in respect of exchange facilities as are accorded to the officials of comparable ranks forming part of diplomatic missions to the Government concerned; (f) be given, together with their spouses and relatives dependent on them, the same repatriation facilities in time of international crisis as diplomatic envoys; (g) have the right to import free of duty their furniture and effects at the time of first taking up their post in the country in question." }

def unSchS22bText : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article VI, Section 22(b)"
    pdfFile := unPdf
    pdfPage := 7
    verbatim := "(b) in respect of words spoken or written and acts done by them in the course of the performance of their mission’ immunity from legal process of every kind. This immunity from legal process shall continue to be accorded notwithstanding that the persons concerned are no longer employed on missions for the United Nations;" }

/-- **UN Schedule ss. 11(a), 12, 15, 18(a), 22(b):** functional immunity from legal process for
both words spoken or written **and** acts done in the protected capacity. Under s. 12 (for
representatives) and s. 22(b) (for experts), continuing immunity covers **both** words and
acts after the person ceases to hold the post (contrast OIC Art. 11, which continues immunity
for former representatives in respect of words spoken or written only); for a representative
it is **not** available against the State of nationality or the State he represents / has
represented (s. 15). The Secretary-General's and Assistant Secretaries-General's further s. 19
diplomatic-envoy immunities are not computed here. -/
def unFunctionalProcessImmune (p : UNPerson) (_conduct : OfficialConduct)
    (_isFormerRepresentative : Bool)
    (actInProtectedCapacity againstOwnOrRepresentedState waived : Bool) : Bool :=
  match p with
  | .memberRepresentative => !againstOwnOrRepresentedState && actInProtectedCapacity && !waived
  | _ => actInProtectedCapacity && !waived

theorem un_s15_no_immunity_against_own_state (c : OfficialConduct) (f a w : Bool) :
    unFunctionalProcessImmune .memberRepresentative c f a true w = false := rfl

theorem un_s12_former_representative_retains_act_immunity :
    unFunctionalProcessImmune .memberRepresentative .actDone true true false false = true := rfl

theorem un_official_private_act_not_immune (c : OfficialConduct) (f s w : Bool) :
    unFunctionalProcessImmune .official c f false s w = false := rfl

theorem un_expert_official_act_immune_unless_waived (c : OfficialConduct) (f s : Bool) :
    unFunctionalProcessImmune .expertOnMission c f true s false = true ∧
      unFunctionalProcessImmune .expertOnMission c f true s true = false := ⟨rfl, rfl⟩

def unSchS13Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article IV, Section 13"
    pdfFile := unPdf
    pdfPage := 5
    verbatim := "SECTION 13. Where the incidence of any form of taxation depends upon residence, periods during which the representatives of Members to the principal and subsidiary organs of the United Nations and to conferences convened by the United Nations are present in a state for the discharge of their duties shall not be considered as periods of residence." }

/-- **UN Schedule s. 13:** days present in a State for the discharge of duties do not count as
residence where the incidence of tax depends on residence. -/
def unTaxResidenceDays (daysPresent dutyDays : Nat) : Nat := daysPresent - dutyDays

theorem un_duty_days_never_residence (present duty : Nat) (h : present ≤ duty) :
    unTaxResidenceDays present duty = 0 :=
  z_sub_eq_zero_of_le h

def unSchS14Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article IV, Section 14"
    pdfFile := unPdf
    pdfPage := 5
    verbatim := "SECTION 14. Privileges and immunities are accorded to the representatives of Members not for the personal benefit of the individuals themselves but in order to safeguard the independent exercise of their functions in connection with the United Nations. Consequently a Member not only has the right but is under a duty to waive the immunity of its representative in any case where in the opinion of the Member the immunity would impede the course of justice, and it can be waived without prejudice to the purpose for which the immunity is accorded." }

def unSchS20Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article V, Section 20"
    pdfFile := unPdf
    pdfPage := 6
    verbatim := "SECTION 20. Privileges and immunities are granted to officials in the interests of the United Nations and not for the personal benefit of the individuals themselves. The Secretary-General shall have the right and the duty to waive the immunity of any official in any case where, in his opinion, the immunity would impede the course of justice and can be waived without prejudice to the interests of the United Nations. In the case of the Secretary-General, the Security Council shall have the right to waive immunity." }

def unSchS23Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article VI, Section 23"
    pdfFile := unPdf
    pdfPage := 7
    verbatim := "SECTION 23. Privileges and immunities are granted to experts in the interests of the United Nations and not for the personal benefit of the individuals themselves. The Secretary-General shall have the right and the duty to waive the immunity of any expert in any case where, in his opinion, the immunity would impede the course of justice and it can be waived without prejudice to the interests of the United Nations." }

/-- **UN Schedule ss. 14, 20, 23:** who may waive each person's immunity. The Secretary-General
waives for officials and experts; for the Secretary-General himself `"the Security Council
shall have the right to waive immunity"`. -/
def unWaivingAuthority : UNPerson → WaivingAuthority
  | .memberRepresentative => .memberState
  | .official => .secretaryGeneral
  | .assistantSecretaryGeneral => .secretaryGeneral
  | .secretaryGeneral => .securityCouncil
  | .expertOnMission => .secretaryGeneral

/-- The Secretary-General cannot waive his own immunity. -/
theorem un_secretary_general_not_self_waiving :
    unWaivingAuthority .secretaryGeneral ≠ .secretaryGeneral := by decide +kernel

theorem un_secretary_general_waived_by_security_council :
    unWaivingAuthority .secretaryGeneral = .securityCouncil := rfl

theorem un_representative_waived_by_member :
    unWaivingAuthority .memberRepresentative = .memberState := rfl

/-- **UN Schedule s. 18(g):** duty-free import of furniture and effects `"at the time of first
taking up their post"`; no numeric window and no host-national carve-out is printed. -/
def unFurnitureDutyFree (atTimeOfFirstTakingUpPost : Bool) : Bool := atTimeOfFirstTakingUpPost

def unSchS29Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article VIII, Section 29(b)"
    pdfFile := unPdf
    pdfPage := 8
    verbatim := "(b) disputes involving any official of the United Nations who by reason of his official position enjoys immunity, if immunity has not been waived by the Secretary-General." }

/-- **UN Schedule s. 29(b):** the UN must provide a mode of settlement for disputes involving an
official who enjoys immunity by reason of his position, **if immunity has not been waived**. -/
def unSettlementModeRequired (officialEnjoysImmunity waivedBySecretaryGeneral : Bool) : Bool :=
  officialEnjoysImmunity && !waivedBySecretaryGeneral

theorem un_s29_no_settlement_duty_once_waived (i : Bool) :
    unSettlementModeRequired i true = false := by
  cases i <;> rfl

def unSchS30Text : StatutoryText :=
  { act := "United Nations (Privileges and Immunities) Act, 1948 (Act No. XX of 1948)"
    citation := "Schedule, Article VIII, Section 30"
    pdfFile := unPdf
    pdfPage := 8
    verbatim := "SECTION 30. All differences arising out of the interpretation or application of the present Convention shall be referred to the International Court of Justice, unless in any case it is agreed by the parties to have recourse to another mode of settlement. If a difference arises between the United Nations on the one hand and a Member on other hand, a request shall be made for an advisory opinion on any legal question involved in accordance with Article 96 of the Charter and Article 65 of the Statute of the Court. The opinion given by the Court shall be accepted as decisive by the parties." }

/-- **UN Schedule s. 30:** differences go to the ICJ unless the parties agree another mode; in a
UN–Member difference the advisory opinion `"shall be accepted as decisive by the parties"`. -/
def unDisputeForumIsICJ (partiesAgreedOtherMode : Bool) : Bool := !partiesAgreedOtherMode

theorem un_icj_default_forum : unDisputeForumIsICJ false = true := rfl


/-! ## 2. Organization of the Islamic Conference (Immunities and Privileges) Act, 1977
(Act No. XV of 1977)

Verification notes against the official PDF (`Last Uploaded on 22.9.2023`):
- **Art. 2:** immunity from every form of legal process `"unless the Secretary General decides
  to waive it expressly"`; `"no waiving of immunity shall extend in any measure of execution"`.
- **Art. 3** shields premises / property from interference `"by executive action"` **only** —
  narrower than UN s. 3 (all four organs) and Fund / Bank s. 4 (executive or legislative).
- **Art. 5** makes holding and transferring funds subject to Member-State law, and bars
  transferring restricted funds out of a State **in excess of the amount brought in**.
- **Art. 19(c)(4):** duty-free furniture `"within a year"`, for officials **other than the
  nationals of the host country** (UN s. 18(g) prints neither limit).
- **Art. 21:** Secretary General waives for ordinary officials; for the Secretary General,
  Assistant Secretary General and senior officials (Art. 20) immunity `"is not to be waived
  except by approval of the Conference"`.
- **Art. 11 vs. UN s. 12:** Art. 10(b) covers serving representatives for `"words spoken or
  written and acts done"`, but Art. 11 continues a former representative's immunity **only**
  `"in respect of words spoken or written"` — omitting acts done (unlike UN Schedule s. 12 and
  OIC Art. 23(b) for experts).
- **Art. 14** disapplies Articles 10, 11 and 12 (both arrest and process immunity) against the
  representative's State of nationality; it is garbled in print: `"... of which he is a
  national, or the approval of the State concerned"`; Art. 31: immunity is `"official immunity
  and not personal"`. -/

def oicS2Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Sections 2 and 3"
    pdfFile := oicPdf
    pdfPage := 2
    verbatim := "2. Provisions of the Agreement. Notwithstanding anything contained in any other law for the time being in force, the provisions of the Agreement on Immunities and Privileges of the Organization of the Islamic Conference set out in the Schedule shall, subject to the other provisions of this Act, have the force of law in Pakistan. | 3. Certificate of the Federal Government. If any question arises whether or not any person is entitled to any privileges or immunities under this Act, a certificate issued by or under the authority of the Federal Government stating any fact relating to that question shall be conclusive evidence of that fact." }

/-- **OIC Act s. 3:** on any entitlement question, a Federal Government certificate stating a
fact is conclusive evidence of that fact; other evidence decides only in its absence. -/
def oicFactFound (federalCertificate : Option Bool) (otherEvidence : Bool) : Bool :=
  match federalCertificate with
  | some c => c
  | none => otherEvidence

theorem oic_certificate_conclusive (c e : Bool) : oicFactFound (some c) e = c := rfl

def oicArt2Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 2"
    pdfFile := oicPdf
    pdfPage := 3
    verbatim := "Article 2.-The Organization of the Islamic Conference, its property and assets, wherever located shall enjoy immunity from every form of legal process unless the Secretary General decides to waive it expressly. It is, however, understood that no waiving of immunity shall extend in any measure of execution." }

/-- **OIC Art. 2:** immunity from legal process unless the Secretary General **decides** to
waive it **expressly**; no waiver reaches execution. -/
def oicOrganizationImmune (secretaryGeneralExpressWaiver : Bool) : LegalMeasure → Bool
  | .adjudication => !secretaryGeneralExpressWaiver
  | .execution => true

theorem oic_execution_immune_despite_waiver (w : Bool) :
    oicOrganizationImmune w .execution = true := rfl

theorem oic_express_waiver_lifts_adjudication : oicOrganizationImmune true .adjudication = false :=
  rfl

def oicArt3Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 3"
    pdfFile := oicPdf
    pdfPage := 3
    verbatim := "Article 3 -The premises occupied by the Organization of the Islamic Conference shall be inviolable. Its property and assets wherever located shall be immune from search, requisition, confiscation, expropriation and any other form of interference, by executive action." }

/-- **OIC Art. 3:** property is shielded from interference `"by executive action"` only. -/
def oicPropertyShielded : StateOrgan → Bool
  | .executive => true
  | _ => false

/-- Art. 3 is narrower than UN Schedule s. 3: it does not reach legislative interference. -/
theorem oic_art3_narrower_than_un_s3 :
    oicPropertyShielded .legislative = false ∧ unPropertyShielded .legislative = true :=
  ⟨rfl, rfl⟩

def oicArt5_1Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 5(1)"
    pdfFile := oicPdf
    pdfPage := 3
    verbatim := "Article 5.- The organization may, (1) Hold funds, gold or currency of any kind and operate accounts in any currency according to laws and regulations in force in Member States." }

def oicArt5Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 5(2)"
    pdfFile := oicPdf
    pdfPage := 4
    verbatim := "(2) Be free to transfer its funds, gold or currency from one country to another, or within the country itself and to convert it to any currency according to the laws in force. The Organization may not, in contravention of any regulations prevailing, transfer any amount of funds subjected to special restrictions, from one State, in excess of any amount it has brought into that State." }

/-- **OIC Art. 5(2):** restricted funds may not be transferred out of a State in excess of the
amount the Organization brought into that State. -/
def oicRestrictedTransferPermitted (amountOut amountBroughtIn : Nat) : Bool :=
  decide (amountOut ≤ amountBroughtIn)

theorem oic_restricted_transfer_cap (b : Nat) :
    oicRestrictedTransferPermitted b b = true ∧
      oicRestrictedTransferPermitted (b + 1) b = false :=
  ⟨decide_eq_true (Nat.le_refl b), decide_eq_false (Nat.not_succ_le_self b)⟩

/-- The UN Schedule prints no such cap: an excess transfer barred for the OIC is permitted to
the UN. -/
theorem oic_vs_un_excess_transfer :
    oicRestrictedTransferPermitted 101 100 = false ∧ unTransferPermitted 101 100 = true := by
  decide +kernel

def oicArt7Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 7(a)"
    pdfFile := oicPdf
    pdfPage := 4
    verbatim := "Article 7.-The Organization of the Islamic Conference, its movable or immovable property and its assets shall be: (a) Exempt from all direct taxes, except for those which are no more than charges for public utility services." }

/-- **OIC Art. 7(a):** exempt from all direct taxes except charges for public utility services. -/
def oicDirectLevyExempt : LevyKind → Bool
  | .directTax => true
  | .publicUtilityCharge => false
  | .customsOnOfficialImports => true
  | .customsOnPublications => true
  | .exciseOrSalesTaxInPrice => false

theorem oic_utility_charges_not_exempt : oicDirectLevyExempt .publicUtilityCharge = false := rfl

/-- Persons protected by the OIC Agreement (Chapters IV–VI). -/
inductive OICPerson where
  | memberRepresentative
  | permanentRepresentative
  | ordinaryOfficial
  | secretaryGeneral
  | assistantSecretaryGeneral
  | seniorOfficial
  | expert
  deriving DecidableEq, Repr

def oicArt10Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 10(a)"
    pdfFile := oicPdf
    pdfPage := 4
    verbatim := "Article 10.-Representatives of Member States to the Principal and subsidiary organs and conferences convened by the organization, shall while exercising their functions and during the journey to and from the place of the meeting, enjoy the following immunities and privileges: (a) Immunity from personal arrest or detention and from seizure of their personal baggage." }

def oicArt10bText : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 10(b), (h)"
    pdfFile := oicPdf
    pdfPage := 5
    verbatim := "(b) Immunity from legal process of any kind in respect of words spoken or written and acts done by them in their capacity as representatives. | (h) Such other immunities and facilities, not inconsistent with the foregoing as diplomatic envoys, except that they shall have no right to claim exemptions from custom and excise duties on articles imported other than their personal baggage." }

def oicArt11Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 11"
    pdfFile := oicPdf
    pdfPage := 5
    verbatim := "Article 11.-Representatives of Member States in the Principal and subsidiary organs of the Organisation of the Islamic Conference and in conferences convened by the Organization, shall enjoy immunity from legal process in respect of words spoken or written, in discharging their duties as representatives of their States in the organs of the Organization of the Islamic Conference notwithstanding that the persons concerned are no longer the representatives of Member States." }

def oicArt14Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 14"
    pdfFile := oicPdf
    pdfPage := 5
    verbatim := "Article 14.-The provisions of Articles 10, 11 and 12 are not applicable as between a representative and the authorities of the State of which he is a national, or the approval of the State concerned." }

/-- **OIC Arts. 10(a), 14:** a representative of a Member State enjoys immunity from personal
arrest or detention while exercising functions and during the journey, **except** that Art. 14
disapplies Articles 10–12 against the authorities of the State of which he is a national. -/
def oicRepresentativeArrestImmune (onFunctionsOrJourney againstStateOfNationality : Bool) : Bool :=
  onFunctionsOrJourney && !againstStateOfNationality

theorem oic_art14_no_arrest_immunity_against_own_state (b : Bool) :
    oicRepresentativeArrestImmune b true = false := by
  cases b <;> rfl

/-- **OIC Arts. 10(b), 11, 14, 19(a), 23(b):** functional immunity from legal process in the
protected capacity. Serving representatives (Art. 10(b)), officials (Art. 19(a)), and experts
during or after their mission (Art. 23(b)) enjoy immunity for both words spoken/written and
acts done. For a **former** representative (Art. 11), however, continuing immunity covers
**only** `"words spoken or written"` — **not** acts done (diverging from UN Schedule s. 12).
Under Art. 14, Articles 10–12 are not applicable against the representative's State of
nationality. (Diplomatic-envoy immunities of permanent representatives under Art. 16 and senior
officials under Art. 20 are not computed here.) -/
def oicFunctionalProcessImmune (p : OICPerson) (conduct : OfficialConduct)
    (isFormerRepresentative actInProtectedCapacity againstStateOfNationality waived : Bool) :
    Bool :=
  match p with
  | .memberRepresentative =>
    let conductCovered :=
      if isFormerRepresentative then
        match conduct with
        | .wordsSpokenOrWritten => true
        | .actDone => false
      else true
    !againstStateOfNationality && actInProtectedCapacity && conductCovered && !waived
  | _ => actInProtectedCapacity && !waived

theorem oic_art14_no_immunity_against_own_state (c : OfficialConduct) (f a w : Bool) :
    oicFunctionalProcessImmune .memberRepresentative c f a true w = false := rfl

/-- **OIC Art. 11:** a former representative has **no** continuing immunity for acts done (only
for words spoken or written). -/
theorem oic_art11_former_representative_no_act_immunity (a s w : Bool) :
    oicFunctionalProcessImmune .memberRepresentative .actDone true a s w = false := by
  cases s <;> cases a <;> cases w <;> rfl

/-- **Cross-treaty divergence (UN Schedule s. 12 vs. OIC Art. 11):** UN s. 12 continues a former
representative's immunity for `"words spoken or written and all acts done"`; OIC Art. 11
continues it **only** `"in respect of words spoken or written"`. For a former representative
sued over an unwaived official act by another State, UN s. 12 shields him while OIC Art. 11
does not — whereas OIC Art. 11 continues to shield spoken/written words, and OIC Art. 10(b)
shields acts while still serving. -/
theorem un_vs_oic_former_representative_acts_divergence :
    unFunctionalProcessImmune .memberRepresentative .actDone true true false false = true ∧
      oicFunctionalProcessImmune .memberRepresentative .actDone true true false false = false ∧
      oicFunctionalProcessImmune .memberRepresentative .wordsSpokenOrWritten true true false false = true ∧
      oicFunctionalProcessImmune .memberRepresentative .actDone false true false false = true :=
  ⟨rfl, rfl, rfl, rfl⟩

def oicArt13Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 13"
    pdfFile := oicPdf
    pdfPage := 5
    verbatim := "Article 13.-Immunities and privileges are accorded to the representatives of Member States, not for their personal benefits, but in order to safeguard the independent exercise of their functions in connection with the Organization. Consequently, Member States are under a duty to waive the immunity of its representatives in any case where that immunity would impede the course of justice and if it can be waived without prejudice to the purpose for which the immunity is accorded." }

def oicArt16Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 16"
    pdfFile := oicPdf
    pdfPage := 6
    verbatim := "Article 16.-Permanent State representatives shall enjoy, during the period of their representing their State in the organs of the Organization of the Islamic Conference, such immunities and privileges as are enjoyed by diplomatic envoys." }

def oicArt19Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 19"
    pdfFile := oicPdf
    pdfPage := 6
    verbatim := "Article 19.-(I) Officials of the General Secretariat of the Organization of the Islamic Conference shall, regardless of their nationality, enjoy the following immunities and privileges:- (a) Immunity from legal process, in respect of words spoken or written and all acts performed by them in their official capacity. (b) Exemption from taxation on their salaries and emoluments paid or to be paid to them by the organization. (c) Furthermore, officials of the General Secretariat other than the nationals of the host country, shall enjoy: (1) Together with their spouses and relatives dependent on them, immunity from immigration restrictions and aliens registration. (2) Facilities as accorded to diplomatic envoys of their ranks, accredited with the Government concerned, in respect of the regulations-relevant to exchange. (3) Facilities as accorded to diplomatic envoys, in times of international crisis, as regards their repatriation. (4) The right to import, free of duty, their furniture and effects, within a year from the time of first taking up their posts in the country in question." }

/-- **OIC Art. 19(c)(4):** duty-free import of furniture and effects only for officials **other
than host-country nationals**, and only **within a year** from first taking up the post
(calendar-date `ymd` clock, aligned via `withinCalendarYears 1` with Tea s. 24(2) and MOF
Schedule para. 13). -/
def oicFurnitureDutyFree (hostNational : Bool) (takeUpDate importDate : Nat) : Bool :=
  !hostNational && withinCalendarYears 1 takeUpDate importDate

theorem oic_furniture_host_national_excluded (t i : Nat) :
    oicFurnitureDutyFree true t i = false := rfl

theorem oic_furniture_one_year_anniversary (t : Nat) :
    oicFurnitureDutyFree false t (t + 10000) = true :=
  withinCalendarYears_anniversary 1 t

theorem oic_furniture_window_closed (t : Nat) :
    oicFurnitureDutyFree false t (t + 10000 + 1) = false :=
  withinCalendarYears_day_after_anniversary 1 t

/-- Intra-month precision: post taken up `15 Jan 2024`; import on `15 Jan 2025` is timely,
whereas import on `20 Jan 2025` (same month, past the 1-year anniversary) is late. -/
theorem oic_furniture_calendar_day_boundary :
    oicFurnitureDutyFree false (ymd 2024 1 15) (ymd 2025 1 15) = true ∧
      oicFurnitureDutyFree false (ymd 2024 1 15) (ymd 2025 1 20) = false := by decide +kernel

/-- UN s. 18(g) is tied to the time of first taking up the post; the OIC Agreement gives a
full year but denies host-country nationals entirely. -/
theorem un_vs_oic_furniture :
    unFurnitureDutyFree true = true ∧
      oicFurnitureDutyFree true (ymd 2024 1 15) (ymd 2024 1 15) = false := ⟨rfl, rfl⟩

def oicArt20Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 20"
    pdfFile := oicPdf
    pdfPage := 6
    verbatim := "Article 20.-Further to the immunities and privileges provided for by the two preceding articles, the Secretary General, Assistant Secretary General and senior officials, together with their spouses and their minor children, shall enjoy immunities and privileges, which are accorded, in accordance with international law, to diplomatic envoys, each according to his rank." }

def oicArt21Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 21"
    pdfFile := oicPdf
    pdfPage := 7
    verbatim := "Article 21.-Immunities and privileges are accorded to officials to safeguard the interests of the Organization and to enable it to accomplish its aims. The Secretary General has the right and is under the duty to waive the immunity of officials of the General Secretariat, not specified in the foregoing article, in any case where, in his opinion, the immunity would impede the administration of justice and can be waived without prejudice to the interests of the Organization. As to officials provided for in that article, the immunity is not to be waived except by approval of the Conference." }

def oicArt24Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 24"
    pdfFile := oicPdf
    pdfPage := 7
    verbatim := "Article 24.-Immunities and privileges are granted to experts: in the interest of the Organization. The Secretary General shall have the right and the duty to waive the immunity in any case where, in his opinion, the immunity would impede the course of justice and it can be waived without prejudice to the interests of the Organization." }

/-- **OIC Arts. 13, 21, 24:** who may waive. Art. 20 persons (Secretary General, Assistant
Secretary General, senior officials) only `"by approval of the Conference"`. -/
def oicWaivingAuthority : OICPerson → WaivingAuthority
  | .memberRepresentative => .memberState
  | .permanentRepresentative => .memberState
  | .ordinaryOfficial => .secretaryGeneral
  | .secretaryGeneral => .islamicConference
  | .assistantSecretaryGeneral => .islamicConference
  | .seniorOfficial => .islamicConference
  | .expert => .secretaryGeneral

/-- An Assistant Secretary-General's immunity is waived by the UN Secretary-General, but an OIC
Assistant Secretary General's only by the Conference. -/
theorem un_vs_oic_assistant_secretary_general_waiver :
    unWaivingAuthority .assistantSecretaryGeneral = .secretaryGeneral ∧
      oicWaivingAuthority .assistantSecretaryGeneral = .islamicConference := ⟨rfl, rfl⟩

/-- The OIC Secretary General's own immunity is waived by the Conference (UN: Security Council). -/
theorem oic_secretary_general_waived_by_conference :
    oicWaivingAuthority .secretaryGeneral = .islamicConference ∧
      unWaivingAuthority .secretaryGeneral = .securityCouncil := ⟨rfl, rfl⟩

def oicArt23Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Article 23(a)-(b)"
    pdfFile := oicPdf
    pdfPage := 7
    verbatim := "Article 23.- Experts (other than officials coming within the scope of Chapter V) performing missions for the Organization of the Islamic Conference shall be accorded, in execution of a resolution to be adopted by its Conference, such immunities and privileges, necessary for the fulfilment of that mission, more specifically: (a) Immunity from personal arrest or detention and from seizure of their personal baggage except in emergency cases as decided by the concerned state upon consultation with the Secretary General. (b) Immunity from legal process, even after termination of their mission, in respect of words spoken or written and acts done by them in the course of the performance of their mission." }

/-- **OIC Art. 23(a):** an expert's immunity from personal arrest yields only `"in emergency
cases as decided by the concerned state upon consultation with the Secretary General"` — the
State's decision **and** the consultation are both required. -/
def oicExpertArrestImmune (emergencyDecidedByState consultedSecretaryGeneral : Bool) : Bool :=
  !(emergencyDecidedByState && consultedSecretaryGeneral)

theorem oic_expert_emergency_needs_consultation :
    oicExpertArrestImmune true false = true ∧ oicExpertArrestImmune true true = false :=
  ⟨rfl, rfl⟩

/-- The UN Schedule s. 22(a) prints no emergency exception for experts on mission. -/
theorem un_expert_no_emergency_exception (s : Bool) :
    unArrestShield .expertOnMission true s = .express := rfl

def oicArt31Text : StatutoryText :=
  { act := "Organization of the Islamic Conference (Immunities and Privileges) Act, 1977 (Act No. XV of 1977)"
    citation := "Schedule, Articles 30 and 31"
    pdfFile := oicPdf
    pdfPage := 8
    verbatim := "Article 30.-Nothing under the provisions of this Agreement shall affect the authority of a Member State to take such measures as are deemed appropriate for the safety of its territory or the establishment of security and maintenance of public order. | Article 31-The Immunity whenever provided in this Convention either clearly or inclusively-means official immunity and not personal." }

/-- **OIC Art. 30:** nothing in the Agreement affects a Member State's measures for the safety
of its territory, security or public order. -/
def oicSecurityMeasureSaved (_measureForSafetyOrPublicOrder : Bool) : Bool := true

theorem oic_art30_security_saved (b : Bool) : oicSecurityMeasureSaved b = true := rfl


/-! ## 3. International Monetary Fund and Bank Act, 1950 (Act No. XLIII of 1950)

Verification notes against the official PDF (`Date: 03-02-2025`):
- **Fund Art. IX s. 3:** immunity from every form of judicial process `"except to the extent that
  it expressly waives its immunity for the purpose of any proceedings or by the terms of any
  contract"` — **no clause reserves execution** (contrast UN s. 2 / OIC Art. 2).
- **Bank Art. VII s. 3:** no general immunity; actions lie in a member's competent court where
  the Bank has an office / agent for process / issued or guaranteed securities; **no action by
  members or persons deriving claims from members**; assets immune from seizure, attachment or
  execution **before final judgment**.
- **Bank s. 9(d)** (guaranteed securities) protects only against a sole office-location basis,
  **not** a place-or-currency-of-issue basis (contrast s. 9(c)).
- **s. 5 proviso** narrows the s. 9 tax immunity: no duty-free import without resale
  restriction; no exemption from taxes forming part of the price; **s. 5A:** no tax on SDRs.
- **Printing anomaly:** Bank Art. VII s. 9(d)(ii) (p. 9) prints `"location of any office of
  place of business"` (`"of"` for `"or"`). -/

def imfS3Text : StatutoryText :=
  { act := "International Monetary Fund and Bank Act, 1950 (Act No. XLIII of 1950)"
    citation := "Section 3"
    pdfFile := imfPdf
    pdfPage := 4
    verbatim := "3. State Bank to be depository for International Fund and Bank. The State Bank of Pakistan (hereinafter referred to as the State Bank) shall be the depository of the Pakistan currency holdings of the International Fund and International Bank." }

def imfS4Text : StatutoryText :=
  { act := "International Monetary Fund and Bank Act, 1950 (Act No. XLIII of 1950)"
    citation := "Section 4(3), (5)"
    pdfFile := imfPdf
    pdfPage := 4
    verbatim := "(3) No information obtained under this section shall be furnished to the International Fund in such detail as to disclose the affairs of any person | (5) No prosecution for an offence in respect of any information required to be furnished under this section shall be instituted except with the previous sanction of the Federal Government." }

/-- **s. 4(5):** prosecution concerning information required under s. 4 only with the Federal
Government's previous sanction. -/
def imfInformationProsecutionInstitutable (federalSanction : Bool) : Bool := federalSanction

theorem imf_no_prosecution_without_sanction :
    imfInformationProsecutionInstitutable false = false := rfl

def imfS5Text : StatutoryText :=
  { act := "International Monetary Fund and Bank Act, 1950 (Act No. XLIII of 1950)"
    citation := "Section 5 and proviso"
    pdfFile := imfPdf
    pdfPage := 5
    verbatim := "5. Certain provisions of Agreements to have force of law. Notwithstanding anything to the contrary contained in any other law, the provisions of the Fund and Bank Agreements set out in the Schedule shall have the force of law in Pakistan: Provided that nothing in section 9 of Article IX of the Fund Agreement or in section 9 of Article VII of the Bank Agreement shall be construed as___ (a) entitling the International Fund or International Bank to import into Pakistan goods free of any duty of customs without any restriction on their subsequent sale therein, or (b) conferring on the International Fund or International Bank any exemption from duties or taxes which form part of the price of goods sold or which are in fact no more than charges for services rendered." }

def imfS5AText : StatutoryText :=
  { act := "International Monetary Fund and Bank Act, 1950 (Act No. XLIII of 1950)"
    citation := "Section 5A"
    pdfFile := imfPdf
    pdfPage := 5
    verbatim := "5A. Special drawing rights not to be taxed.-Without prejudice to the privileges and immunities specified in Part I of the Schedule, no tax of any kind shall be levied on special drawing rights or on operations or transactions in special drawing rights." }

/-- **s. 5 proviso and s. 5A:** may the Fund / Bank claim the exemption? Duty-free import only
where resale is restricted; never for taxes forming part of the price or charges for
services; SDRs and SDR transactions are never taxed. -/
def imfDutyFreeImportClaimable (subsequentSaleRestricted : Bool) : Bool := subsequentSaleRestricted

def imfPriceTaxExemptionClaimable : Bool := false

def imfSdrTaxable : Bool := false

theorem imf_s5_proviso_no_unrestricted_duty_free_import :
    imfDutyFreeImportClaimable false = false := rfl

theorem imf_s5_proviso_no_price_tax_exemption : imfPriceTaxExemptionClaimable = false := rfl

theorem imf_s5A_sdr_never_taxed : imfSdrTaxable = false := rfl

def imfFundArt8Text : StatutoryText :=
  { act := "International Monetary Fund and Bank Act, 1950 (Act No. XLIII of 1950)"
    citation := "Schedule, Part I (Fund Agreement), Article VIII, Section 2(b)"
    pdfFile := imfPdf
    pdfPage := 6
    verbatim := "Paragraph (b) of section 2 of Article VIII.___ Exchange contracts which involve the currency of any member and which are contrary to the exchange control regulations of that member maintained or imposed consistently with this Agreement shall be unenforceable in the territories of any member." }

/-- **Fund Art. VIII s. 2(b):** an exchange contract involving a member's currency and contrary
to that member's exchange-control regulations (maintained consistently with the Agreement) is
unenforceable in Pakistan. -/
def imfExchangeContractEnforceable
    (involvesMemberCurrency contraryToItsRegulations regulationsConsistentWithAgreement : Bool) :
    Bool :=
  !(involvesMemberCurrency && contraryToItsRegulations && regulationsConsistentWithAgreement)

theorem imf_contrary_exchange_contract_unenforceable :
    imfExchangeContractEnforceable true true true = false := rfl

/-- Regulations inconsistent with the Agreement do not render the contract unenforceable. -/
theorem imf_inconsistent_regulations_no_bar (a b : Bool) :
    imfExchangeContractEnforceable a b false = true := by
  cases a <;> cases b <;> rfl

def imfFundS3Text : StatutoryText :=
  { act := "International Monetary Fund and Bank Act, 1950 (Act No. XLIII of 1950)"
    citation := "Schedule, Part I (Fund Agreement), Article IX, Sections 3-4"
    pdfFile := imfPdf
    pdfPage := 6
    verbatim := "Section 3. Immunity from judicial process.___ The Fund, its property and its assets, wherever located and by whomsoever held, shall enjoy immunity from every form of judicial process except to the extent that it expressly waives its immunity for the purpose of any proceedings or by the terms of any contract. Section 4. Immunity from other action.___ Property and assets of the Fund, wherever located and by whomsoever held, shall be immune from search requisition, confiscation, expropriation or any other form of seizure by executive or legislative action." }

/-- **Fund Art. IX s. 3:** immunity except to the extent expressly waived — the waiver's own
terms govern, including whether it reaches execution. -/
def imfFundImmune (waiver : Option Waiver) : LegalMeasure → Bool
  | .adjudication => match waiver with
    | none => true
    | some w => !w.express
  | .execution => match waiver with
    | none => true
    | some w => !(w.express && w.coversExecution)

/-- **Divergence:** an express waiver covering execution exposes the Fund to execution, but can
never expose the United Nations (Schedule s. 2). -/
theorem fund_vs_un_execution_waiver :
    imfFundImmune (some ⟨true, true⟩) .execution = false ∧
      unOrganizationImmune (some ⟨true, true⟩) .execution = true := ⟨rfl, rfl⟩

/-- **Fund / Bank s. 4:** property shielded from seizure `"by executive or legislative action"`. -/
def imfPropertyShielded : StateOrgan → Bool
  | .executive => true
  | .legislative => true
  | _ => false

theorem imf_property_shield_vs_oic :
    imfPropertyShielded .legislative = true ∧ oicPropertyShielded .legislative = false :=
  ⟨rfl, rfl⟩

def imfFundS8Text : StatutoryText :=
  { act := "International Monetary Fund and Bank Act, 1950 (Act No. XLIII of 1950)"
    citation := "Schedule, Part I (Fund Agreement), Article IX, Section 8(i)-(ii)"
    pdfFile := imfPdf
    pdfPage := 7
    verbatim := "Section 8. Immunities and privileges of officers and employees.___ All governors, executive directors, alternates, officers and employees of the Fund___ (i) shall be immune from legal process with respect to acts performed by them in their official capacity except when the Fund waives this immunity; (ii) not being local nationals, shall be granted the same immunities from immigration restrictions, alien registration requirements and national service obligations and the same facilities as regards exchange restrictions as are accorded by members to the representatives, officials, and employees of comparable rank of other members;" }

/-- **Fund Art. IX s. 8(i) / Bank Art. VII s. 8(i):** governors, executive directors,
alternates, officers and employees are immune for official acts `"except when the Fund [Bank]
waives this immunity"`; s. 8(ii) immigration / exchange facilities only `"not being local
nationals"`. -/
def imfOfficerProcessImmune (officialAct institutionWaived : Bool) : Bool :=
  officialAct && !institutionWaived

def imfOfficerImmigrationFacilities (localNational : Bool) : Bool := !localNational

theorem imf_officer_private_act_not_immune (w : Bool) : imfOfficerProcessImmune false w = false :=
  rfl

theorem imf_local_national_no_immigration_facilities :
    imfOfficerImmigrationFacilities true = false := rfl

def imfFundS9Text : StatutoryText :=
  { act := "International Monetary Fund and Bank Act, 1950 (Act No. XLIII of 1950)"
    citation := "Schedule, Part I (Fund Agreement), Article IX, Section 9"
    pdfFile := imfPdf
    pdfPage := 7
    verbatim := "Section 9. Immunities from taxation.___ (a) The Fund, its assets, property, income and its operations and transactions authorised by this Agreement, shall be immune from all taxation and from all customs duties. The Fund shall also be immune from liability for the collection or payment of any tax or duty. (b) No tax shall be levied on or in respect of salaries and emoluments paid by the Fund to executive directors, alternates, officers or employees of the Fund who are not local citizens, local subjects, or other local nationals. (c) No taxation of any kind shall be levied on any obligation or security issued by the Fund, including any dividend or interest thereon, by whomsoever held___ (i) which discriminates against such obligation or security solely because of its origin; or (ii) if the sole jurisdictional basis for such taxation is the place or currency in which it is issued, made payable or paid, or the location of any office or place of business maintained by the Fund." }

/-- **Fund / Bank s. 9(b):** no tax on salaries of executive directors, alternates, officers or
employees who are **not** local citizens, subjects or nationals. -/
def imfSalaryShieldedFromTax (localNational : Bool) : Bool := !localNational

theorem imf_local_national_salary_not_shielded : imfSalaryShieldedFromTax true = false := rfl

/-- A tax on an obligation or security, by its jurisdictional features. -/
structure SecurityTax where
  discriminatesSolelyByOrigin      : Bool
  soleBasisPlaceOrCurrencyOfIssue  : Bool
  soleBasisOfficeLocation          : Bool
  deriving DecidableEq, Repr

/-- **Fund s. 9(c) / Bank s. 9(c):** tax barred on securities **issued** by the institution if
it discriminates solely by origin, or its sole basis is place / currency of issue, payment or
the location of an office. -/
def imfIssuedSecurityTaxBarred (t : SecurityTax) : Bool :=
  t.discriminatesSolelyByOrigin || t.soleBasisPlaceOrCurrencyOfIssue || t.soleBasisOfficeLocation

def imfBankS3Text : StatutoryText :=
  { act := "International Monetary Fund and Bank Act, 1950 (Act No. XLIII of 1950)"
    citation := "Schedule, Part II (Bank Agreement), Article VII, Sections 3-4"
    pdfFile := imfPdf
    pdfPage := 8
    verbatim := "Section 3. Position of the Bank with regard to judicial process.____ Actions may be brought against the Bank only in a court of competent jurisdiction in the territories of a member in which the Bank has an office, has appointed an agent for the purpose of accepting service or notice of process, or has issued or guaranteed securities. No actions shall, however, be brought by members or persons acting for or deriving claims from members. The property and assets of the Bank shall, wheresoever located and by whomsoever held, be immune from all forms of seizure, attachment or execution before the delivery of final judgment against the Bank. Section 4. Immunity of assets from seizure.___ Property and assets of the Bank, wherever located and by whomsoever held, shall be immune from search, requisition, confiscation, expropriation or any other form of seizure by executive or legislative action." }

/-- **Bank Art. VII s. 3:** an action against the Bank is maintainable only in a member's
competent court where the Bank has an office, an agent for service, or has issued or guaranteed
securities — and never by members or persons acting for or deriving claims from members. -/
def imfBankActionMaintainable
    (hasOffice hasAgentForProcess issuedOrGuaranteedSecurities byMemberOrDerivingFromMember :
      Bool) : Bool :=
  (hasOffice || hasAgentForProcess || issuedOrGuaranteedSecurities) && !byMemberOrDerivingFromMember

/-- **Bank Art. VII s. 3:** Bank property is immune from seizure, attachment or execution
**before** final judgment against the Bank. -/
def imfBankAssetsAttachable (finalJudgmentDelivered : Bool) : Bool := finalJudgmentDelivered

theorem imf_bank_no_member_suits (o a s : Bool) :
    imfBankActionMaintainable o a s true = false := by
  cases o <;> cases a <;> cases s <;> rfl

theorem imf_bank_no_prejudgment_attachment : imfBankAssetsAttachable false = false := rfl

theorem imf_bank_suable_where_office : imfBankActionMaintainable true false false false = true :=
  rfl

def imfBankS8Text : StatutoryText :=
  { act := "International Monetary Fund and Bank Act, 1950 (Act No. XLIII of 1950)"
    citation := "Schedule, Part II (Bank Agreement), Article VII, Section 8(i)"
    pdfFile := imfPdf
    pdfPage := 8
    verbatim := "Section 8. Immunities and privileges of officers and employees.___ All governors, executive directors, alternates, officers and employees of the Bank___ (i) shall be immune from legal process with respect to acts performed by them in their official capacity except when the Bank waives this immunity;" }

def imfBankS9Text : StatutoryText :=
  { act := "International Monetary Fund and Bank Act, 1950 (Act No. XLIII of 1950)"
    citation := "Schedule, Part II (Bank Agreement), Article VII, Section 9(b)-(d)"
    pdfFile := imfPdf
    pdfPage := 9
    verbatim := "(b) No tax shall be levied on or in respect of salaries and emoluments paid by the Bank to executive directors, alternates, officials or employees of the Bank who are not local citizens, local subjects, or other local nationals. (c) No taxation of any kind shall be levied on any obligation or security issued by the Bank (including any dividend or interest thereon) by whomsoever held___ (i) which discriminates against such obligation or security solely because it is issued by the Bank; or (ii) if the sole jurisdictional basis for such taxation is the place or currency in which it is issued, made payable or paid, or the location of any office or place of business maintained by the Bank. (d) No taxation of any kind shall be levied on any obligation or security guaranteed by the Bank (including any dividend or interest thereon) by whomsoever held___ (i) which discriminates against such obligation or security solely because it is guaranteed by the Bank; or (ii) if the sole jurisdictional basis for such taxation is the location of any office of place of business maintained by the Bank." }

/-- **Bank Art. VII s. 9(d):** tax barred on securities **guaranteed** by the Bank only if it
discriminates solely because of the guarantee or its sole basis is the location of an office —
the place / currency of issue is **not** a protected basis. -/
def imfBankGuaranteedSecurityTaxBarred (t : SecurityTax) : Bool :=
  t.discriminatesSolelyByOrigin || t.soleBasisOfficeLocation

/-- **Asymmetry:** a tax resting solely on the place / currency of issue is barred for a Bank-issued
security but not for a Bank-guaranteed one. -/
theorem imf_bank_guaranteed_security_asymmetry :
    imfIssuedSecurityTaxBarred ⟨false, true, false⟩ = true ∧
      imfBankGuaranteedSecurityTaxBarred ⟨false, true, false⟩ = false := ⟨rfl, rfl⟩

/-- Every tax barred on a guaranteed security is also barred on an issued one. -/
theorem imf_guaranteed_bar_implies_issued_bar (t : SecurityTax)
    (h : imfBankGuaranteedSecurityTaxBarred t = true) : imfIssuedSecurityTaxBarred t = true := by
  cases t with
  | mk d p o =>
    cases d <;> cases p <;> cases o <;> first | rfl | exact h


/-! ## 4. Employees' Cost of Living (Relief) Act, 1974 (Act No. I of 1974)

Verification notes against the official PDF:
- **Printing anomalies:** s. 1(1) prints the short title as `"the (Relief) Act, 1973"`; the
  cover reads `"EMPOYEES"`; the Act is dated `[31st December, 1973]`; s. 7 proviso (p. 8)
  cites the Payment of Wages Act, 1936 as `"(V of 1936.)"` whereas s. 6(b) on the same page
  and the Act itself are `"(IV of 1936)"`.
- **s. 3(1):** eligibility ceiling `Rs. 735`; `Rs. 35` flat up to `Rs. 700`; top-up to `Rs. 735`
  above `Rs. 700`. **s. 3(2):** ceiling `Rs. 1,100`; `max(Rs. 50, 10%)` up to `Rs. 1,000`;
  top-up to `Rs. 1,100` for wages `> 1,000` **and** `< 1,100` (at exactly `Rs. 1,100` nothing).
- **s. 3(3)** (`Rs. 25`, from 7 April 1975) prints **no wage ceiling at all**, unlike every other
  slab. **s. 3(4)–(5)** `Rs. 40` each, **s. 3(6)** `13.5%`, **s. 3(7)** `18%` of wages, each for
  wages `≤ Rs. 1,500`.
- Amounts are modelled exactly: s. 3(2) in **tenths** of a rupee (so `10%` of `w` rupees is
  `w` tenths); s. 3(6) in **thousandths** (`135 * w`); s. 3(7) in **hundredths** (`18 * w`).
  No rounding is introduced. -/

def colaS1Text : StatutoryText :=
  { act := "Employees' Cost of Living (Relief) Act, 1974 (Act No. I of 1974)"
    citation := "Section 1"
    pdfFile := colaPdf
    pdfPage := 2
    verbatim := "1. Short title, extent and commencement.-(1) This Act may be called the (Relief) Act, 1973. (2) It shall come into force at once. (3) It extends to the whole of Pakistan." }

def colaS3_1Text : StatutoryText :=
  { act := "Employees' Cost of Living (Relief) Act, 1974 (Act No. I of 1974)"
    citation := "Section 3(1) and Explanation"
    pdfFile := colaPdf
    pdfPage := 4
    verbatim := "Cost of living allowance.-(1) Every employee whose wages do not exceed seven hundred and thirty-five rupees shall, in respect of his employment on or after the first day of August, 1973, whether on time-work or piece-work basis, be paid by his employer a cost of living allowance- (a) equal to thirty-five rupees per month, if his wages do not exceed seven hundred rupees; or (b) at such rate as, together with his wages, makes a total of seven hundred and thirty-five rupees per month, if his wages are more than seven hundred rupees. Explanation.-In this section, “month” means a normal working period of twenty-six days, calculated at the rate of forty-eight hours of work per week." }

/-- **s. 3(1):** monthly cost of living allowance (rupees) for monthly wages `w` (rupees). -/
def colaS3_1Allowance (w : Nat) : Nat :=
  if w ≤ 700 then 35 else if w ≤ 735 then 735 - w else 0

/-- **s. 3(1) Explanation:** a "month" is a normal working period of `26` days at `48` hours
of work per week. -/
def colaMonthWorkingDays : Nat := 26

def colaWeeklyHoursBasis : Nat := 48

theorem cola_month_definition : colaMonthWorkingDays = 26 ∧ colaWeeklyHoursBasis = 48 := ⟨rfl, rfl⟩

theorem cola_s3_1_flat_35 {w : Nat} (h : w ≤ 700) : colaS3_1Allowance w = 35 := by
  change (if w ≤ 700 then 35 else if w ≤ 735 then 735 - w else 0) = 35
  rw [if_pos h]

/-- Above `Rs. 700` (up to the ceiling) wages plus allowance make exactly `Rs. 735`. -/
theorem cola_s3_1_tops_up_to_735 {w : Nat} (h1 : 700 < w) (h2 : w ≤ 735) :
    w + colaS3_1Allowance w = 735 := by
  change w + (if w ≤ 700 then 35 else if w ≤ 735 then 735 - w else 0) = 735
  rw [if_neg (Nat.not_le_of_gt h1), if_pos h2, Nat.add_comm]
  exact z_sub_add_cancel h2

theorem cola_s3_1_above_ceiling {w : Nat} (h : 735 < w) : colaS3_1Allowance w = 0 := by
  change (if w ≤ 700 then 35 else if w ≤ 735 then 735 - w else 0) = 0
  rw [if_neg (Nat.not_le_of_gt (Nat.lt_trans (by decide : 700 < 735) h)),
    if_neg (Nat.not_le_of_gt h)]

/-- Wages plus the s. 3(1) allowance never exceed `Rs. 735` for an eligible employee. -/
theorem cola_s3_1_total_never_exceeds_735 {w : Nat} (h : w ≤ 735) :
    w + colaS3_1Allowance w ≤ 735 := by
  by_cases h1 : w ≤ 700
  · rw [cola_s3_1_flat_35 h1]
    exact Nat.add_le_add_right h1 35
  · rw [cola_s3_1_tops_up_to_735 (Nat.lt_of_not_ge h1) h]
    exact Nat.le_refl 735

/-- The two clauses meet at `Rs. 700` (no cliff) and the allowance vanishes at the ceiling. -/
theorem cola_s3_1_boundaries :
    colaS3_1Allowance 700 = 35 ∧ colaS3_1Allowance 701 = 34 ∧ colaS3_1Allowance 735 = 0 ∧
      colaS3_1Allowance 736 = 0 := by decide +kernel

def colaS3_2Text : StatutoryText :=
  { act := "Employees' Cost of Living (Relief) Act, 1974 (Act No. I of 1974)"
    citation := "Section 3(2)"
    pdfFile := colaPdf
    pdfPage := 4
    verbatim := "(2) In addition to the cost of living allowance admissible under sub-section (1), if any, every employee whose wages do not exceed one thousand and one hundred rupees shall, in respect of his employment, on or after the eighth day of June, 1974, whether on time-work or piece-work basis, be paid by his employer a cost of living allowance,- (a) equal to fifty rupees per month or ten per cent of his monthly wages, whichever is more, if his wages do not exceed one thousand rupees; or (b) at such rate as, together with his wages, makes a total of one thousand and one hundred rupees per month, if his wages exceed one thousand rupees but are less than one thousand and one hundred rupees." }

/-- **s. 3(2):** additional monthly allowance in **tenths of a rupee**: `max(Rs. 50, 10%)` up to
`Rs. 1,000`; top-up to `Rs. 1,100` for `1,000 < w < 1,100`; nothing otherwise. -/
def colaS3_2Tenths (w : Nat) : Nat :=
  if w ≤ 1000 then max 500 w else if w < 1100 then (1100 - w) * 10 else 0

theorem cola_s3_2_floor_rs50 {w : Nat} (h : w ≤ 1000) : 500 ≤ colaS3_2Tenths w := by
  change 500 ≤ (if w ≤ 1000 then max 500 w else if w < 1100 then (1100 - w) * 10 else 0)
  rw [if_pos h]
  exact z_le_max_left 500 w

theorem cola_s3_2_at_least_ten_percent {w : Nat} (h : w ≤ 1000) : w ≤ colaS3_2Tenths w := by
  change w ≤ (if w ≤ 1000 then max 500 w else if w < 1100 then (1100 - w) * 10 else 0)
  rw [if_pos h]
  exact z_le_max_right 500 w

/-- Between `Rs. 1,000` and `Rs. 1,100` (exclusive) wages plus allowance make exactly
`Rs. 1,100` (= `11,000` tenths). -/
theorem cola_s3_2_tops_up_to_1100 {w : Nat} (h1 : 1000 < w) (h2 : w < 1100) :
    w * 10 + colaS3_2Tenths w = 11000 := by
  change w * 10 + (if w ≤ 1000 then max 500 w else if w < 1100 then (1100 - w) * 10 else 0) = 11000
  rw [if_neg (Nat.not_le_of_gt h1), if_pos h2, ← z_add_mul, Nat.add_comm,
    z_sub_add_cancel (Nat.le_of_lt h2)]

/-- `Rs. 50` beats `10%` up to `Rs. 500`; at `Rs. 1,000` the allowance is `Rs. 100`, so the
s. 3(2)(a)/(b) seam at `Rs. 1,000` is continuous; at exactly `Rs. 1,100` nothing is payable. -/
theorem cola_s3_2_boundaries :
    colaS3_2Tenths 400 = 500 ∧ colaS3_2Tenths 600 = 600 ∧ colaS3_2Tenths 1000 = 1000 ∧
      colaS3_2Tenths 1001 = 990 ∧ colaS3_2Tenths 1100 = 0 := by decide +kernel

def colaS3_3Text : StatutoryText :=
  { act := "Employees' Cost of Living (Relief) Act, 1974 (Act No. I of 1974)"
    citation := "Section 3(3)"
    pdfFile := colaPdf
    pdfPage := 4
    verbatim := "(3) In addition to the cost of living allowance admissible under sub-section (1) or, as the case may be, sub-section (2), if any, every employee shall in respect of his employment, on or after the seventh day of April, 1975, whether on time-work or piecework basis, be paid by his employer a cost of living allowance equal to twenty-five rupees per month." }

/-- **s. 3(3):** `Rs. 25` a month for **every** employee — no wage ceiling is printed. -/
def colaS3_3Allowance (_w : Nat) : Nat := 25

theorem cola_s3_3_no_wage_ceiling (w : Nat) : colaS3_3Allowance w = 25 := rfl

def colaS3_4Text : StatutoryText :=
  { act := "Employees' Cost of Living (Relief) Act, 1974 (Act No. I of 1974)"
    citation := "Section 3(4)"
    pdfFile := colaPdf
    pdfPage := 5
    verbatim := "(4) In addition to the cost of living allowance admissible under sub-section (1) and (2) or, as the case may be sub-section (3), if any, every employee whose wages do not exceed one thousand and five hundred rupees shall, in respect of his employment on or after the first day of July, 1980, whether on time-work or piecework basis, be paid by his employer a cost of living allowance equal to forty rupees per month:" }

def colaS3_5Text : StatutoryText :=
  { act := "Employees' Cost of Living (Relief) Act, 1974 (Act No. I of 1974)"
    citation := "Section 3(5)"
    pdfFile := colaPdf
    pdfPage := 5
    verbatim := "(5) In addition to the cost of living allowance admissible under sub-sections (1), (2) and (3) or, as the case may be, subsection (4), if any, every employee whose wages do not exceed one thousand five hundred rupees shall, in respect of his employment on or after the first day of July, 1981 whether on time-work or piece-work basis, be paid by his employer a “cost of living allowance equal to forty rupees per month:" }

/-- **s. 3(4) and s. 3(5):** gross slab rate of `Rs. 40` a month each, for wages not exceeding
`Rs. 1,500` (before applying the subsection-specific set-off provisos in the PDF pp. 5:
s. 3(4) proviso sets off against IRO 1969 agreements/settlements/awards announced and effective
on/after 1 Jan 1980 or within 1 year of the 1980 Amendment Ordinance and Newspaper Employees
Act 1973 awards effective from 15 Apr 1980; s. 3(5) proviso sets off against IRO 1969
cost-of-living relief announced and effective on/after 1 Jan 1981 or within 1 year of the 1981
Amendment Ordinance and regular-interval cost-of-living agreements in force on 1 Jul 1981). -/
def colaS3_4Allowance (w : Nat) : Nat := if w ≤ 1500 then 40 else 0

def colaS3_5Allowance (w : Nat) : Nat := if w ≤ 1500 then 40 else 0

theorem cola_s3_4_5_ceiling :
    colaS3_4Allowance 1500 + colaS3_5Allowance 1500 = 80 ∧
      colaS3_4Allowance 1501 + colaS3_5Allowance 1501 = 0 := by decide +kernel

def colaS3_6Text : StatutoryText :=
  { act := "Employees' Cost of Living (Relief) Act, 1974 (Act No. I of 1974)"
    citation := "Section 3(6)"
    pdfFile := colaPdf
    pdfPage := 6
    verbatim := "(6) In addition to the cost of living allowance admissible under sub-sections (1), (2), (3) and (4), or, as the case may be, subsection (5), if any, every employee whose wages do not exceed one thousand five hundred rupees shall, in respect of his employment on or after the first day of July, 1985, whether on time-work or piece-work basis, be paid by his employer an increase in wages at the rate of 13.5 per cent of his wages:" }

/-- **s. 3(6):** gross increase at `13.5%` of wages, in **thousandths** of a rupee (`135 * w`),
before its proviso set-off (PDF p. 6: set off against IRO 1969 cost-of-living relief announced
and effective on/after 1 Jan 1984 and regular-interval cost-of-living agreements in force on
1 Jul 1985; see also s. 3(5) Explanation excluding usual annual increments / promotions). -/
def colaS3_6Thousandths (w : Nat) : Nat := if w ≤ 1500 then 135 * w else 0

def colaS3_7Text : StatutoryText :=
  { act := "Employees' Cost of Living (Relief) Act, 1974 (Act No. I of 1974)"
    citation := "Section 3(7)"
    pdfFile := colaPdf
    pdfPage := 6
    verbatim := "(7) In addition to the cost of living allowance admissible under sub-section (1), (2), (3), (4), (5), or, as the case may be, subsection (6), if any, every employee whose wages do not exceed one thousand five hundred rupees shall, in respect of his employment on or after the first day of July, 1986, whether on time-work or piece-work basis, be paid by his employer an increase in wages at the rate of 18 per cent of his wages: | (c) against the amount payable as an increase in wages under sub-section (6)." }

/-- **s. 3(7):** gross increase at `18%` of wages, in **hundredths** of a rupee (`18 * w`),
before its proviso set-off (PDF p. 6: set off against (a) IRO 1969 cost-of-living relief
amended/effective on or after 1 Jan 1984, (b) regular-interval cost-of-living agreements in
force on 1 Jul 1986, and (c) the amount payable under s. 3(6)). -/
def colaS3_7Hundredths (w : Nat) : Nat := if w ≤ 1500 then 18 * w else 0

/-- On `Rs. 1,000` wages: `13.5%` is `Rs. 135` and `18%` is `Rs. 180`; above `Rs. 1,500`
neither applies. -/
theorem cola_s3_6_7_values :
    colaS3_6Thousandths 1000 = 135000 ∧ colaS3_7Hundredths 1000 = 18000 ∧
      colaS3_6Thousandths 1501 = 0 ∧ colaS3_7Hundredths 1501 = 0 := by decide +kernel

def colaS3AText : StatutoryText :=
  { act := "Employees' Cost of Living (Relief) Act, 1974 (Act No. I of 1974)"
    citation := "Section 3A"
    pdfFile := colaPdf
    pdfPage := 6
    verbatim := "3A. Cost of living allowance in addition to that admissible under section 3. In addition to the cost of living allowance admissible under section 3, if any, every employee shall, in respect of his employment on or after the first day of December, 1990, whether on time-work or piece-work basis, be paid by his employer a cost of living allowance at such rate and in such area or areas, as the Federal Government may, from time to time, by notification in the official Gazette, specify." }

/-- Commencement of each slab (encoded `yyyymmdd`). -/
inductive ColaSlab where
  | s3_1 | s3_2 | s3_3 | s3_4 | s3_5 | s3_6 | s3_7 | s3A
  deriving DecidableEq, Repr

def colaSlabCommencement : ColaSlab → Nat
  | .s3_1 => ymd 1973 8 1
  | .s3_2 => ymd 1974 6 8
  | .s3_3 => ymd 1975 4 7
  | .s3_4 => ymd 1980 7 1
  | .s3_5 => ymd 1981 7 1
  | .s3_6 => ymd 1985 7 1
  | .s3_7 => ymd 1986 7 1
  | .s3A => ymd 1990 12 1

/-- A slab accrues for employment on or after its commencement date. -/
def colaSlabAccrues (s : ColaSlab) (employmentDate : Nat) : Bool :=
  decide (colaSlabCommencement s ≤ employmentDate)

theorem cola_slab_dates_chronological :
    colaSlabCommencement .s3_1 < colaSlabCommencement .s3_2 ∧
      colaSlabCommencement .s3_2 < colaSlabCommencement .s3_3 ∧
      colaSlabCommencement .s3_3 < colaSlabCommencement .s3_4 ∧
      colaSlabCommencement .s3_4 < colaSlabCommencement .s3_5 ∧
      colaSlabCommencement .s3_5 < colaSlabCommencement .s3_6 ∧
      colaSlabCommencement .s3_6 < colaSlabCommencement .s3_7 ∧
      colaSlabCommencement .s3_7 < colaSlabCommencement .s3A := by decide +kernel

theorem cola_s3_2_not_before_8_june_1974 : colaSlabAccrues .s3_2 (ymd 1974 6 7) = false := by
  decide +kernel

def colaS5Text : StatutoryText :=
  { act := "Employees' Cost of Living (Relief) Act, 1974 (Act No. I of 1974)"
    citation := "Section 5 and proviso"
    pdfFile := colaPdf
    pdfPage := 7
    verbatim := "5. Time for payment of cost of living allowance. The cost of living allowance shall be paid alongwith wages in accordance with any custom, usage; practice or law applicable to the undertaking: | the employer shall pay it to him within thirty days of the commencement" }

/-- **s. 5 proviso:** arrears for the pre-commencement period must be paid within `30` days of the
relevant commencement. -/
def colaArrearsTimely (commencementDay paymentDay : Nat) : Bool := withinDays 30 commencementDay paymentDay

theorem cola_arrears_day_31_late (c : Nat) : colaArrearsTimely c (c + 30 + 1) = false :=
  withinDays_day_after 30 c

def colaS7Text : StatutoryText :=
  { act := "Employees' Cost of Living (Relief) Act, 1974 (Act No. I of 1974)"
    citation := "Section 7 and proviso"
    pdfFile := colaPdf
    pdfPage := 8
    verbatim := "7. Cost of living allowance to form part of Wages. Notwithstanding anything contained in this Act or any other law for the time being in force, the cost of living allowance shall | form part of wages of a worker for the purposes of any other law, including the purposes of contribution to provident fund, gratuity, bonus, social security scheme, indexation of wages and calculating wages for over-time work: Provided that, for the purposes of the Workmen’s Compensation Act, 1923 (VIII of 1923), except section 4 thereof the Payment of Wages Act, 1936 (V of 1936.), the Companies Profits (Workers' Participation) Act, 1968 (XII of 1968), or the Industrial Relations Ordinance, 1969 (XXIII of 1969), the cost of living allowance shall not form part of the wages of a worker." }

/-- Purposes for which s. 7 asks whether the allowance is part of wages. -/
inductive ColaWagePurpose where
  | providentFund | gratuity | bonus | socialSecurity | indexation | overtime
  | workmensCompensationSection4 | workmensCompensationOther | paymentOfWagesAct
  | workersParticipationAct | industrialRelationsOrdinance
  deriving DecidableEq, Repr

/-- **s. 7 and proviso:** the allowance forms part of wages for every other law, except the
Workmen's Compensation Act (save its s. 4), the Payment of Wages Act, the Companies Profits
(Workers' Participation) Act and the Industrial Relations Ordinance. -/
def colaFormsPartOfWages : ColaWagePurpose → Bool
  | .workmensCompensationOther => false
  | .paymentOfWagesAct => false
  | .workersParticipationAct => false
  | .industrialRelationsOrdinance => false
  | _ => true

theorem cola_part_of_wages_for_overtime_and_wc_s4 :
    colaFormsPartOfWages .overtime = true ∧
      colaFormsPartOfWages .workmensCompensationSection4 = true ∧
      colaFormsPartOfWages .workmensCompensationOther = false := ⟨rfl, rfl, rfl⟩

def colaS8Text : StatutoryText :=
  { act := "Employees' Cost of Living (Relief) Act, 1974 (Act No. I of 1974)"
    citation := "Section 8, proviso"
    pdfFile := colaPdf
    pdfPage := 9
    verbatim := "Provided that, if, at any time commencing on or after the first day of August, 1973, but preceding the commencement of the said Ordinance or, as the case may be, commencing at or after the commencement of the said Ordinance but preceding the commencement of the Employees' Cost of Living (Relief) (Amendment) Act, 1974, any employer has paid, or become liable to pay, whether by virtue of an award, decision, agreement, settlement, contract, custom or usage, to any employee, in respect of any period, any sum of money, which is intended to provide relief due to a rise in the cost of living, such employer shall not be required to pay to such employee in respect of such period any amount in excess of the difference if, any, between the amount so paid by him or the amount which he has so become liable to pay, and the cost of living allowance payable to such employee." }

/-- **s. 8 proviso (set-off arithmetic):** where the employer already paid (or became liable to
pay) a qualifying sum intended to provide cost-of-living relief for the period, only
`"the difference if, any"` remains payable. Note the proviso's express transitional period limit
(PDF p. 9): it applies only to qualifying payments/liabilities arising (i) on or after
`1 August 1973` and before commencement of the Employees' Cost of Living (Relief) Ordinance,
1973 (XXII of 1973), or (ii) at or after that Ordinance's commencement and before commencement
of the Employees' Cost of Living (Relief) (Amendment) Act, 1974 (XLVII of 1974); by the s. 8
Explanation, usual annual increments, promotions, and non-cost-of-living allowances do not
qualify for set-off. -/
def colaPayableAfterSetOff (allowance alreadyPaid : Nat) : Nat := allowance - alreadyPaid

theorem cola_set_off_never_increases (a p : Nat) : colaPayableAfterSetOff a p ≤ a :=
  Nat.sub_le a p

theorem cola_set_off_extinguishes {a p : Nat} (h : a ≤ p) : colaPayableAfterSetOff a p = 0 :=
  z_sub_eq_zero_of_le h

def colaS9Text : StatutoryText :=
  { act := "Employees' Cost of Living (Relief) Act, 1974 (Act No. I of 1974)"
    citation := "Sections 9 and 10"
    pdfFile := colaPdf
    pdfPage := 9
    verbatim := "9. Penalty. Any employer who contravenes any provision of this Act shall be punishable with simple imprisonment for a term which may extend to six months, or with fine which may extend to two thousand rupees, or with both. | 10. Cognizance of offences. No Court shall take cognizance of any offence under this Act save on a complaint made by an aggrieved employee or by an officer of a registered trade union of which such employee is a member, or by any person authorised in this behalf by the Provincial Government." }

/-- **s. 9:** simple imprisonment `≤ 6` months, or fine `≤ Rs. 2,000`, or both. -/
def colaS9Penalty : Penalty :=
  { maxMonths := 6, imprisonmentKind := .simple, fineCap := some 2000, mode := .orBoth }

theorem cola_s9_bounds :
    colaS9Penalty.imprisonmentLawful 6 = true ∧ colaS9Penalty.imprisonmentLawful 7 = false ∧
      colaS9Penalty.fineWithinCap 2000 = true ∧ colaS9Penalty.fineWithinCap 2001 = false := by
  decide +kernel

/-- **s. 10:** who may complain. -/
inductive ColaComplainant where
  | aggrievedEmployee
  | officerOfRegisteredUnionOfWhichEmployeeIsMember
  | officerOfOtherUnion
  | provinciallyAuthorisedPerson
  | other
  deriving DecidableEq, Repr

def colaCognizable : ColaComplainant → Bool
  | .aggrievedEmployee => true
  | .officerOfRegisteredUnionOfWhichEmployeeIsMember => true
  | .provinciallyAuthorisedPerson => true
  | .officerOfOtherUnion => false
  | .other => false

theorem cola_union_officer_must_be_of_employees_union :
    colaCognizable .officerOfOtherUnion = false := rfl


/-! ## 5. Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)

Verification notes against the official PDF (`Date: 3-02-2025`):
- **s. 3(1):** no employment during the `six weeks` **following** the day of delivery (days
  `D+1 .. D+42`). **s. 3(2)** (below ground): bar if delivery likely `within ten weeks`, or
  delivered `within the preceding twenty-six weeks`; in the next `ten weeks` at most `four hours`
  a day (unless a creche is provided) and **in any case** at most `four hours at any one time`;
  the death-of-child proviso lifts clause (c) only.
- **s. 5(1):** `not less than six months` continuous employment; **`twelve annas` a day** (a
  pre-decimal amount still printed) for the `six weeks` preceding **and including** the
  delivery day and the `six weeks` following: at most `84 × 12 = 1,008` annas `= Rs. 63`.
- **s. 5(2):** below ground, `not less than ninety days` in a period `not exceeding six months`;
  `six rupees a week` for `ten` + `six` weeks `= Rs. 96`.
- **s. 8(2)(a):** balance due at the end of the sixth week or within three days of proof,
  `whichever date is later`. **s. 14(3):** complaint within `six months`, sanction time excluded. -/

def mmbS3_1Text : StatutoryText :=
  { act := "Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)"
    citation := "Section 3(1)"
    pdfFile := mmbPdf
    pdfPage := 2
    verbatim := "No owner or manager of a mine shall knowingly employ a woman and no woman shall engage in employment in any mine during the six weeks following the day on which she is delivered of a child." }

/-- **s. 3(1):** is employment on `day` barred for a woman delivered on day `deliveryDay`? -/
def mmbPostDeliveryBar (deliveryDay day : Nat) : Bool :=
  decide (deliveryDay < day) && decide (day ≤ deliveryDay + weeks 6)

theorem mmb_s3_1_window (d : Nat) :
    mmbPostDeliveryBar d (d + 42) = true ∧ mmbPostDeliveryBar d (d + 42 + 1) = false := by
  constructor
  · exact band_intro (decide_eq_true (Nat.lt_add_of_pos_right (by decide)))
      (decide_eq_true (Nat.le_refl _))
  · change (decide (d < d + 42 + 1) && decide (d + 42 + 1 ≤ d + weeks 6)) = false
    have hn : ¬ d + 42 + 1 ≤ d + weeks 6 := Nat.not_succ_le_self (d + 42)
    rw [decide_eq_false hn]
    exact Bool.and_false _

def mmbS3_2Text : StatutoryText :=
  { act := "Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)"
    citation := "Section 3(2) and proviso"
    pdfFile := mmbPdf
    pdfPage := 3
    verbatim := "(2) No owner or manager of a mine shall employ any woman below ground in the mine- (a) if he has reason to believe or if she has informed him that she is likely to be delivered of a child within ten weeks; (b) if she has to the knowledge of the management been delivered of a child within the preceding twenty-six weeks; (c) during the period of ten weeks following the twenty six weeks referred to in clause (b)__ (i) for more than four hours in a day unless a creche is provided at the mine; (ii) in any case, for more than four hours at any one time: Provided that where the woman informs the management that the child of which she was delivered has died, the provisions of clause (c) shall not apply after the management has with due diligence verified the correctness of her statement." }

/-- A proposed below-ground shift for a woman. -/
structure BelowGroundShift where
  likelyDeliveryWithinTenWeeks : Bool
  /-- Days since a delivery known to the management (`none`: no such delivery). -/
  daysSinceDelivery           : Option Nat
  hoursInDay                  : Nat
  longestContinuousHours      : Nat
  crecheProvided              : Bool
  childDeathVerified          : Bool
  deriving DecidableEq, Repr

/-- **s. 3(2):** may the owner or manager employ the woman below ground on this shift? -/
def mmbBelowGroundPermitted (s : BelowGroundShift) : Bool :=
  !s.likelyDeliveryWithinTenWeeks &&
    match s.daysSinceDelivery with
    | none => true
    | some k =>
      if k ≤ weeks 26 then false
      else if k ≤ weeks 36 then
        s.childDeathVerified ||
          (decide (s.longestContinuousHours ≤ 4) &&
            (s.crecheProvided || decide (s.hoursInDay ≤ 4)))
      else true

/-- Within `26` weeks of delivery: barred, even if the child has died. -/
theorem mmb_26_week_bar_absolute :
    mmbBelowGroundPermitted ⟨false, some 182, 1, 1, true, true⟩ = false := by decide +kernel

/-- A creche lifts the four-hours-a-day limit but **never** the four-hours-at-one-time limit. -/
theorem mmb_creche_lifts_daily_not_stretch_limit :
    mmbBelowGroundPermitted ⟨false, some 200, 8, 4, true, false⟩ = true ∧
      mmbBelowGroundPermitted ⟨false, some 200, 8, 5, true, false⟩ = false ∧
      mmbBelowGroundPermitted ⟨false, some 200, 8, 4, false, false⟩ = false := by
  decide +kernel

/-- The death-of-child proviso lifts clause (c); after week `36` no restriction remains. -/
theorem mmb_child_death_and_week_36 :
    mmbBelowGroundPermitted ⟨false, some 200, 8, 8, false, true⟩ = true ∧
      mmbBelowGroundPermitted ⟨false, some 252, 8, 8, false, false⟩ = false ∧
      mmbBelowGroundPermitted ⟨false, some 253, 8, 8, false, false⟩ = true := by
  decide +kernel

/-- Likely delivery within ten weeks bars below-ground work outright. -/
theorem mmb_pre_delivery_bar (d : Option Nat) (h l : Nat) (c x : Bool) :
    mmbBelowGroundPermitted ⟨true, d, h, l, c, x⟩ = false := rfl

def mmbS4_1Text : StatutoryText :=
  { act := "Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)"
    citation := "Section 4(1) and proviso"
    pdfFile := mmbPdf
    pdfPage := 3
    verbatim := "4. Right to obtain leave of absence in pregnancy and after delivery.__ (1) If any woman employed in a mine who is pregnant gives notice either orally or in writing in the prescribed form to the manager of the mine that she expects to be delivered of a child within one and a half months from the date of such notice, the manager shall permit her if she so desires to absent herself from work up to the day of her delivery and such absence shall be treated as a period of authorised absence on leave: Provided that except in the case of a woman employed below ground in the mine the manager may, on undertaking to defray the cost of such examination, require the woman to be examined by a qualified medical practitioner or midwife, and, if the woman refuses to submit to such examination or is certified on such examination as not pregnant or not likely to be delivered of a child within one and a half months, he may refuse such permission." }

def mmbS4_2Text : StatutoryText :=
  { act := "Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)"
    citation := "Section 4(2)"
    pdfFile := mmbPdf
    pdfPage := 3
    verbatim := "(2) If any woman employed below ground in a mine gives notice either orally or in writing in the prescribed form to the manager of the mine that she expects to be delivered of a child within ten weeks from the date of such notice, the manager may, on undertaking to defray the cost of such examination, require the woman to be examined within three days by a qualified medical practitioner or midwife, and shall permit her if she so desires to absent herself from work in any capacity in the mine prior to the said examination, and unless he obtains a certificate that the woman is not pregnant or not likely to be delivered of a child within ten weeks or the woman refuses to submit to such examination, up to the day of her delivery, and such absence shall be treated as a period of authorised absence on leave." }

/-- **s. 4(2):** the below-ground examination must take place within `three days`. -/
def mmbBelowGroundExamTimely (noticeDay examDay : Nat) : Bool := withinDays 3 noticeDay examDay

theorem mmb_exam_day_4_late (n : Nat) : mmbBelowGroundExamTimely n (n + 3 + 1) = false :=
  withinDays_day_after 3 n

def mmbS5_1Text : StatutoryText :=
  { act := "Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)"
    citation := "Section 5(1) and proviso"
    pdfFile := mmbPdf
    pdfPage := 4
    verbatim := "5. Right to and liability for payment of maternity benefit.__ (1) Every woman other than a woman to whom the provisions of sub-section (2) apply employed in a mine who has been continuously employed in that mine or in mines belonging to the owner of that mine for a period of not less than six months preceding the date of her delivery shall, if she complies with the conditions imposed by this Act, be entitled to receive, and the owner of the mine shall be liable to make to her, in accordance with the provisions of this Act, a payment at the rate of twelve annas a day for every day | during the six weeks immediately preceding and including the day of her delivery and for each day of the six weeks following her delivery: Provided that no such payment shall be made for any day on which she attends work and receives payment there for during the six weeks preceding her delivery." }

/-- **s. 5(1):** qualifying service — continuously employed `not less than six months`. -/
def mmbSurfaceQualifies (monthsContinuousService : Nat) : Bool := decide (6 ≤ monthsContinuousService)

/-- **s. 5(1):** maternity benefit in **annas**: `12` annas for each of the `42` days preceding
and including delivery on which she did not attend work for pay, plus each of the `42` days
following delivery. -/
def mmbSurfaceBenefitAnnas (paidWorkDaysBefore : Nat) : Nat :=
  12 * ((weeks 6 - paidWorkDaysBefore) + weeks 6)

theorem mmb_surface_qualifying_boundary :
    mmbSurfaceQualifies 5 = false ∧ mmbSurfaceQualifies 6 = true := by decide +kernel

/-- The maximum surface benefit is `1,008` annas, i.e. `Rs. 63` at `16` annas to the rupee. -/
theorem mmb_surface_benefit_max (p : Nat) : mmbSurfaceBenefitAnnas p ≤ 1008 :=
  Nat.mul_le_mul_left 12 (Nat.add_le_add_right (Nat.sub_le 42 p) 42)

theorem mmb_surface_benefit_full : mmbSurfaceBenefitAnnas 0 = 1008 ∧ 1008 = 63 * 16 := by
  decide +kernel

/-- Working (for pay) through the whole pre-delivery period halves the benefit. -/
theorem mmb_surface_benefit_post_delivery_floor : mmbSurfaceBenefitAnnas 42 = 504 := by
  decide +kernel

def mmbS5_2Text : StatutoryText :=
  { act := "Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)"
    citation := "Section 5(2) and Explanation"
    pdfFile := mmbPdf
    pdfPage := 4
    verbatim := "(2) Every woman who has worked below ground in a mine or mines of the same owner for not less than ninety days in all during a period not exceeding six months immediately preceding the date on which clause (a) of sub-section (2) of section 3 becomes applicable to her case shall, if she complies with the other conditions imposed by this Act, be entitled to receive, and the owner of the mine shall be liable to make to her, in accordance with the provisions of this Act, a payment at the rate of six rupees a week for the ten weeks immediately preceding her delivery and for the six weeks following her delivery. Explanation.__ Periods of casual absence as defined by rules made under section 15 or authorised absence on account of illness or leave shall count as employment in determining whether employment has been continuous." }

/-- **s. 5(2):** below-ground qualification — `≥ 90` days worked within the period (of at most
six months) immediately preceding the s. 3(2)(a) date. -/
def mmbBelowGroundQualifies (daysWorkedBelowGround : Nat) : Bool := decide (90 ≤ daysWorkedBelowGround)

/-- **s. 5(2):** `six rupees a week` for `ten` weeks before and `six` weeks after delivery. -/
def mmbBelowGroundBenefitRupees : Nat := 6 * (10 + 6)

theorem mmb_below_ground_benefit : mmbBelowGroundBenefitRupees = 96 := rfl

/-- Below ground (`Rs. 96 = 1,536` annas) exceeds the surface maximum (`1,008` annas). -/
theorem mmb_below_ground_exceeds_surface (p : Nat) :
    mmbSurfaceBenefitAnnas p < mmbBelowGroundBenefitRupees * 16 :=
  Nat.lt_of_le_of_lt (mmb_surface_benefit_max p) (by decide)

theorem mmb_below_ground_qualifying_boundary :
    mmbBelowGroundQualifies 89 = false ∧ mmbBelowGroundQualifies 90 = true := by decide +kernel

def mmbS6Text : StatutoryText :=
  { act := "Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)"
    citation := "Section 6(1) and proviso"
    pdfFile := mmbPdf
    pdfPage := 4
    verbatim := "6. Payment of bonus.__ (1) The Provincial Government may by rules made under section 15 provide that a woman entitled to maternity benefit under this Act shall, if at the time of her delivery she utilized the services of a qualified midwife or other trained person, receive in addition to the maternity benefit due to her a bonus not exceeding in amount three rupees: Provided that she shall not receive such bonus if at the place chosen by her for her confinement she would have been entitled free of charge to the services of a qualified midwife or other trained person provided by the owner of the mine." }

/-- **s. 6:** a bonus (if provided by rules) may not exceed `three rupees`, and is not payable
where free services of a qualified midwife were available from the owner. -/
def mmbBonusLawful (rupees : Nat) (usedQualifiedAttendant freeServiceAvailable : Bool) : Bool :=
  usedQualifiedAttendant && !freeServiceAvailable && decide (rupees ≤ 3)

theorem mmb_bonus_cap : mmbBonusLawful 3 true false = true ∧ mmbBonusLawful 4 true false = false :=
  by decide +kernel

theorem mmb_bonus_barred_if_free_service (r : Nat) (u : Bool) : mmbBonusLawful r u true = false := by
  cases u <;> rfl

def mmbS7Text : StatutoryText :=
  { act := "Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)"
    citation := "Section 7"
    pdfFile := mmbPdf
    pdfPage := 4
    verbatim := "7. Notice of delivery to be given to manager. A woman entitled to maternity benefit under this Act, unless she has given the notice referred to in sub-section (1) or sub-section (2), as the case may be of section 4, shall on being delivered of a child give notice of her delivery in the prescribed manner to the manager before the expiry of seven days from the date of her delivery, and shall before the expiry of six months from such date furnish proof of the prescribed nature to the manager both of her delivery and of the date of her delivery:" }

/-- **s. 7:** notice of delivery before the expiry of `seven days`. -/
def mmbDeliveryNoticeTimely (deliveryDay noticeDay : Nat) : Bool := withinDays 7 deliveryDay noticeDay

theorem mmb_delivery_notice_day_8_late (d : Nat) : mmbDeliveryNoticeTimely d (d + 7 + 1) = false :=
  withinDays_day_after 7 d

def mmbS8Text : StatutoryText :=
  { act := "Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)"
    citation := "Section 8"
    pdfFile := mmbPdf
    pdfPage := 5
    verbatim := "8. Payment of maternity benefit.__ (1) Where a woman entitled to maternity benefit has given the notice referred to in sub-section (1) of section 4 and has obtained permission to absent herself from work up to the date of her delivery, the manager shall either at once or within three days pay to her maternity benefit for six weeks in advance. (1A) Where a woman entitled to maternity benefit has given the notice referred to in sub-section (2) of section 4, the manager shall within three days pay to her maternity benefit for ten weeks in advance, unless, within the said three days as a result of the examination referred to in that sub-section, he obtains a certificate that she is not pregnant or not likely to be delivered of a child within ten weeks or the woman refuses to submit to such examination. (2) A woman entitled to maternity benefit who has been delivered of a child shall, on furnishing the proof referred to in section 7, __ (a) if she has received an advance payment under sub-section (1) or sub-section (1A) be paid the balance of the maternity benefit due to her at the end of the sixth week from the date of her delivery or within three days of the furnishing of proof, whichever date is later; (b) if she has received no such advance payment,- (i) if the proof is furnished, before the end of the sixth week from the date of delivery, be paid at once or within three days so much of the maternity benefit as is then due to her, and be paid the balance at the end of the said sixth week; (ii) if the proof is furnished after the end of the sixth week from the date of delivery, be paid at once or within three days the whole amount of the maternity benefit due to her." }

/-- **s. 8(2)(a):** latest day for paying the balance after an advance: the end of the sixth week
from delivery or three days after proof, `whichever date is later`. -/
def mmbBalanceDueDay (deliveryDay proofDay : Nat) : Nat := max (deliveryDay + weeks 6) (proofDay + 3)

theorem mmb_balance_never_due_before_sixth_week (d p : Nat) :
    d + 42 ≤ mmbBalanceDueDay d p := z_le_max_left _ _

theorem mmb_balance_allows_three_days_after_proof (d p : Nat) :
    p + 3 ≤ mmbBalanceDueDay d p := z_le_max_right _ _

/-- **s. 8(1), (1A):** advances are payable `within three days`: `six` weeks (surface) or `ten`
weeks (below ground). -/
def mmbAdvanceWeeks (belowGround : Bool) : Nat := if belowGround then 10 else 6

theorem mmb_advance_weeks : mmbAdvanceWeeks false = 6 ∧ mmbAdvanceWeeks true = 10 := ⟨rfl, rfl⟩

def mmbS9Text : StatutoryText :=
  { act := "Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)"
    citation := "Section 9"
    pdfFile := mmbPdf
    pdfPage := 5
    verbatim := "9. Disposal of maternity benefit in case of death of women entitled to receive it.__ (1) If a woman entitled to maternity benefit who has received an advance under sub-section (1) or sub-section (1A) of section 8 dies before being delivered of the child, the advance shall not be recoverable. | (2) If a woman entitled to maternity benefit having been delivered of a child dies before payment of the maternity benefit, or, where an advance under sub-section (1) or sub-section (1A) of section 8 has been made, of the balance of the maternity benefit due to her is made, the amount due to her up to the date of her death shall, on the prescribed proof of the birth and date of the birth of the child and of the death and date of death of the woman being furnished at any time before the expiry of six months from the date of delivery, be paid if the child is living to the person who undertakes the care of the child, and if the child is not living to the person nominated by her under the proviso to section 7 or if she has made no such nomination to the legal representative of the deceased woman." }

/-- **s. 9(2):** to whom the amount due is paid when the woman dies after delivery. -/
inductive MmbPayee where
  | personCaringForChild
  | nominee
  | legalRepresentative
  deriving DecidableEq, Repr

def mmbDeathPayee (childLiving hasNominee : Bool) : MmbPayee :=
  if childLiving then .personCaringForChild
  else if hasNominee then .nominee else .legalRepresentative

theorem mmb_child_carer_has_priority (n : Bool) : mmbDeathPayee true n = .personCaringForChild := rfl

theorem mmb_legal_representative_last : mmbDeathPayee false false = .legalRepresentative := rfl

def mmbS10Text : StatutoryText :=
  { act := "Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)"
    citation := "Section 10"
    pdfFile := mmbPdf
    pdfPage := 6
    verbatim := "10. Prohibition of dismissal during or on account of absence from work owing to confinement.__ (1) When a woman absents herself from work in accordance with sub-section (1) of section 3 or in circumstances under which in accordance with this Act the absence is to be treated as authorised absence on leave it shall be unlawful for the manager to dismiss her during or on account of such absence, or to give notice of dismissal on such a day that the notice will expire during such absence. (2) The dismissal of a women at any time within six months before she is delivered of a child, if the women but for such dismissal would have been entitled to maternity benefit under this Act, shall not have the effect of depriving her of that maternity benefit if the Chief Inspector is satisfied that her dismissal was without sufficient cause." }

/-- **s. 10(2):** a dismissal within `six months` before delivery, without sufficient cause (as the
Chief Inspector is satisfied), does not deprive an otherwise-entitled woman of the benefit. -/
def mmbBenefitSurvivesDismissal (wouldHaveBeenEntitled withoutSufficientCause : Bool)
    (dismissalMonth deliveryMonth : Nat) : Bool :=
  wouldHaveBeenEntitled && withoutSufficientCause && withinMonths 6 dismissalMonth deliveryMonth

theorem mmb_dismissal_seven_months_before_not_saved (m : Nat) :
    mmbBenefitSurvivesDismissal true true m (m + 6 + 1) = false := by
  change (true && true && withinMonths 6 m (m + 6 + 1)) = false
  rw [withinMonths_month_after 6 m]
  rfl

def mmbS12Text : StatutoryText :=
  { act := "Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)"
    citation := "Sections 12 and 13"
    pdfFile := mmbPdf
    pdfPage := 6
    verbatim := "12. Penalty for contravention of Act by a woman. Any woman who does any work for which she receives payment in cash or kind after she has been permitted under sub-section (1) of section 4 to absent herself from work, or who engages in employment in any mine in contravention of subsection (1) of section 3, shall be punishable with fine which may extend to ten rupees, and, if she is entitled to maternity benefit under this Act shall forfeit her right to any maternity benefit not already paid to her. | 13. Penalty for contravention of Act by owner or manager.__ (1) Any owner or manager of a mine, who contravenes any provision of this Act for which no express penalty is provided, shall be punishable with fine which may extend to five hundred rupees. (2) The Court imposing the fine may, if the contravention has resulted in depriving a woman of any maternity benefit due to her, order the whole or any part of the fine when paid to be applied in payment of compensation to the woman for any loss caused to her by the contravention of the provision on account of which the fine has been imposed, and an Appellate Court or the High Court in exercise of its powers of revision may also make such order." }

/-- **s. 12:** fine only, `≤ Rs. 10` (plus forfeiture of unpaid benefit). **s. 13:** fine only,
`≤ Rs. 500`, part of which may be applied as compensation. -/
def mmbWomanPenalty : Penalty := { imprisonmentKind := .none, fineCap := some 10, mode := .fineOnly }

def mmbOwnerPenalty : Penalty := { imprisonmentKind := .none, fineCap := some 500, mode := .fineOnly }

theorem mmb_no_imprisonment_for_owner (m : Nat) (h : 0 < m) :
    mmbOwnerPenalty.imprisonmentLawful m = false :=
  decide_eq_false (Nat.ne_of_gt h)

theorem mmb_fine_caps :
    mmbWomanPenalty.fineWithinCap 10 = true ∧ mmbWomanPenalty.fineWithinCap 11 = false ∧
      mmbOwnerPenalty.fineWithinCap 500 = true ∧ mmbOwnerPenalty.fineWithinCap 501 = false := by
  decide +kernel

def mmbS14Text : StatutoryText :=
  { act := "Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)"
    citation := "Section 14(1)-(2)"
    pdfFile := mmbPdf
    pdfPage := 6
    verbatim := "14. Cognizance of cases.__ (1) No prosecution under this Act shall be instituted except by or with the sanction of the Chief Inspector or of an officer authorised in this behalf by the Provincial Government. (2) No Court inferior to that of a Magistrate of the first class shall try an offence punishable under this Act or any rule made thereunder." }

def mmbS14_3Text : StatutoryText :=
  { act := "Mines Maternity Benefit Act, 1941 (Act No. XIX of 1941)"
    citation := "Sections 14(3), 15(3) and 16(2)"
    pdfFile := mmbPdf
    pdfPage := 7
    verbatim := "(3) No Court shall take cognizance of an offence punishable under this Act or any rule made thereunder, unless complaint thereof is made within six months of the date on which the offence is alleged to have been committed: Provided that in computing the said period of six months any time spent in obtaining the sanction | required by sub-section (1) shall be excluded. | (3) Any rule made under this section may provide that a contravention thereof shall be punishable with fine which may extend to fifty rupees. | (2) For any contravention of the provisions of this section the manager shall be punishable with fine which may extend to one hundred rupees." }

/-- **s. 14(3):** complaint within `six months` of the offence, excluding time spent obtaining the
s. 14(1) sanction (months). -/
def mmbComplaintTimely (offenceMonth complaintMonth sanctionMonths : Nat) : Bool :=
  withinMonths (6 + sanctionMonths) offenceMonth complaintMonth

theorem mmb_sanction_time_excluded (o s : Nat) : mmbComplaintTimely o (o + (6 + s)) s = true :=
  withinMonths_last_month (6 + s) o

/-- **s. 15(3) and s. 16(2):** fines `≤ Rs. 50` (rules) and `≤ Rs. 100` (abstract not exhibited). -/
def mmbRulePenalty : Penalty := { imprisonmentKind := .none, fineCap := some 50, mode := .fineOnly }

def mmbAbstractPenalty : Penalty := { imprisonmentKind := .none, fineCap := some 100, mode := .fineOnly }

theorem mmb_rule_and_abstract_caps :
    mmbRulePenalty.fineWithinCap 51 = false ∧ mmbAbstractPenalty.fineWithinCap 100 = true := by
  decide +kernel


/-! ## 6. Tea Plantations Labour Ordinance, 1962 (Ordinance No. XXXIX of 1962)

Verification notes against the official PDF (`Dated: 05.04.24`):
- **s. 18 prints no hour ceiling.** It only provides that `"The Provincial Government may make
  rules providing for the regulation of the weekly working hours, their spread-over per day,
  and the daily intervals for rest"`. No `54`-hour adult or `40`-hour child figure appears
  anywhere in the Ordinance; none is formalized (`teaStatutoryWeeklyHourCap = none`).
- **Coverage:** `twenty-five acres or more` **and** `thirty or more persons` (now or on any day
  of the preceding twelve months); smaller workforces only by notification (s. 1(4)).
- **Ages:** child `< 15` completed years, adolescent `15..16`, adult `≥ 17`; minimum age `12`
  (`"has not completed his twelfth year"`); s. 22 confines **women and children** (not
  adolescents) to `6 A.M.`–`7 P.M.`
- **Leave:** `1` day per `30` days (adult) / `20` days (young person); earning stops at `30` days.
- **s. 40 proviso** (written-order offences, `six months` from commission) is treated as an
  **alternative** to the main `three months`-from-knowledge clock (it says complaint `"may be
  made"`).
- **Printing anomalies:** s. 18 (p. 8) ends with a trailing comma (`"...for the workers,"`);
  s. 23(b) (p. 9) prints `"a toke"` for `"a token"`; s. 38 proviso (b) (p. 11) prints
  `"hearing of the ease"` (`"ease"` for `"case"`) and `"proceed to bear the case"` (`"bear"`
  for `"hear"`). -/

def teaS1Text : StatutoryText :=
  { act := "Tea Plantations Labour Ordinance, 1962 (Ordinance No. XXXIX of 1962)"
    citation := "Sections 1(4) and 2(a)-(c)"
    pdfFile := teaPdf
    pdfPage := 4
    verbatim := "(4) It applies in the first instance to all tea plantations, but the Provincial Government may, by notification in the official Gazette, apply it to any other area of land measuring twenty-five acres or more and used or intended to be used for growing tea whereon less than thirty persons are employed, or were employed on any day of the preceding twelve months. | (a) “adolescent” means a person who has completed his fifteenth year but has not completed his seventeenth year; (b) “adult” means a person who has completed his seventeenth year; (c) “child” means a person who has not completed his fifteenth year;" }

def teaS2Text : StatutoryText :=
  { act := "Tea Plantations Labour Ordinance, 1962 (Ordinance No. XXXIX of 1962)"
    citation := "Section 2(g), (j)"
    pdfFile := teaPdf
    pdfPage := 5
    verbatim := "(g) “tea plantation” means any land used or intended to be used for growing tea which measures twenty five acres or more and whereon thirty or more persons are employed, or were employed on any day of the preceding twelve months; | (j) “worker” means a person employed in a tea plantation for hire or reward, whether directly or through any agency, to do any work, skilled, unskilled, manual or clerical, but does not include- (i) a medical officer at the plantation; (ii) any person whose monthly wages exceed five hundred rupees; or (iii) a person employed in a tea plantation primarily in a managerial capacity notwithstanding that his monthly wages do not exceed five hundred rupees;" }

/-- **s. 2(g):** a "tea plantation": `≥ 25` acres **and** `≥ 30` persons employed now or on any
day of the preceding twelve months (`peakPersons` = the maximum over that window). -/
def teaIsPlantation (acres peakPersons : Nat) : Bool := decide (25 ≤ acres) && decide (30 ≤ peakPersons)

/-- **s. 1(4):** the Ordinance applies to tea plantations and, by notification, to other
`≥ 25`-acre tea land with fewer than thirty persons. -/
def teaOrdinanceApplies (acres peakPersons : Nat) (notified : Bool) : Bool :=
  teaIsPlantation acres peakPersons || (notified && decide (25 ≤ acres))

theorem tea_plantation_thresholds :
    teaIsPlantation 25 30 = true ∧ teaIsPlantation 24 300 = false ∧ teaIsPlantation 25 29 = false :=
  by decide +kernel

/-- Land under `25` acres is never covered, even by notification. -/
theorem tea_small_land_never_covered (a p : Nat) (n : Bool) (h : a < 25) :
    teaOrdinanceApplies a p n = false := by
  change ((decide (25 ≤ a) && decide (30 ≤ p)) || (n && decide (25 ≤ a))) = false
  rw [decide_eq_false (Nat.not_le_of_gt h)]
  cases n <;> rfl

theorem tea_notification_extends_to_small_workforce : teaOrdinanceApplies 25 5 true = true := by
  decide +kernel

/-- **s. 2(j)(ii):** a person whose monthly wages exceed `Rs. 500` is not a "worker". -/
def teaWageExcludesWorker (monthlyWages : Nat) : Bool := decide (500 < monthlyWages)

theorem tea_worker_wage_boundary :
    teaWageExcludesWorker 500 = false ∧ teaWageExcludesWorker 501 = true := by decide +kernel

/-- **s. 2(a)–(c):** age classes by completed years. -/
inductive TeaAgeClass where
  | child
  | adolescent
  | adult
  deriving DecidableEq, Repr

def teaAgeClass (completedYears : Nat) : TeaAgeClass :=
  if completedYears < 15 then .child else if completedYears < 17 then .adolescent else .adult

theorem tea_age_classes :
    teaAgeClass 14 = .child ∧ teaAgeClass 15 = .adolescent ∧ teaAgeClass 16 = .adolescent ∧
      teaAgeClass 17 = .adult := by decide +kernel

def teaS11Text : StatutoryText :=
  { act := "Tea Plantations Labour Ordinance, 1962 (Ordinance No. XXXIX of 1962)"
    citation := "Sections 11(1), 12, 14 and 17(1)"
    pdfFile := teaPdf
    pdfPage := 7
    verbatim := "11. Canteens.___(1) The Provincial Government may make rules requiring that in every tea plantation wherein one hundred and fifty or more workers are ordinarily employed, one or more canteens shall be provided and maintained by the employer for the use of the workers. | 12. Creches.-The Provincial Government may make rules providing that in every tea plantation wherein forty or more women workers are employed or were employed on any day of the preceding twelve months the employer shall provide and maintain, in such manner and of such-standard as may be prescribed, rooms for the use of such of the children of the women workers as are below the age of six years. | 14. Educational facilities.-Where the children between the ages of six and twelve of workers employed in any tea plantation exceed twenty five in number, the Provincial Government may make rules requiring every employer to provide educational facilities for the children in such manner and of such standard as may be prescribed. | 17. Welfare Officers.___(1) In every tea plantation wherein three hundred or,more workers are ordinarily employed the employer shall employ such number of Welfare Officers as may be prescribed." }

/-- **ss. 11, 12, 14, 17:** welfare thresholds. Canteen rules `≥ 150` workers; creche rules
`≥ 40` women workers (children below `6`); education rules where children aged `6..12` exceed
`25`; Welfare Officers `≥ 300` workers. -/
def teaCanteenRulesMayApply (workers : Nat) : Bool := decide (150 ≤ workers)

def teaCrecheRulesMayApply (womenWorkers : Nat) : Bool := decide (40 ≤ womenWorkers)

def teaEducationRulesMayApply (childrenAgedSixToTwelve : Nat) : Bool := decide (25 < childrenAgedSixToTwelve)

def teaWelfareOfficersRequired (workers : Nat) : Bool := decide (300 ≤ workers)

theorem tea_welfare_thresholds :
    teaCanteenRulesMayApply 149 = false ∧ teaCanteenRulesMayApply 150 = true ∧
      teaCrecheRulesMayApply 40 = true ∧ teaEducationRulesMayApply 25 = false ∧
      teaEducationRulesMayApply 26 = true ∧ teaWelfareOfficersRequired 299 = false := by
  decide +kernel

def teaS18Text : StatutoryText :=
  { act := "Tea Plantations Labour Ordinance, 1962 (Ordinance No. XXXIX of 1962)"
    citation := "Sections 18 and 19"
    pdfFile := teaPdf
    pdfPage := 8
    verbatim := "18. Weekly hours, spread-over and daily intervals for rest.-The Provincial Government may make rules providing for the regulation of the weekly working hours, their spread-over per day, and the daily intervals for rest, for the workers, | (2) Notwithstanding anything contained in clause (a) of sub-section (1) where a worker is willing to work on any day of rest which is not a closed holiday in the tea plantation, nothing contained in this section shall prevent him from doing so: Provided that in so doing a worker does not work for more than ten days consecutively without a holiday for a whole day intervening. Explanation.- Nothing contained in this section shall apply to any worker whose total period of employment, including any day spent on leave, is less than six days." }

/-- **s. 18:** no statutory weekly-hours ceiling is printed; hours are left to rules. -/
def teaStatutoryWeeklyHourCap : Option Nat := none

theorem tea_no_statutory_hour_cap : teaStatutoryWeeklyHourCap = none := rfl

/-- **s. 19(2) proviso and Explanation:** voluntary work on rest days may not run more than `ten`
days consecutively; the section does not apply to employment of less than `six` days. -/
def teaConsecutiveDaysLawful (consecutiveDays totalEmploymentDays : Nat) : Bool :=
  decide (totalEmploymentDays < 6) || decide (consecutiveDays ≤ 10)

theorem tea_ten_consecutive_days :
    teaConsecutiveDaysLawful 10 30 = true ∧ teaConsecutiveDaysLawful 11 30 = false := by
  decide +kernel

def teaS20Text : StatutoryText :=
  { act := "Tea Plantations Labour Ordinance, 1962 (Ordinance No. XXXIX of 1962)"
    citation := "Sections 20(3), 21 and 22"
    pdfFile := teaPdf
    pdfPage := 8
    verbatim := "(3) An employer may refuse to employ a worker for any day if on that day he turns up for work more than half an hour after the time fixed for the commencement of the day’s work. | 21. Prohibition of employment of young children.-No child who has not completed his twelfth year shall be required or allowed to work in any tea plantation. | 22. Night work for women and children.-Except with the permission of the chief inspector, no woman or child worker shall be a employed in any tea plantation otherwise than between the hours of 6 A M. and 7 P.M. Provided that nothing in this section shall be deemed to apply to midwives and nurses employed as such in any tea plantations." }

/-- **s. 20(3):** may refuse a worker more than half an hour late. -/
def teaMayRefuseLateWorker (minutesLate : Nat) : Bool := decide (30 < minutesLate)

/-- **ss. 21, 23:** may a person of `completedYears` work? Minimum age `12`; children who have
completed `12` and adolescents need a fitness certificate in the employer's custody **and** a
token. -/
def teaMayWork (completedYears : Nat) (certificateInCustody carriesToken : Bool) : Bool :=
  decide (12 ≤ completedYears) &&
    (decide (17 ≤ completedYears) || (certificateInCustody && carriesToken))

theorem tea_minimum_age_twelve (c t : Bool) : teaMayWork 11 c t = false := rfl

theorem tea_young_need_certificate_and_token :
    teaMayWork 12 true true = true ∧ teaMayWork 16 true false = false ∧
      teaMayWork 17 false false = true := by decide +kernel

/-- **s. 22:** women and children work only between `6 A.M.` and `7 P.M.` (minutes since
midnight), unless the chief inspector permits or they are midwives / nurses. Adolescents
who are not women are **not** covered. -/
def teaNightWorkLawful (woman : Bool) (cls : TeaAgeClass) (midwifeOrNurse permitted : Bool)
    (startMinute endMinute : Nat) : Bool :=
  let covered := woman || (match cls with | .child => true | _ => false)
  if covered && !midwifeOrNurse && !permitted then
    decide (6 * 60 ≤ startMinute) && decide (endMinute ≤ 19 * 60)
  else true

theorem tea_night_work :
    teaNightWorkLawful true .adult false false (6 * 60) (19 * 60) = true ∧
      teaNightWorkLawful true .adult false false (6 * 60) (19 * 60 + 1) = false ∧
      teaNightWorkLawful false .adolescent false false 0 (24 * 60) = true ∧
      teaNightWorkLawful true .adult true false 0 (24 * 60) = true := by decide +kernel

def teaS23Text : StatutoryText :=
  { act := "Tea Plantations Labour Ordinance, 1962 (Ordinance No. XXXIX of 1962)"
    citation := "Sections 23 and 24(2)"
    pdfFile := teaPdf
    pdfPage := 9
    verbatim := "(a) a certificate of fitness granted with reference to him under section 24 is in the custody of the employer; and (b) such child or adolescent carries with him while he is at work a toke giving a reference to such certificate. | (2) A certificate of fitness granted under this section shall be valid for a period of twelve months from the date thereof, but may be renewed." }

/-- **s. 24(2):** a fitness certificate is valid for `twelve months` from its date
(calendar-date `ymd` clock, aligned via `withinCalendarYears 1` with OIC Art. 19(c)(4) and
MOF Schedule para. 13). -/
def teaCertificateValid (issueDate date : Nat) : Bool :=
  withinCalendarYears 1 issueDate date

theorem tea_certificate_expires (i : Nat) :
    teaCertificateValid i (i + 10000) = true ∧ teaCertificateValid i (i + 10000 + 1) = false :=
  ⟨withinCalendarYears_anniversary 1 i, withinCalendarYears_day_after_anniversary 1 i⟩

/-- Intra-month precision: a certificate granted on `15 Jan 2024` remains valid on `10 Jan 2025`
and through its 12-month anniversary (`15 Jan 2025`), and expires on `16 Jan 2025`. -/
theorem tea_certificate_calendar_day_boundary :
    teaCertificateValid (ymd 2024 1 15) (ymd 2025 1 10) = true ∧
      teaCertificateValid (ymd 2024 1 15) (ymd 2025 1 15) = true ∧
      teaCertificateValid (ymd 2024 1 15) (ymd 2025 1 16) = false := by decide +kernel

def teaS27Text : StatutoryText :=
  { act := "Tea Plantations Labour Ordinance, 1962 (Ordinance No. XXXIX of 1962)"
    citation := "Section 27"
    pdfFile := teaPdf
    pdfPage := 9
    verbatim := "27. Annual leave with wages.___(1) Every worker shall be allowed leave with wages for a number of days calculated at the rate of. (a) if an adult, one day for every thirty days of work performed by him; and (b) if a young person, one day for every twenty days of work performed by him: Provided that a period of leave shall be inclusive of any holiday which may occur during such period. (2) if a worker does not in any one period of twelve months taken the whole of the leave allowed to him under sub-section (1) any leave not taken by him shall be added to the leave to be allowed to him under that sub-section in the succeeding period of twelve months. (3) A worker shall cease to earn any leave under this section when the leave with wages due to him amounts to thirty days." }

/-- **s. 27(1):** leave earned: one day per completed `30` (adult) or `20` (young person) days of
work. -/
def teaLeaveEarned (adult : Bool) (daysWorked : Nat) : Nat :=
  daysWorked / (if adult then 30 else 20)

/-- **s. 27(2)–(3):** untaken leave carries forward, but earning stops once `30` days are due.
Clamped to `30` via `min 30 (prior + earned)` so even an out-of-range `prior` input cannot
exceed the statutory 30-day ceiling. -/
def teaLeaveBalance (prior earned : Nat) : Nat :=
  min 30 (prior + earned)

theorem tea_leave_rates :
    teaLeaveEarned true 30 = 1 ∧ teaLeaveEarned true 29 = 0 ∧ teaLeaveEarned false 20 = 1 ∧
      teaLeaveEarned true 300 = 10 ∧ teaLeaveEarned false 300 = 15 := by decide +kernel

/-- The accumulated balance never exceeds `30` days (unconditionally clamped to `30`). -/
theorem tea_leave_balance_capped (prior earned : Nat) :
    teaLeaveBalance prior earned ≤ 30 :=
  z_min_le_left 30 (prior + earned)

/-- Below the cap, carried-forward leave is never lost. -/
theorem tea_leave_carry_forward (prior earned : Nat) (h : prior + earned ≤ 30) :
    teaLeaveBalance prior earned = prior + earned :=
  z_min_eq_right h

def teaS28Text : StatutoryText :=
  { act := "Tea Plantations Labour Ordinance, 1962 (Ordinance No. XXXIX of 1962)"
    citation := "Sections 28, 29 and 30(2)"
    pdfFile := teaPdf
    pdfPage := 10
    verbatim := "28. Festival holidays.-Every worker shall be allowed in a year not less than five days’ paid festival holidays which shall be determined by the employer in consultation with the workers. 29. Sick leave.-Every worker shall be allowed in a year fifteen days sick leave on half average wages. | (2) A worker who has been allowed leave under section 27 for any period not less than four days in the case of an adult and five days In the case of a young person shall, before his leave begins, be paid his wages for the period of the leave allowed." }

/-- **ss. 28–29:** at least `5` paid festival holidays and `15` days' sick leave on half average
wages a year. **s. 30(2):** wages paid in advance for leave of `≥ 4` days (adult) / `≥ 5` days
(young person). -/
def teaFestivalHolidaysFloor : Nat := 5

def teaSickLeaveDays : Nat := 15

def teaLeaveWagesPrepaid (adult : Bool) (leaveDays : Nat) : Bool :=
  decide ((if adult then 4 else 5) ≤ leaveDays)

theorem tea_leave_prepayment :
    teaLeaveWagesPrepaid true 4 = true ∧ teaLeaveWagesPrepaid false 4 = false ∧
      teaLeaveWagesPrepaid false 5 = true := by decide +kernel

def teaS32Text : StatutoryText :=
  { act := "Tea Plantations Labour Ordinance, 1962 (Ordinance No. XXXIX of 1962)"
    citation := "Sections 32(1), 33, 34 and 35"
    pdfFile := teaPdf
    pdfPage := 10
    verbatim := "32. Obstruction.___(1) Whoever obstructs an inspector in the discharge of his duties under this Ordinance or refuses or willfully neglects to afford the inspector any reasonable facility for making any inspection, examination of inquiry authorized by or under this Ordinance in relation to any plantation, shall be punishable with imprisonment for a term which may extend to three months, or with fine which may extend to five hundred rupees, or with both. | 33. Penalty for contraventions of provisions relating to medical facilities.-Any employer who contravenes the provisions of section 10 shall be punishable with imprisonment which may extend to three months, or with fine which may extend to five hundred rupees, or with both. | 34. Use of false certificate of fitness.-Whoever knowingly uses or attempts to use as a certificate of fitness granted to himself under section 24 a certificate granted to another person under that section, or having been granted a certificate of fitness to himself, knowingly allows it to be used, or allows an attempt to use it to be made by another person, shall be punishable with imprisonment which may extend to one month, or with fine which may extend to fifty rupees, or with both. | 35. Contravention of provisions regarding employment of labour.-Whoever except as otherwise permitted by or under this Ordinance, contravenes any provision of this Ordinance or of any rules made thereunder, prohibiting, restricting or regulating the employment of persons in a tea plantation, shall be punishable with imprisonment for a term which may extend to three months, or with fine which may extend to five hundred rupees, or with both." }

def teaS36Text : StatutoryText :=
  { act := "Tea Plantations Labour Ordinance, 1962 (Ordinance No. XXXIX of 1962)"
    citation := "Sections 36 and 37"
    pdfFile := teaPdf
    pdfPage := 11
    verbatim := "36. Other offences.-Whoever contravenes any of the provisions of this Ordinance or of any rules made thereunder for which no other penalty is elsewhere provided by this Ordinance or the rules, shall be punishable with imprisonment for a term which may extend to three months, or with fine which may extend to five hundred rupees, or with both. 37. Enhanced penalty after previous conviction.-If any person who has been convicted of any offence punishable under this Ordinance is again guilty of an offence involving a contravention of the same provision, he shall be punishable on a subsequent conviction with imprisonment which may extend to six months, or with fine which may extend to one thousand rupees, or with both." }

/-- **ss. 32, 33, 35, 36:** imprisonment `≤ 3` months, fine `≤ Rs. 500`, or both. -/
def teaGeneralPenalty : Penalty := { maxMonths := 3, fineCap := some 500, mode := .orBoth }

/-- **s. 34:** false fitness certificate — `≤ 1` month, `≤ Rs. 50`, or both. -/
def teaFalseCertificatePenalty : Penalty := { maxMonths := 1, fineCap := some 50, mode := .orBoth }

/-- **s. 37:** subsequent conviction for contravening the **same** provision — `≤ 6` months,
`≤ Rs. 1,000`, or both. -/
def teaRepeatPenalty : Penalty := { maxMonths := 6, fineCap := some 1000, mode := .orBoth }

def teaApplicablePenalty (base : Penalty) (previouslyConvictedSameProvision : Bool) : Penalty :=
  if previouslyConvictedSameProvision then teaRepeatPenalty else base

theorem tea_repeat_doubles_general_band :
    (teaApplicablePenalty teaGeneralPenalty true).maxMonths = 2 * teaGeneralPenalty.maxMonths ∧
      (teaApplicablePenalty teaGeneralPenalty false).fineWithinCap 501 = false ∧
      (teaApplicablePenalty teaGeneralPenalty true).fineWithinCap 1000 = true := by decide +kernel

def teaS38Text : StatutoryText :=
  { act := "Tea Plantations Labour Ordinance, 1962 (Ordinance No. XXXIX of 1962)"
    citation := "Section 38 and proviso (b); Section 39"
    pdfFile := teaPdf
    pdfPage := 11
    verbatim := "38. Exemption of employer from liability in certain cases.-Where an employer charged with an offence under this Ordinance alleges that another person is the actual offender, he shall be entitled upon complaint made by him in this behalf to have, on giving to the prosecutor in this behalf three clear days’ notice in writing of his intention so to do, that other person brought before the court on the day appointed for the hearing of the case | (b) if, in spite of due diligence, the person alleged as the actual offender cannot be brought before the court on the day appointed for the hearing of the ease, court shall adjourn the hearing thereof from time to time so, however, that the total period of such adjournment does not exceed three months, and if, by the end of the said period, the person alleged as the actual offender cannot still be brought before the court, the court shall proceed to bear the case against the employer. | 39. Cognizance of offences.___ No court shall take cognizance of any offence punishable under this Ordinance except on complaint made by the chief inspector or any person authorized by him in this behalf and no court inferior to that of a Magistrate of the first class shall try any offence punishable under this Ordinance." }

/-- **s. 38 proviso (b):** total adjournment awaiting the alleged actual offender may not exceed
`three months`. -/
def teaAdjournmentWithinLimit (totalAdjournmentMonths : Nat) : Bool := decide (totalAdjournmentMonths ≤ 3)

def teaS40Text : StatutoryText :=
  { act := "Tea Plantations Labour Ordinance, 1962 (Ordinance No. XXXIX of 1962)"
    citation := "Section 40"
    pdfFile := teaPdf
    pdfPage := 11
    verbatim := "40. Limitation of prosecutions.-No court shall take cognizance of any offence punishable under this Ordinance unless the complaint thereof has been made or is made within three months from the date on which the alleged commission of the offence comes to the knowledge of an inspector:" }

def teaS40ProvisoText : StatutoryText :=
  { act := "Tea Plantations Labour Ordinance, 1962 (Ordinance No. XXXIX of 1962)"
    citation := "Section 40, proviso; Section 41"
    pdfFile := teaPdf
    pdfPage := 12
    verbatim := "Provided that, where the offence consists of disobeying a written order made by an inspector, complaint thereof may be made within six months of the date on which the offence is alleged to have been committed. | 41. Indemnity.-No suit, prosecution or other legal proceeding shall lie against any person for anything which is in good faith done or intended to be done under this Ordinance." }

/-- **s. 40:** complaint within `three months` of the offence coming to an inspector's knowledge;
for disobedience of an inspector's written order, alternatively within `six months` of
commission. -/
def teaComplaintTimely (writtenOrderOffence : Bool) (commissionMonth knowledgeMonth complaintMonth : Nat) :
    Bool :=
  withinMonths 3 knowledgeMonth complaintMonth ||
    (writtenOrderOffence && withinMonths 6 commissionMonth complaintMonth)

theorem tea_complaint_clocks :
    teaComplaintTimely false 0 0 4 = false ∧ teaComplaintTimely true 0 0 6 = true ∧
      teaComplaintTimely true 0 0 7 = false ∧ teaComplaintTimely false 0 10 13 = true := by
  decide +kernel


/-! ## 7. Control of Employment Ordinance, 1965 (Ordinance No. XXXII of 1965)

Verification notes against the official PDF:
- **s. 1(2)–(3):** extra-territorial (all citizens; Pakistani vessels and aircraft wherever
  they may be); promulgated `18th September, 1965` but `"deemed to have taken effect on the
  eighth day of September, 1965"` (ten days retrospectively).
- **s. 4(1):** **eight** ex-officio / nominated seats; quorum `"Three members of the Board
  (including the Chairman)"`. **s. 8(3):** Advisory Committee quorum three including the
  Chairman. **s. 9(3):** Tribunal of a chairman and two members; **s. 9(4):** no Board member.
- **s. 7:** report within `three months`; employer's exemption application within `seven days`;
  Tribunal compensation `"not less than six months' remuneration"` (**no ceiling**); s. 7(4)
  fine `≤ Rs. 1,000` **only** plus a court-ordered sum `≤ six months' remuneration`.
- **s. 13:** `≤ 6` months, `≤ Rs. 1,000`, or both; cognizable; no cognizance without the Board's
  previous written sanction. **s. 10** heading is misprinted `"Wetified"` for `"Notified"`. -/

def coeS1Text : StatutoryText :=
  { act := "Control of Employment Ordinance, 1965 (Ordinance No. XXXII of 1965)"
    citation := "Section 1(2)-(3)"
    pdfFile := coePdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan, and also applies to all citizens of Pakistan, and vehicles, vessels and aircraft registered in or chartered for Pakistan wherever they may be. (3) It shall come into force at once and shall be deemed to have taken effect on the eighth day of September, 1965." }

/-- **s. 1(3):** the Ordinance's deemed commencement precedes its promulgation. -/
def coeDeemedCommencement : Nat := ymd 1965 9 8

def coePromulgation : Nat := ymd 1965 9 18

theorem coe_retrospective_effect : coeDeemedCommencement < coePromulgation := by decide +kernel

def coeS4Text : StatutoryText :=
  { act := "Control of Employment Ordinance, 1965 (Ordinance No. XXXII of 1965)"
    citation := "Section 4(1)(i)-(v)"
    pdfFile := coePdf
    pdfPage := 3
    verbatim := "4. Manpower Board.___ (1) The Provincial Government shall constitute a Manpower Board consisting of___ (i) the Secretary of the Labour Department of the Provincial Government, who shall be the Chairman of the Board; (ii) one member to represent the Industries Department of the Provincial Government, to be nominated by the Department; (iii) a Deputy Secretary in the Finance Department of the Provincial Government, to be nominated by that Department; (iv) one member to represent the General Headquarters, to be nominated by that Headquarters; (v) one member to represent the Railway Board of the Province, to be nominated by that Board;" }

def coeS4QuorumText : StatutoryText :=
  { act := "Control of Employment Ordinance, 1965 (Ordinance No. XXXII of 1965)"
    citation := "Section 4(1)(vi)-(viii), (2)"
    pdfFile := coePdf
    pdfPage := 4
    verbatim := "(vi) one member to represent the Road Transport Corporation of the Province, to be nominated by that Corporation; (vii) the Adviser, Technical Education of the Provincial Government; and (viii) the Deputy Secretary (Co‑ordination) in the Home Department of the Provincial Government. | (2) In the absence of the Secretary of the Labour Department a person nominated by him shall act as the Chairman of the Board. Three members of the Board (including the Chairman) shall constitute a quorum at a meeting of the Board." }

/-- **s. 4(1):** the eight seats of a Provincial Manpower Board. -/
inductive CoeBoardSeat where
  | labourSecretaryChairman
  | industriesDepartment
  | financeDeputySecretary
  | generalHeadquarters
  | railwayBoard
  | roadTransportCorporation
  | adviserTechnicalEducation
  | homeDeputySecretaryCoordination
  deriving DecidableEq, Repr

def coeBoardSeats : List CoeBoardSeat :=
  [.labourSecretaryChairman, .industriesDepartment, .financeDeputySecretary, .generalHeadquarters,
    .railwayBoard, .roadTransportCorporation, .adviserTechnicalEducation,
    .homeDeputySecretaryCoordination]

theorem coe_board_has_eight_seats : coeBoardSeats.length = 8 := rfl

/-- **s. 4(1)–(2):** a Board meeting is quorate with three members **including the Chairman**
(or the person acting as Chairman under s. 4(2)). -/
def coeBoardQuorate (membersPresent : Nat) (chairmanOrActingChairmanPresent : Bool) : Bool :=
  chairmanOrActingChairmanPresent && decide (3 ≤ membersPresent)

theorem coe_board_quorum :
    coeBoardQuorate 3 true = true ∧ coeBoardQuorate 2 true = false ∧
      coeBoardQuorate 8 false = false := by decide +kernel

def coeS6Text : StatutoryText :=
  { act := "Control of Employment Ordinance, 1965 (Ordinance No. XXXII of 1965)"
    citation := "Section 6(2)-(3)"
    pdfFile := coePdf
    pdfPage := 5
    verbatim := "(2) Any person or industrial undertaking aggrieved by an order or direction of the Board may prefer an appeal against such order or direction to the Provincial Government or to such officer or authority as the Provincial Government may appoint, and the decision of the Provincial Government or such officer or authority, as the case may be, shall be final: Provided that no orders on such appeal shall be passed unless the appellant has been given an opportunity of being heard. (3) Failure or neglect to comply with any order or direction of the Board or, where an appeal is preferred under sub‑section (2), with the final decision thereon shall be an offence under the Ordinance." }

/-- **s. 6(2) proviso:** no order on appeal unless the appellant has been heard; the decision is
final. -/
def coeAppealOrderValid (appellantHeard : Bool) : Bool := appellantHeard

theorem coe_appeal_requires_hearing : coeAppealOrderValid false = false := rfl

def coeS7Text : StatutoryText :=
  { act := "Control of Employment Ordinance, 1965 (Ordinance No. XXXII of 1965)"
    citation := "Section 7(1)-(2)"
    pdfFile := coePdf
    pdfPage := 5
    verbatim := "7. Reinstatement of person released under the orders of the Board.___3 (1) Subject to the other provisions of this section, every employer by whom a person was released for any essential work or for service under the Compulsory Service in the Armed Forces Ordinance, 1971 (XXXI of 1971), in pursuance of an order or requisition of the Board or of a notice served under section 5 of the said Ordinance shall, on the termination of, or release from, such work or service, reinstate such person in his former employment from which he was released and, if such reinstatement is less favourable to such person than that to which he would, in the ordinary course, have been entitled, give him such employment as is not so less favourable: Provided that the employer shall not be required to so reinstate or employ any person if such person does not apply or report to him for the purpose within three months of the termination of, or release from, the essential work or such service. (2) Where for any reason reinstatement or employment under sub-section (l) is not practicable, the employer shall, within seven days from the date on which the person to be reinstated or employed applies or reports himself for reinstatement or employment, make an application to the Tribunal for exemption from the provisions of sub‑section (1)." }

/-- **s. 7(1) proviso:** the reinstatement duty lapses unless the person reports within `three
months` of termination of, or release from, the essential work or service. -/
def coeReinstatementOwed (releaseMonth reportMonth : Nat) : Bool := withinMonths 3 releaseMonth reportMonth

/-- **s. 7(2):** the employer must apply to the Tribunal within `seven days` of the report. -/
def coeExemptionApplicationTimely (reportDay applicationDay : Nat) : Bool :=
  withinDays 7 reportDay applicationDay

theorem coe_report_month_four_late (r : Nat) : coeReinstatementOwed r (r + 3 + 1) = false :=
  withinMonths_month_after 3 r

theorem coe_application_day_seven_ok (r : Nat) : coeExemptionApplicationTimely r (r + 7) = true :=
  withinDays_last_day 7 r

def coeS7_3Text : StatutoryText :=
  { act := "Control of Employment Ordinance, 1965 (Ordinance No. XXXII of 1965)"
    citation := "Section 7(3)-(5)"
    pdfFile := coePdf
    pdfPage := 6
    verbatim := "(3) Upon an application of the employer under sub‑section (2), the Tribunal shall, after such enquiry and hearing as it considers necessary, make an order either___ (a) exempting the employer from the provisions of sub‑section (l); in which case the employer shall be required to pay to such person a compensation of a sum not less than six months’ remuneration of the person calculated at the rate he was entitled to when he was released by the employer ; or (b) requiring the employer to reinstate or give employment to such person in the terms of sub‑section (1) or on such terms and conditions as it may specify in the order. (4) If any employer contravenes the provisions of sub‑section (1), or fails or neglects to carry out the order of the Tribunal under sub-section (3), he shall be guilty of an offence under this Ordinance and be punishable with fine which may extend to one thousand rupees and, if the Court by which he is convicted so directs shall also be liable to pay to the person with respect to whose reinstatement or employment he has been convicted such sum not exceeding six months’ remuneration of that person calculated at the rate he was entitled to when he was released as the Court may specify, in addition to pay compensation he is required to pay under clause (a) of sub‑section (3). (5) Any sum which the employer is required to pay under an order of the Tribunal under sub‑section (3) or an order of the Court under sub‑section (4), shall be recoverable as if it were a fine imposed by a Court." }

/-- **s. 7(3)(a):** compensation on exemption — **not less than** six months' remuneration (no
ceiling printed). -/
def coeTribunalCompensationLawful (monthlyRemuneration amount : Nat) : Bool :=
  decide (6 * monthlyRemuneration ≤ amount)

/-- **s. 7(4):** fine `≤ Rs. 1,000` (fine only) plus, if the court directs, a sum **not exceeding**
six months' remuneration. -/
def coeS7Penalty : Penalty := { imprisonmentKind := .none, fineCap := some 1000, mode := .fineOnly }

def coeCourtSumLawful (monthlyRemuneration amount : Nat) : Bool :=
  decide (amount ≤ 6 * monthlyRemuneration)

theorem coe_s7_compensation_floor_and_court_ceiling :
    coeTribunalCompensationLawful 1000 6000 = true ∧ coeTribunalCompensationLawful 1000 5999 = false ∧
      coeTribunalCompensationLawful 1000 60000 = true ∧ coeCourtSumLawful 1000 6001 = false ∧
      coeS7Penalty.imprisonmentLawful 1 = false := by decide +kernel

def coeS8Text : StatutoryText :=
  { act := "Control of Employment Ordinance, 1965 (Ordinance No. XXXII of 1965)"
    citation := "Section 8(3)"
    pdfFile := coePdf
    pdfPage := 6
    verbatim := "(3) Three members including the Chairman shall constitute a quorum at a meeting of the Advisory Committee." }

/-- **s. 8(3):** Advisory Committee quorum — three members including the Chairman. -/
def coeAdvisoryQuorate (membersPresent : Nat) (chairmanPresent : Bool) : Bool :=
  chairmanPresent && decide (3 ≤ membersPresent)

theorem coe_advisory_quorum_needs_chairman (n : Nat) : coeAdvisoryQuorate n false = false := rfl

def coeS9Text : StatutoryText :=
  { act := "Control of Employment Ordinance, 1965 (Ordinance No. XXXII of 1965)"
    citation := "Section 9(3), (4)"
    pdfFile := coePdf
    pdfPage := 7
    verbatim := "(3) The Tribunal constituted under sub‑section (2) shall consist of a chairman and two members, all being appointed by the Provincial Government, one of the members being appointed to represent the workers of the area concerned and the other to represent the employers of the area. | (4) A member of the Board shall not be appointed to be member of a Tribunal." }

/-- **s. 9(3)–(4):** a Manpower Tribunal constituted under s. 9(2) has a chairman and two members
(one for workers, one for employers), none of whom may be a Board member. -/
def coeTribunalSize : Nat := 1 + 2

def coeTribunalAppointmentValid (isBoardMember : Bool) : Bool := !isBoardMember

theorem coe_tribunal_composition :
    coeTribunalSize = 3 ∧ coeTribunalAppointmentValid true = false := ⟨rfl, rfl⟩

def coeS13Text : StatutoryText :=
  { act := "Control of Employment Ordinance, 1965 (Ordinance No. XXXII of 1965)"
    citation := "Sections 13, 15 and 16(2)"
    pdfFile := coePdf
    pdfPage := 8
    verbatim := "13. Penalty and procedure.___ (1) Whoever is guilty of an offence under this Ordinance or the rules made thereunder shall, save as otherwise provided elsewhere in this Ordinance or in the rules, be punishable with imprisonment for a term which may extend to six months or with fine which may extend to one thousand rupees, or with both. (2) Notwithstanding anything contained in the Code of Criminal Procedure, 1898 (Act V of 1898), an offence under this Ordinance shall be cognizable. (3) No Court shall take cognizance of an offence under this Ordinance except with the previous sanction in writing of the Board. (4) No Court inferior to that of a Magistrate of the first class shall try an offence under this Ordinance. | 15. Indemnity.___ No suit, prosecution or other legal proceeding shall be instituted in any Court in respect of anything in good faith done or intended to be done under this Ordinance. | (2) Rules made under sub‑section (1) may provide any contravention thereof shall be punishable with a penalty not exceeding that provided in section 13." }

/-- **s. 13(1):** `≤ 6` months, `≤ Rs. 1,000`, or both. -/
def coeS13Penalty : Penalty := { maxMonths := 6, fineCap := some 1000, mode := .orBoth }

/-- **s. 13(2):** an offence under this Ordinance is unconditionally cognizable notwithstanding
the Code of Criminal Procedure, 1898 — distinct from a Court's power to take cognizance under
s. 13(3). -/
def coeOffenceIsCognizable : Bool := true

/-- **s. 13(3):** no Court shall take cognizance of an offence under this Ordinance except with
the previous sanction in writing of the Board. -/
def coeCourtMayTakeCognizance (boardWrittenSanction : Bool) : Bool := boardWrittenSanction

/-- **s. 16(2):** a rule-penalty may not exceed the s. 13 penalty. -/
def coeRulePenaltyWithinS13 (p : Penalty) : Bool :=
  decide (p.maxMonths ≤ 6) &&
    match p.fineCap with
    | none => false
    | some c => decide (c ≤ 1000)

theorem coe_s13_bounds :
    coeS13Penalty.imprisonmentLawful 6 = true ∧ coeS13Penalty.imprisonmentLawful 7 = false ∧
      coeOffenceIsCognizable = true ∧
      coeCourtMayTakeCognizance false = false ∧ coeCourtMayTakeCognizance true = true ∧
      coeRulePenaltyWithinS13 coeS13Penalty = true ∧
      coeRulePenaltyWithinS13 { maxMonths := 6, fineCap := none, mode := .orBoth } = false := by
  decide +kernel

def coeS17Text : StatutoryText :=
  { act := "Control of Employment Ordinance, 1965 (Ordinance No. XXXII of 1965)"
    citation := "Section 17"
    pdfFile := coePdf
    pdfPage := 8
    verbatim := "17. Savings.___ Nothing in this Ordinance shall apply to any industrial undertaking owned or managed, or person employed, by the Federal Government or a Provincial Government or by such authority, body or institution as may be notified in this behalf by the Federal Government or the Provincial Government." }

/-- **s. 17:** the Ordinance does not apply to undertakings owned or managed, or persons employed,
by the Federal or a Provincial Government or a notified authority. -/
def coeApplies (governmentOrNotifiedAuthority : Bool) : Bool := !governmentOrNotifiedAuthority

theorem coe_government_undertakings_excluded : coeApplies true = false := rfl


/-! ## 8. Compulsory Service in the Armed Forces Ordinance, 1971 (Ordinance No. XXXI of 1971)

Verification notes against the official PDF (`Updated till 19.04.2023`):
- **s. 1(2) & s. 3(1):** applies **only** to `"all essential persons and ex-servicemen"`
  (s. 1(2)), and excludes Armed Forces / Civilian Armed Forces members (reservists remain
  subject to ss. 9–10) and the **sole surviving son or daughter** where a sibling was killed in
  action or died in service. Covered persons are liable `"if he is not over the age of sixty
  years"` — modelled here as exact age not exceeding `60` years (`≤ 720` months; a completed-
  years reading up to the 61st birthday is also textually available). **s. 3(2) proviso:** a
  medical practitioner's liability ceases after `two years` of service.
- **s. 9(3)(a):** compensation `"not less than six months' nor more than twelve months'
remuneration"`, payable `within three months of the order`; **s. 9(4):** court may add up to
  `twelve months'`. Contrast Control of Employment s. 7(3)(a): **no ceiling**.
- **s. 10(1):** **rigorous** imprisonment `≤ 7` years, or fine `≤ Rs. 10,000`, or both. -/

def csafS1Text : StatutoryText :=
  { act := "Compulsory Service in the Armed Forces Ordinance, 1971 (Ordinance No. XXXI of 1971)"
    citation := "Section 1(2)"
    pdfFile := csafPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan and applies to all essential persons and ex-servicemen wherever they may be; but does not apply to:- (a) any person who is a member of, or employed by, any of the Armed Forces, or the Civilian Armed Forces, or, except for the provisions of sections 9 and 10, to the reserves of such Armed Forces or Civilian Armed Forces; or (b) the sole surviving son or daughter, where one or more sons or daughters of a family have been killed in action or have died while serving in the Armed Forces" }

/-- **s. 1(2):** persons outside the Ordinance. -/
inductive CsafExclusion where
  | none
  | armedOrCivilArmedForcesMember
  | soleSurvivingChildOfFallen
  deriving DecidableEq, Repr

def csafS3Text : StatutoryText :=
  { act := "Compulsory Service in the Armed Forces Ordinance, 1971 (Ordinance No. XXXI of 1971)"
    citation := "Section 3"
    pdfFile := csafPdf
    pdfPage := 3
    verbatim := "3. Liability to be called up, etc.-(1) Every person to whom this Ordinance applies shall be liable to be called up for service under this Ordinance if he is not over the age of sixty years. (2) Persons so called up shall be liable to serve with any of the Armed Forces for so long as their services are required: Provided that, in the case of a medical practitioner, such liability shall cease after he has served with the Armed Forces for a period of two years." }

/-- **ss. 1(2), 3(1):** liable to be called up only if the Ordinance applies to the person
(`isEssentialPersonOrExServiceman = true` under s. 1(2)), not excluded under s. 1(2)(a)–(b),
and not over sixty (age in months, exact-age reading `≤ 720`). -/
def csafLiable (isEssentialPersonOrExServiceman : Bool) (exclusion : CsafExclusion)
    (ageMonths : Nat) : Bool :=
  isEssentialPersonOrExServiceman &&
    (match exclusion with | .none => true | _ => false) &&
    decide (ageMonths ≤ years 60)

/-- **s. 1(2):** a person who is neither an essential person nor an ex-serviceman is outside
the Ordinance and never liable to be called up, regardless of age. -/
theorem csaf_non_essential_civilian_not_liable (e : CsafExclusion) (ageMonths : Nat) :
    csafLiable false e ageMonths = false := rfl

theorem csaf_age_sixty_boundary :
    csafLiable true .none 720 = true ∧ csafLiable true .none 721 = false ∧
      csafLiable true .soleSurvivingChildOfFallen 300 = false ∧
      csafLiable false .none 360 = false := by decide +kernel

/-- **s. 3(2) proviso:** a medical practitioner's liability to serve ceases after `two years`. -/
def csafStillLiableToServe (medicalPractitioner : Bool) (monthsServed : Nat) : Bool :=
  !medicalPractitioner || decide (monthsServed < years 2)

theorem csaf_medical_two_year_cap :
    csafStillLiableToServe true 23 = true ∧ csafStillLiableToServe true 24 = false ∧
      csafStillLiableToServe false 240 = true := by decide +kernel

def csafS4Text : StatutoryText :=
  { act := "Compulsory Service in the Armed Forces Ordinance, 1971 (Ordinance No. XXXI of 1971)"
    citation := "Section 4(3)"
    pdfFile := csafPdf
    pdfPage := 4
    verbatim := "(3) The issue of a notice or direction under this section shall not mean that the person called up has been accepted for service." }

/-- **s. 4(3):** a call-up notice is not acceptance for service. -/
def csafAcceptedByNotice (_noticeIssued : Bool) : Bool := false

theorem csaf_notice_not_acceptance : csafAcceptedByNotice true = false := rfl

def csafS8Text : StatutoryText :=
  { act := "Compulsory Service in the Armed Forces Ordinance, 1971 (Ordinance No. XXXI of 1971)"
    citation := "Section 8"
    pdfFile := csafPdf
    pdfPage := 5
    verbatim := "8. Procedure for seeking exemption.-(1) If a person to whom a notice or direction under subsection (1) of section 4 has been issued seeks exemption from service under this Act, he shall first report to the Interview Board or, as the case may be, Inducting Authority, at the time, date and place specified in the call up notice or direction and then submit a written representation to the Chairman, Interview Board, or, as the case may be, Inducting Authority, whose decision shall be final. (2) An ex-serviceman desirous of seeking exemption from service under this Act may make a representation to the Service Headquarters concerned, whose decision shall be final." }

/-- **s. 8(1):** an essential person seeking exemption must **first report** and then make a
written representation; the decision is final. -/
def csafExemptionRepresentationReceivable (reportedFirst writtenRepresentation : Bool) : Bool :=
  reportedFirst && writtenRepresentation

theorem csaf_must_report_before_exemption (w : Bool) :
    csafExemptionRepresentationReceivable false w = false := rfl

def csafS9Text : StatutoryText :=
  { act := "Compulsory Service in the Armed Forces Ordinance, 1971 (Ordinance No. XXXI of 1971)"
    citation := "Section 9(1) and proviso"
    pdfFile := csafPdf
    pdfPage := 5
    verbatim := "9. Reinstatement of persons released under the orders of the Board.-(1) Subject to the other provisions of this section, every employer- (a) by whom a person was released in pursuance of a notice served on such employer under sub-section (4) of section 4 for joining service under this Act, or (b) whose employment was left by a person in pursuance of a direction under the said section for joining such service, whether upon a formal release from such employment or otherwise, shall, on the termination of such service, reinstate such person in the employment or the assignment from which he was released or which he left and, if such reinstatement is less favourable to such person than that to which he would, in the ordinary course, have been entitled, give him such employment or assignment as is not less favourable: Provided that the employer shall not be required to so reinstate or employ any person if such person does not apply or report to him for the purpose within three months of his release from service under this Act." }

/-- **s. 9(1) proviso:** report to the employer within `three months` of release from service. -/
def csafReinstatementOwed (releaseMonth reportMonth : Nat) : Bool := withinMonths 3 releaseMonth reportMonth

theorem csaf_report_before_release_invalid (r m : Nat) (h : m < r) :
    csafReinstatementOwed r m = false := withinMonths_not_before_trigger 3 r m h

def csafS9_2Text : StatutoryText :=
  { act := "Compulsory Service in the Armed Forces Ordinance, 1971 (Ordinance No. XXXI of 1971)"
    citation := "Section 9(2)-(4)"
    pdfFile := csafPdf
    pdfPage := 6
    verbatim := "(2) Where, for any reason, reinstatement or employment under sub-section (1) is not practicable, the employer shall, within seven days from the date on which the person to be reinstated or employed applies or reports himself for reinstatement or employment, make an application to the Manpower Tribunal concerned or an authority empowered by the Federal Government for exemption from the provisions of sub-section (1) and send a copy thereof to such person. (3) Upon an application from the employer under sub-section (2), the Manpower Tribunal or, as the case may be, the authority empowered under the said sub-section shall, after such enquiry and hearing as it considers necessary, make an order- (a) exempting the employer from the provisions of sub-section (1), in which case the employer shall be required to pay to such person within three months of the order a compensation of a sum not less than six months’ nor more than twelve months’ remuneration calculated at the rate he was entitled to when he was released by the employer and such sum, in the case of failure to make payment, shall be recoverable as arrear of land revenue; or (b) requiring the employer to reinstate or give employment to such person in terms of sub-section (1), or on such terms and conditions as it may specify in the order. (4) If any employer- (a) without seeking exemption under sub-section (2) fails to comply with the provisions of sub-section (1), or (b) having applied for exemption under sub-section (2) fails to comply with an order under clause (b) of sub-section (3), he shall, without prejudice to any penalty to which he may be liable under section 10, be also liable, if the court convicting him so directs, to pay as compensation a sum not exceeding twelve months’ remuneration of the person concerned in addition to the compensation provided under clause (a) of sub-section (3)." }

/-- **s. 9(3)(a):** Tribunal / authority compensation between six and twelve months'
remuneration, payable within three months of the order. -/
def csafTribunalCompensationLawful (monthlyRemuneration amount : Nat) : Bool :=
  decide (6 * monthlyRemuneration ≤ amount) && decide (amount ≤ 12 * monthlyRemuneration)

def csafCompensationPaidInTime (orderMonth paymentMonth : Nat) : Bool := withinMonths 3 orderMonth paymentMonth

/-- **s. 9(4):** court-ordered compensation `≤ twelve months'` remuneration, in addition. -/
def csafCourtCompensationLawful (monthlyRemuneration amount : Nat) : Bool :=
  decide (amount ≤ 12 * monthlyRemuneration)

/-- **Divergence:** thirteen months' remuneration is lawful Tribunal compensation under the Control
of Employment Ordinance (floor only) but exceeds the Compulsory Service ceiling. -/
theorem csaf_vs_coe_compensation_ceiling :
    csafTribunalCompensationLawful 1000 13000 = false ∧
      coeTribunalCompensationLawful 1000 13000 = true ∧
      csafTribunalCompensationLawful 1000 6000 = true ∧
      csafTribunalCompensationLawful 1000 5999 = false := by decide +kernel

/-- The two Ordinances share the s. 7(1) / s. 9(1) three-month reporting clock. -/
theorem csaf_coe_same_reporting_clock (r m : Nat) :
    csafReinstatementOwed r m = coeReinstatementOwed r m := rfl

def csafS9AText : StatutoryText :=
  { act := "Compulsory Service in the Armed Forces Ordinance, 1971 (Ordinance No. XXXI of 1971)"
    citation := "Section 9A"
    pdfFile := csafPdf
    pdfPage := 6
    verbatim := "9A. Concessions to medical practitioner released from service with the Armed Forces.-Notwithstanding anything contained in any other law for the time being in force, a medical practitioner or other essential person who, following his release from service with the Armed Forces after having rendered satisfactory service under this Ordinance for a period of not less than two years, enters employment of the Federal Government or a Provincial Government,or an organization controlled by the Federal Government or a Provincial Government or any statutory or local body shall be entitled to count towards his seniority in such employment the period of service rendered by him under this Ordinance and to his pay in such employment being fixed after giving him credit for the service so rendered." }

/-- **s. 9A:** seniority and pay credit after `≥ two years` of satisfactory service. -/
def csafSeniorityCredit (monthsSatisfactoryService : Nat) : Bool := decide (years 2 ≤ monthsSatisfactoryService)

theorem csaf_seniority_credit_boundary :
    csafSeniorityCredit 23 = false ∧ csafSeniorityCredit 24 = true := by decide +kernel

def csafS10Text : StatutoryText :=
  { act := "Compulsory Service in the Armed Forces Ordinance, 1971 (Ordinance No. XXXI of 1971)"
    citation := "Section 10(1)"
    pdfFile := csafPdf
    pdfPage := 7
    verbatim := "10. Penalty and procedure.-(1) Any person who commits any of the following offences, | (b) fails to report in response to a call up notice or direction issued under section 4; | shall, on conviction by a court, be punishable with rigorous imprisonment for a term which may extend to seven years, or with fine which may extend to ten thousand rupees, or with both." }

/-- **s. 10(1):** rigorous imprisonment `≤ 7` years, or fine `≤ Rs. 10,000`, or both. -/
def csafS10Penalty : Penalty :=
  { maxMonths := years 7, imprisonmentKind := .rigorous, fineCap := some 10000, mode := .orBoth }

theorem csaf_s10_bounds :
    csafS10Penalty.imprisonmentLawful 84 = true ∧ csafS10Penalty.imprisonmentLawful 85 = false ∧
      csafS10Penalty.fineWithinCap 10000 = true ∧ csafS10Penalty.fineWithinCap 10001 = false ∧
      csafS10Penalty.imprisonmentKind = .rigorous := by decide +kernel

def csafS10_2Text : StatutoryText :=
  { act := "Compulsory Service in the Armed Forces Ordinance, 1971 (Ordinance No. XXXI of 1971)"
    citation := "Section 10(2)"
    pdfFile := csafPdf
    pdfPage := 8
    verbatim := "(2) No court inferior to that of a Magistrate of the first class invested with power under section 30 of the Code of Criminal Procedure, 1898 (Act V of 1898) shall try an offence under this Ordinance." }


/-! ## 9. Pakistan National Service Ordinance, 1970 (Ordinance No. XXII of 1970)

Verification notes against the official PDF (`Date: 11-11-2024`):
- **s. 3(1):** every **male** citizen who `"has attained the age of eighteen years and has not
  attained the age of twenty years"` **and** is at least a matriculate; s. 3(4) exclusions.
- **s. 3(2)–(3):** offer oneself `"not later than one month"` from attaining `18` / becoming a
  matriculate. **s. 4(2):** a deferment extends the call-up age by the deferred period.
- **s. 5(4):** national service `"for a period of one year"`; **s. 6, 8(3):** Reserve liability
  until age `thirty-five`; **s. 7(1):** training `"not ... less than fifteen days or more than
  thirty days"`.
- **s. 14:** `≤ 3` years, `≤ Rs. 15,000`, or both; s. 14(2) perpetual ineligibility for public
  office; s. 14(3) prosecution only on an officer's written report. **s. 16:** face-of-Ordinance
  statutory ouster of all courts including the High Court and the Supreme Court — modelled with
  explicit caveat/overlay for 1973 Constitution Arts. 184(3), 185, 199 and *mala fide* /
  *coram non judice* / without-jurisdiction review. Ages are in months. -/

def nsoS3_1Text : StatutoryText :=
  { act := "Pakistan National Service Ordinance, 1970 (Ordinance No. XXII of 1970)"
    citation := "Section 3(1)-(3)"
    pdfFile := nsoPdf
    pdfPage := 3
    verbatim := "(1) Subject to the provisions of this Ordinance, every male citizen of Pakistan who has attained the age of eighteen years and has not attained the age of twenty years and possesses educational qualifications not below that of a matriculate shall be liable to render national service. | (3) Every male citizen of Pakistan who, at any time after the commencement of this Ordinance,___ (a) being a matriculate, attains the age of eighteen years, or (b) having attained the age of eighteen years, becomes a matriculate, Shall, not later than one month from the date on which he attains the age of eighteen years or, as the case may be, becomes a matriculate, offer himself for national service in such manner and to such authority as may be prescribed." }

def nsoS3_4Text : StatutoryText :=
  { act := "Pakistan National Service Ordinance, 1970 (Ordinance No. XXII of 1970)"
    citation := "Section 3(4)"
    pdfFile := nsoPdf
    pdfPage := 3
    verbatim := "(4) Nothing in sub-section (1), sub-section (2) or sub-section (3) shall apply to persons___ (a) who are members of any of the Defence Services or civilian armed forces of, or any police force in, Pakistan or are employed in any of the ordinance factories in Pakistan; or (b) who, being engaged in any essential service or being students of any medical, engineering or veterinary institution, are declared by the Federal Government, by notification in the official Gazette, to be exempt from the liability to render national service." }

/-- **ss. 3(1), 3(4), 4(2):** liability to render national service. -/
def nsoLiable (male matriculate excluded : Bool) (ageMonths deferralMonths : Nat) : Bool :=
  decide (years 18 ≤ ageMonths) && decide (ageMonths < years 20 + deferralMonths) &&
    male && matriculate && !excluded

theorem nso_age_band :
    nsoLiable true true false 215 0 = false ∧ nsoLiable true true false 216 0 = true ∧
      nsoLiable true true false 239 0 = true ∧ nsoLiable true true false 240 0 = false := by
  decide +kernel

theorem nso_under_eighteen_never_liable (m x e : Bool) (a d : Nat) (h : a < 216) :
    nsoLiable m x e a d = false := by
  change (decide (years 18 ≤ a) && decide (a < years 20 + d) && m && x && !e) = false
  rw [decide_eq_false (Nat.not_le_of_gt h : ¬ years 18 ≤ a)]
  rfl

theorem nso_women_not_liable (x e : Bool) (a d : Nat) : nsoLiable false x e a d = false := by
  change (decide (years 18 ≤ a) && decide (a < years 20 + d) && false && x && !e) = false
  cases decide (years 18 ≤ a) <;> cases decide (a < years 20 + d) <;> rfl

/-- **s. 4(2):** a deferment extends the call-up age by exactly the deferred period. -/
theorem nso_deferment_extends_age :
    nsoLiable true true false 250 0 = false ∧ nsoLiable true true false 250 12 = true := by
  decide +kernel

/-- **s. 3(2)–(3):** offer oneself not later than one month after the trigger. -/
def nsoOfferTimely (triggerMonth offerMonth : Nat) : Bool := withinMonths 1 triggerMonth offerMonth

theorem nso_offer_month_two_late (t : Nat) : nsoOfferTimely t (t + 1 + 1) = false :=
  withinMonths_month_after 1 t

def nsoS4Text : StatutoryText :=
  { act := "Pakistan National Service Ordinance, 1970 (Ordinance No. XXII of 1970)"
    citation := "Sections 4(2), 5(4) and 6"
    pdfFile := nsoPdf
    pdfPage := 4
    verbatim := "(2) Where the liability of any person to render national service has been deferred for any period under sub-section (1), the age up to which he is liable to be called up for such service shall be deemed to be extended by that period. | (4) A person who has reported under sub-section (3) shall, subject to the provisions of this Ordinance and the rules made thereunder, render national service for a period of one year in the Pakistan Army, the Pakistan Navy or, as the case may be, the Pakistan Air Force in which he shall be enrolled for that period. | 6. National Service Reserve. A person who has completed national service shall be placed on the National Service Reserve created for the purposes of this Ordinance and shall, until he has attained the age of thirty-five years, be liable to be called up___ (a) for refresher training every year; and (b) for service from time to time in the Defence Service in which he rendered national service." }

/-- **s. 5(4):** national service lasts one year; **ss. 6, 8(3):** Reserve liability to age `35`. -/
def nsoServiceMonths : Nat := years 1

def nsoReserveLiable (ageMonths : Nat) : Bool := decide (ageMonths < years 35)

theorem nso_service_and_reserve :
    nsoServiceMonths = 12 ∧ nsoReserveLiable 419 = true ∧ nsoReserveLiable 420 = false := by
  decide +kernel

def nsoS7Text : StatutoryText :=
  { act := "Pakistan National Service Ordinance, 1970 (Ordinance No. XXII of 1970)"
    citation := "Sections 7(1) and 8(3)"
    pdfFile := nsoPdf
    pdfPage := 5
    verbatim := "notice and shall receive in the Defence Service in which he rendered national service the prescribed training for the prescribed period which shall not be less than fifteen days or more than thirty days. | (3) A person enrolled in a Defence Service under sub-section (2) shall, unless he is earlier discharged or released, serve in that Service until he has attained the age of thirty-five years: Provided that nothing in this sub-section shall be deemed___ (a) to prevent the retention in the Defence Service with his consent of any such person after he has attained the age of thirty-five years; or (b) to terminate the liability under section 6 of any such person who is discharged or released before he has attained the age of thirty-five years to be called up for refresher training every year or for service in a Defence Service." }

/-- **s. 7(1):** a prescribed refresher-training period must lie in `15..30` days. -/
def nsoTrainingPeriodLawful (days : Nat) : Bool := decide (15 ≤ days) && decide (days ≤ 30)

theorem nso_training_band :
    nsoTrainingPeriodLawful 14 = false ∧ nsoTrainingPeriodLawful 15 = true ∧
      nsoTrainingPeriodLawful 30 = true ∧ nsoTrainingPeriodLawful 31 = false := by decide +kernel

def nsoS10Text : StatutoryText :=
  { act := "Pakistan National Service Ordinance, 1970 (Ordinance No. XXII of 1970)"
    citation := "Sections 10-13"
    pdfFile := nsoPdf
    pdfPage := 6
    verbatim := "10. Permission to leave Pakistan necessary. A person for the time being in Pakistan who is liable to render national service and does not hold a certificate granted under section 9 shall not leave Pakistan without the permission in writing of such officer or authority as the Federal Government may, by notification in the official Gazette, authorise in this behalf. | 11. Extension of age limit. Where any maximum qualifying age has been fixed for regulating the eligibility of persons for admission to a competitive examination held for appointment to any service or post or any academic or professional institution or for appointment to any service or post, a person who has rendered national service shall, for the purpose of such eligibility be entitled, notwithstanding anything contained in any other law for the time being in force or in any rule, order or other instrument, to the period actually spent by him in national service being deducted from his age. | 12. Employers not to employ certain persons. No employer shall employ a person who is liable to render national service unless such person holds a certificate granted under section 9. | 13. Obligations of employers of persons in the Reserve. The employer of any person for the time being on the National Service Reserve who is called up for refresher training under section 7 shall, for all purpose, treat the period spent by such person in such training as period spent in the performance of duties in the service of the employer and shall not___ (i) terminate the services of such person while he is under going such training or on the ground that he is liable to be or has been called up for such training; or (ii) make any deduction from the emoluments to which such person is entitled while on duty." }

/-- **s. 11:** for a maximum-age eligibility rule, the time actually spent in national service is
deducted from the candidate's age. -/
def nsoAgeEligible (maxAgeMonths actualAgeMonths nationalServiceMonths : Nat) : Bool :=
  decide (actualAgeMonths - nationalServiceMonths ≤ maxAgeMonths)

theorem nso_service_offsets_age_limit (maxAge : Nat) :
    nsoAgeEligible maxAge (maxAge + 12) 12 = true := by
  change decide (maxAge + 12 - 12 ≤ maxAge) = true
  rw [z_add_sub_cancel]
  exact decide_eq_true (Nat.le_refl maxAge)

/-- **ss. 10, 12:** a liable person without a s. 9 certificate may neither leave Pakistan without
written permission nor be employed. -/
def nsoMayBeEmployed (liable holdsCertificate : Bool) : Bool := !liable || holdsCertificate

def nsoMayLeavePakistan (liable holdsCertificate writtenPermission : Bool) : Bool :=
  !liable || holdsCertificate || writtenPermission

theorem nso_uncertified_liable_person :
    nsoMayBeEmployed true false = false ∧ nsoMayLeavePakistan true false false = false ∧
      nsoMayLeavePakistan true false true = true := ⟨rfl, rfl, rfl⟩

def nsoS14Text : StatutoryText :=
  { act := "Pakistan National Service Ordinance, 1970 (Ordinance No. XXII of 1970)"
    citation := "Section 14(1)"
    pdfFile := nsoPdf
    pdfPage := 6
    verbatim := "14. Penalty. __ (1) A person shall be punishable with imprisonment for a term which may extend to three years, or with fine which may extend to fifteen thousand rupees, or with both, if he" }

/-- **s. 14(1):** `≤ 3` years, `≤ Rs. 15,000`, or both. -/
def nsoS14Penalty : Penalty := { maxMonths := years 3, fineCap := some 15000, mode := .orBoth }

theorem nso_s14_bounds :
    nsoS14Penalty.imprisonmentLawful 36 = true ∧ nsoS14Penalty.imprisonmentLawful 37 = false ∧
      nsoS14Penalty.fineWithinCap 15000 = true ∧ nsoS14Penalty.fineWithinCap 15001 = false := by
  decide +kernel

def nsoS14_2Text : StatutoryText :=
  { act := "Pakistan National Service Ordinance, 1970 (Ordinance No. XXII of 1970)"
    citation := "Section 14(2)-(3)"
    pdfFile := nsoPdf
    pdfPage := 7
    verbatim := "(2) A person who is convicted of an offence under sub-section (1) shall not be eligible to hold any office in the service of Pakistan or any appointment in any establishment. (3) No prosecution for an offence under sub-section (1) shall be instituted except upon a report in writing of the facts constituting such offence made by an officer prescribed in this behalf." }

/-- **s. 14(2)–(3):** a convict is ineligible for any office in the service of Pakistan; no
prosecution without a prescribed officer's written report. -/
def nsoEligibleForPublicOffice (convictedUnderS14 : Bool) : Bool := !convictedUnderS14

def nsoProsecutionInstitutable (writtenReportByPrescribedOfficer : Bool) : Bool :=
  writtenReportByPrescribedOfficer

theorem nso_conviction_disqualifies : nsoEligibleForPublicOffice true = false := rfl

theorem nso_no_prosecution_without_report : nsoProsecutionInstitutable false = false := rfl

def nsoS16Text : StatutoryText :=
  { act := "Pakistan National Service Ordinance, 1970 (Ordinance No. XXII of 1970)"
    citation := "Section 16"
    pdfFile := nsoPdf
    pdfPage := 8
    verbatim := "16. Jurisdiction of courts barred. No order made or proceedings taken under this Ordinance shall be called in question in any court including a High Court and the Supreme Court." }

/-- **s. 16 (face-of-Ordinance statutory ouster only):** on the text of the 1970 Ordinance alone,
no order made or proceeding taken under it may be called in question in any court (expressly
naming a High Court and the Supreme Court). This models **only** the face-of-Ordinance statutory
bar; it is subject to the overriding constitutional jurisdiction of the 1973 Constitution
(Arts. 184(3), 185, 199) and settled doctrine that ouster clauses do not shield acts that are
*mala fide*, *coram non judice*, or without jurisdiction (see `nsoOrderQuestionableInCourt`). -/
def nsoOrderQuestionableOnFaceOfOrdinance : Bool := false

/-- **s. 16 with constitutional & jurisdictional-defect overlay:** barred on the face of the
1970 Ordinance for an ordinary intra-vires bona fide challenge, but reviewable where
constitutional jurisdiction (1973 Constitution Arts. 184(3), 185, 199) is invoked or the
impugned order is *mala fide*, *coram non judice*, or without jurisdiction. -/
def nsoOrderQuestionableInCourt (ctx : OusterReviewContext) : Bool :=
  ctx.constitutionalJurisdiction || ctx.malaFideOrCoramNonJudiceOrWithoutJurisdiction

/-- On the face of NSO s. 16 alone, an intra-vires bona fide order is barred from ordinary court
challenge. -/
theorem nso_ouster_face_of_ordinance :
    nsoOrderQuestionableOnFaceOfOrdinance = false ∧
      nsoOrderQuestionableInCourt ⟨false, false⟩ = false := ⟨rfl, rfl⟩

/-- A pre-1973 Ordinance ouster yields to 1973 Constitution Arts. 184(3), 185, 199 jurisdiction
and does not shield orders that are *mala fide*, *coram non judice*, or without jurisdiction. -/
theorem nso_ouster_yields_to_constitution_and_jurisdictional_defect :
    nsoOrderQuestionableInCourt ⟨true, false⟩ = true ∧
      nsoOrderQuestionableInCourt ⟨false, true⟩ = true ∧
      nsoOrderQuestionableInCourt ⟨true, true⟩ = true := ⟨rfl, rfl, rfl⟩


/-! ## 10. Civil Defence Act, 1952 (Act No. XXXI of 1952)

Verification notes against the official PDF:
- **s. 2(3)(b):** rules may punish contravention, attempt or abetment with imprisonment `"which may
  extend to five years, or with fine which may extend to five thousand rupees or with both"`.
  (s. 2 has a sub-section (2) and (3) but its first paragraph is unnumbered.)
- **s. 1A(1)** (1994) extends "civil defence" to `"remedial measures during calamity or disaster
  in peace time"`.
- **s. 4(1):** face-of-Act statutory ouster clause, modelled with explicit caveat/overlay for
  1973 Constitution Arts. 184(3), 185, 199 and *mala fide* / *coram non judice* / without-
  jurisdiction review.
- **s. 6(1)(e) proviso:** for requisitioned property later acquired, market value is taken **at
  the date of requisition, not of acquisition**. **s. 6(1)(f):** appeal to the High Court except
  where the award does not exceed a rule-prescribed amount.
- **Printing anomalies:** p. 2 footnote 6 prints `"Civil Denfence"`; s. 3 reads `"as title as
  may be consonant"`; s. 5(1) `"shall tie"`. -/

def cdS1AText : StatutoryText :=
  { act := "Civil Defence Act, 1952 (Act No. XXXI of 1952)"
    citation := "Section 1A(1)"
    pdfFile := cdPdf
    pdfPage := 2
    verbatim := "(1) civil defence includes any measures not amounting to actual combat, for affording defence against any form of hostile attack by a foreign power or for depriving any form of hostile attack by a foreign power of its effect, whether such measures are taken before, during or after the time of the attack and includes remedial measures during calamity or disaster in peace time." }

/-- **s. 1A(1):** does a measure count as "civil defence"? -/
def cdIsCivilDefence (amountsToActualCombat againstForeignHostileAttack peaceTimeCalamityRemedy : Bool) :
    Bool :=
  !amountsToActualCombat && (againstForeignHostileAttack || peaceTimeCalamityRemedy)

theorem cd_peace_time_disaster_included : cdIsCivilDefence false false true = true := rfl

theorem cd_actual_combat_excluded (a p : Bool) : cdIsCivilDefence true a p = false := rfl

def cdS2Text : StatutoryText :=
  { act := "Civil Defence Act, 1952 (Act No. XXXI of 1952)"
    citation := "Section 2(3)(a)-(b); Sections 3 and 4"
    pdfFile := cdPdf
    pdfPage := 4
    verbatim := "(3) The rules made under sub-section (1) may further___ (a) provide for the arrest and trial of persons contravening any of the rules or any order issued thereunder ; (b) provide that any contravention of, or any attempt to contravene, and any abetment of, or attempt to abet, the contravention of any of the provisions of the rules, or any order issued under any such provision, shall be punishable with imprisonment for a term which may extend to five years, or with fine which may extend to five thousand rupees or with both | 3. Ordinary avocations of life to be interferred with as little as possible.__ An authority or a person acting in pursuance of this Act shall interfere with the ordinary avocations of life and the enjoyment of property as title as may be consonant with the purpose of ensuring the public safety and interest and the defence of Pakistan. | 4. Savings as to orders.__ (1) No order made in exercise of any power conferred by or under this Act shall be called in question in any Court." }

/-- **s. 2(3)(b):** the ceiling a rule may impose: `≤ 5` years, `≤ Rs. 5,000`, or both. -/
def cdRulePenaltyCeiling : Penalty := { maxMonths := years 5, fineCap := some 5000, mode := .orBoth }

/-- Does a rule's penalty stay within the s. 2(3)(b) ceiling? -/
def cdRulePenaltyWithinCeiling (p : Penalty) : Bool :=
  decide (p.maxMonths ≤ years 5) &&
    match p.fineCap with
    | none => false
    | some c => decide (c ≤ 5000)

theorem cd_rule_penalty_ceiling :
    cdRulePenaltyWithinCeiling cdRulePenaltyCeiling = true ∧
      cdRulePenaltyWithinCeiling { maxMonths := 61, fineCap := some 5000, mode := .orBoth } = false ∧
      cdRulePenaltyWithinCeiling { maxMonths := 60, fineCap := some 5001, mode := .orBoth } = false ∧
      cdRulePenaltyWithinCeiling { maxMonths := 60, fineCap := none, mode := .orBoth } = false := by
  decide +kernel

/-- **s. 4(1) (face-of-Act statutory ouster only):** on the text of the 1952 Act alone, no order
made in exercise of any power conferred by or under the Act may be called in question in any
Court. This models **only** the face-of-Act statutory bar; it is subject to the overriding
constitutional jurisdiction of the 1973 Constitution (Arts. 184(3), 185, 199) and settled
doctrine that ouster clauses do not shield acts that are *mala fide*, *coram non judice*, or
without jurisdiction (see `cdOrderQuestionable`). -/
def cdOrderQuestionableOnFaceOfAct : Bool := false

/-- **s. 4(1) with constitutional & jurisdictional-defect overlay:** barred on the face of the
1952 Act for an ordinary intra-vires bona fide challenge, but reviewable where constitutional
jurisdiction (1973 Constitution Arts. 184(3), 185, 199) is invoked or the impugned order is
*mala fide*, *coram non judice*, or without jurisdiction. -/
def cdOrderQuestionable (ctx : OusterReviewContext) : Bool :=
  ctx.constitutionalJurisdiction || ctx.malaFideOrCoramNonJudiceOrWithoutJurisdiction

/-- On the face of Civil Defence Act s. 4(1) alone, an intra-vires bona fide order is barred
from ordinary court challenge. -/
theorem cd_ouster_face_of_act :
    cdOrderQuestionableOnFaceOfAct = false ∧
      cdOrderQuestionable ⟨false, false⟩ = false := ⟨rfl, rfl⟩

/-- A pre-1973 Act ouster yields to 1973 Constitution Arts. 184(3), 185, 199 jurisdiction and
does not shield orders that are *mala fide*, *coram non judice*, or without jurisdiction. -/
theorem cd_ouster_yields_to_constitution_and_jurisdictional_defect :
    cdOrderQuestionable ⟨true, false⟩ = true ∧
      cdOrderQuestionable ⟨false, true⟩ = true ∧
      cdOrderQuestionable ⟨true, true⟩ = true := ⟨rfl, rfl, rfl⟩

def cdS6Text : StatutoryText :=
  { act := "Civil Defence Act, 1952 (Act No. XXXI of 1952)"
    citation := "Section 6(1)(a)-(b), (e) and proviso"
    pdfFile := cdPdf
    pdfPage := 5
    verbatim := "6. Compensation to be paid in accordance with certain principles for compulsory acquisition of immovable property, etc.__ (1) Where under Section 7 by or under any rule made under this Act any action is taken of the nature described in Article 24 of the Constitution there shall be paid compensation, the amount of which shall be determined in the manner, and in accordance with the principles, hereinafter set out, that is to say:___ (a) Where the amount of compensation can be fixed by agreement, it shall be paid in accordance with such agreement. (b) Where no such agreement can be reached, the Federal Government shall appoint as arbitrator a person qualified | Provided that where any property requisitioned under any rule made under this Act, is subsequently acquired under Section 7 or any such rule, the arbitrator in any proceedings in connection with such acquisition shall, for the purposes of the provisions of the said Section 23, take into consideration the marketvalue of" }

def cdS6fText : StatutoryText :=
  { act := "Civil Defence Act, 1952 (Act No. XXXI of 1952)"
    citation := "Section 6(1)(e) proviso (contd.), (f); Section 7(1)"
    pdfFile := cdPdf
    pdfPage := 6
    verbatim := "the property at the date of its requisition as aforesaid and not at the date of its subsequent acquisition. | (f) An appeal shall lie to the High Court against any award of an arbitrator except in cases where the amount awarded does not exceed an amount prescribed in this behalf by rule made by the Federal Government. | 7. Power to acquire requisitioned property.__ (1) Without prejudice to any power to acquire property conferred by any rule made under this Act, any immovable property which has been requisitioned under any rule so made may in the manner provided by any such rules for the acquisition of property, be acquired in the circumstances and by the Government hereinafter specified, namely.__ (a) where any works have, during the period of requisition, been constructed on, in or over the property wholly or partly at the expense of any Government, by that Government if it decides that the value of, or the right to use, such works shall, by means of the acquisition of the property, be preserved or secured for the purposes of any Government ; or (b) where the cost to any Government of restoring the property to its condition at the time of its requisition as aforesaid would, in the determination of that Government, be excessive having regard to the value of the property at that time, by that Government ; and at the beginning of the day on which notice of such acquisition is served or published under the aforesaid rules, the immovable property shall vest in the acquiring Government free from any mortgage, pledge, lien or similar encumbrance, and the period of the requisition thereof shall end." }

/-- **s. 6(1)(a)–(b):** compensation by agreement; failing agreement, by an arbitrator qualified
for appointment as a High Court Judge. -/
inductive CdCompensationRoute where
  | agreement
  | arbitrator
  deriving DecidableEq, Repr

def cdCompensationRoute (agreementReached : Bool) : CdCompensationRoute :=
  if agreementReached then .agreement else .arbitrator

/-- **s. 6(1)(e) proviso:** valuation day for compensation. -/
def cdValuationDay (previouslyRequisitioned : Bool) (requisitionDay acquisitionDay : Nat) : Nat :=
  if previouslyRequisitioned then requisitionDay else acquisitionDay

theorem cd_requisitioned_property_valued_at_requisition (r a : Nat) :
    cdValuationDay true r a = r := rfl

theorem cd_no_agreement_goes_to_arbitrator : cdCompensationRoute false = .arbitrator := rfl

/-- **s. 6(1)(f):** an appeal lies to the High Court unless the award does not exceed the amount
prescribed by rule (`none`: no amount prescribed). -/
def cdAppealLies (award : Nat) (prescribedNoAppealMax : Option Nat) : Bool :=
  match prescribedNoAppealMax with
  | none => true
  | some m => decide (m < award)

theorem cd_appeal_threshold :
    cdAppealLies 1000 (some 1000) = false ∧ cdAppealLies 1001 (some 1000) = true ∧
      cdAppealLies 1 none = true := by decide +kernel

/-- **s. 7(1):** requisitioned immovable property may be acquired if (a) works were built at
Government expense and that Government decides to preserve them, or (b) restoration cost would
be excessive in that Government's determination. -/
def cdMayAcquire (worksAtGovernmentExpense decidedToPreserve restorationExcessive : Bool) : Bool :=
  (worksAtGovernmentExpense && decidedToPreserve) || restorationExcessive

theorem cd_works_alone_insufficient : cdMayAcquire true false false = false := rfl

def cdS8Text : StatutoryText :=
  { act := "Civil Defence Act, 1952 (Act No. XXXI of 1952)"
    citation := "Section 8(2)"
    pdfFile := cdPdf
    pdfPage := 7
    verbatim := "(2) The delivery of possession of the property to the person specified in an order under subsection (1) shall be a full discharge of the Government from all liabilities in respect of the property, but shall not prejudice any rights in respect of the property which any other person may be entitled by due process of law to enforce against the person to whom possession of the property is given." }

/-- **s. 8(2):** delivery of possession to the specified person fully discharges the Government. -/
def cdGovernmentDischarged (possessionDeliveredToSpecifiedPerson : Bool) : Bool :=
  possessionDeliveredToSpecifiedPerson

theorem cd_delivery_discharges : cdGovernmentDischarged true = true := rfl


/-! ## 11. Regulation of Mines and Oil-fields and Mineral Development (Government Control) Act, 1948
(Act No. XXIV of 1948)

Verification notes against the official PDF:
- **Title:** the printed short title (s. 1(1)) reads **`Government Control`** — substituted for
  `Federal Control` by A.O., 1964. The PDF prints no constitutional-amendment provision.
- **s. 3(b):** rules may punish breach with imprisonment `≤ three years`, `"or with fine, or with
  both"` — **no fine ceiling** (PPC s. 63 governs via General Clauses Act, 1897, s. 25).
- **s. 6:** "appropriate Government" = **Federal** for nuclear-substance mines, oil-fields and gas
  fields; **Provincial** for other mines and mineral development.
- **Schedule:** para. 2 onshore royalty `twelve and half per cent` of well-head value and tax `forty
  per cent`; para. 11 `US $ 1,200` per annum per employee; para. 12 personal effects imported
  `within six months` of arrival, depreciation `ten per cent (10%) per annum`; para. 13
  `three years` income-tax holiday; para. 17 offshore concessions `five years` from `1st January,
  1998`. Rates are modelled exactly in thousandths / hundredths. -/

def mofS1Text : StatutoryText :=
  { act := "Regulation of Mines and Oil-fields and Mineral Development (Government Control) Act, 1948 (Act No. XXIV of 1948)"
    citation := "Section 1(1)-(2)"
    pdfFile := mofPdf
    pdfPage := 2
    verbatim := "This Act may be called the Regulation of Mines and Oil-fields and Mineral Development Government Control Act, 1948. (2) It extends to the whole of Pakistan." }

def mofS3Text : StatutoryText :=
  { act := "Regulation of Mines and Oil-fields and Mineral Development (Government Control) Act, 1948 (Act No. XXIV of 1948)"
    citation := "Section 3"
    pdfFile := mofPdf
    pdfPage := 3
    verbatim := "3. Penalties etc. Any rules made under section 2 may provide__ (a) that any powers and functions in relation to any of the matters referred to in that section may be exercised and performed, either generally or in specified cases, and in compliance with any general or special Instructions given by the Federal Government in that behalf, by an officer or authority specified in the rules; and (b) that the breach of any of them shall be punishable with imprisonment for a term which may extend to three years, or with fine, or with both." }

/-- **s. 3(b):** rule penalty — imprisonment `≤ 3` years, fine (no ceiling expressed), or both. -/
def mofRulePenalty : Penalty := { maxMonths := years 3, fineCap := none, mode := .orBoth }

theorem mof_rule_penalty_three_years :
    mofRulePenalty.imprisonmentLawful 36 = true ∧ mofRulePenalty.imprisonmentLawful 37 = false := by
  decide +kernel

/-- Any fine is within the (unexpressed) ceiling, but an excessive one is unlawful (PPC s. 63). -/
theorem mof_fine_governed_by_ppc63 (rupees : Nat) :
    mofRulePenalty.fineWithinCap rupees = true ∧ mofRulePenalty.fineLawful rupees false = false :=
  ⟨rfl, ppc63_excessive_fine_never_lawful mofRulePenalty rfl rupees⟩

def mofS3BText : StatutoryText :=
  { act := "Regulation of Mines and Oil-fields and Mineral Development (Government Control) Act, 1948 (Act No. XXIV of 1948)"
    citation := "Sections 3B(1) (contd.), 4, 5 and 6"
    pdfFile := mofPdf
    pdfPage := 4
    verbatim := "not being a company such as is referred to in sub-section (1) of section 3A, shall be entitled to the concessions specified in the Schedule in addition to any concessions for the time being admissible to it under any other law or the rules made under this Act. | 4. Effect of rules etc., inconsistent with other enactments. Any rule made under this Act, and any order made under any such rule, shall have effect notwithstanding anything inconsistent therewith contained in any enactment or in any instrument having effect by virtue of an enactment other than this Act. | 6. Definitions of appropriate Government. In this Act, “appropriate Government” means, in relation to mines of nuclear substances, oil-fields and gas fields, and development of such substances, mineral oil and gas, the Federal Government and, in relation to the other mines and mineral development, the Provincial Government." }

/-- **s. 6:** the appropriate Government. -/
inductive MineralSector where
  | nuclearSubstanceMine
  | oilField
  | gasField
  | otherMineOrMineral
  deriving DecidableEq, Repr

inductive Government where
  | federal
  | provincial
  deriving DecidableEq, Repr

def mofAppropriateGovernment : MineralSector → Government
  | .nuclearSubstanceMine => .federal
  | .oilField => .federal
  | .gasField => .federal
  | .otherMineOrMineral => .provincial

theorem mof_federal_and_provincial_spheres :
    mofAppropriateGovernment .oilField = .federal ∧
      mofAppropriateGovernment .otherMineOrMineral = .provincial := ⟨rfl, rfl⟩

/-- **s. 3B(1):** Schedule concessions go only to licensees / lessees **not** under a s. 3A
production sharing agreement. -/
def mofScheduleConcessionsAvailable (productionSharingAgreementCompany : Bool) : Bool :=
  !productionSharingAgreementCompany

theorem mof_psa_companies_excluded : mofScheduleConcessionsAvailable true = false := rfl

def mofSch2Text : StatutoryText :=
  { act := "Regulation of Mines and Oil-fields and Mineral Development (Government Control) Act, 1948 (Act No. XXIV of 1948)"
    citation := "Schedule, paragraph 2"
    pdfFile := mofPdf
    pdfPage := 4
    verbatim := "In case of onshore Pakistan, royalty shall be charged at a fixed rate of twelve and half per cent of well-head value and income tax on profits or gains derived from petroleum operations shall be at the rate of forty per cent of profits and gains as determined and assessed in accordance with the provisions of the Income Tax Ordinance, 1979 (XXXI of 1979), and rules contained in Part I of the Fifth Schedule to the said Ordinance." }

/-- **Schedule para. 2:** onshore royalty `12.5%` of well-head value (in thousandths) and income
tax `40%` of profits (in hundredths). -/
def mofOnshoreRoyaltyThousandths (wellHeadValue : Nat) : Nat := 125 * wellHeadValue

def mofPetroleumTaxHundredths (profits : Nat) : Nat := 40 * profits

/-- The royalty is exactly one-eighth of well-head value. -/
theorem mof_royalty_is_one_eighth (v : Nat) : mofOnshoreRoyaltyThousandths v * 8 = 1000 * v := by
  change 125 * v * 8 = 1000 * v
  rw [z_mul_assoc, Nat.mul_comm v 8, ← z_mul_assoc]

theorem mof_tax_on_100 : mofPetroleumTaxHundredths 100 = 4000 := rfl

def mofSch11Text : StatutoryText :=
  { act := "Regulation of Mines and Oil-fields and Mineral Development (Government Control) Act, 1948 (Act No. XXIV of 1948)"
    citation := "Schedule, paragraphs 11, 12 (second proviso) and 13"
    pdfFile := mofPdf
    pdfPage := 6
    verbatim := "11. Foreign nationals employed by the Operator, its contractors or sub-contractors or consultants shall be allowed to import commissary goods free of customs-duty, iqra surcharge, other surcharges and sales tax to the extent of one thousand two hundred United States Dollars (US $ 1,200) per annum per employee or such greater amount as may be notified, from time to time, subject to the condition that the said goods shall not be sold or disposed of in Pakistan and no foreign exchange from Pakistan shall be incurred. | Provided further that such personal and household effects were acquired or were inpossession of the employee or members of his family before his or their arrival in Pakistan and are imported within six months after arrival in Pakistan of the employee or member of the employee’s family, whichever is earlier, and all such effects may thereafter be exported by the individual who imported the same. Such personal and household effects shall, however, not be sold or disposed of or transferred in Pakistan, except with the prior permission of the Central Board of Revenue (CBR) and on payment of customs-duty and taxes at the rate and value operating on the date the goods were first imported into Pakistan less depreciation at the rate of ten per cent (10%) per annum or such higher rate as may be allowed by the Federal Government. | 13. Foreign nationals employed by a licensee or lessee or its contractor shall not be charged income-tax for a period of three years from the date of their arrival in Pakistan in accordance with, and subject to the provisions of, clauses (7) and (8) of the Second Schedule to the Ordinance as in force on the effective date of the agreement with the licensee or lessee." }

/-- **Schedule para. 11:** commissary imports up to `US $ 1,200` per annum per employee (or a
greater notified amount). -/
def mofCommissaryWithinLimit (usd : Nat) (notifiedLimit : Option Nat) : Bool :=
  decide (usd ≤ (notifiedLimit.getD 1200))

/-- **Schedule para. 12, second proviso:** personal effects imported within `six months` after
arrival (elapsed-month clock). **Para. 13:** no income tax for `three years` from the date of
arrival (calendar-date `ymd` clock, aligned via `withinCalendarYears 3` with OIC Art. 19(c)(4)
and Tea s. 24(2)). -/
def mofPersonalEffectsTimely (arrivalMonth importMonth : Nat) : Bool := withinMonths 6 arrivalMonth importMonth

def mofForeignNationalTaxFree (arrivalDate date : Nat) : Bool :=
  withinCalendarYears 3 arrivalDate date

theorem mof_schedule_clocks :
    mofCommissaryWithinLimit 1200 none = true ∧ mofCommissaryWithinLimit 1201 none = false ∧
      mofCommissaryWithinLimit 1500 (some 2000) = true ∧ mofPersonalEffectsTimely 0 7 = false ∧
      mofForeignNationalTaxFree (ymd 2024 1 15) (ymd 2027 1 15) = true ∧
      mofForeignNationalTaxFree (ymd 2024 1 15) (ymd 2027 1 16) = false := by
  decide +kernel

/-- **Uniform calendar-year clock alignment:** OIC Art. 19(c)(4) (`1` year), Tea s. 24(2)
(`12` months), and MOF Schedule para. 13 (`3` years) all use the same day-accurate
`withinCalendarYears` anniversary rule: for a `15 Jan 2024` start date, all three hold on
`10 Jan` and `15 Jan` of the terminal year and all three expire by `16 Jan` / `20 Jan`. -/
theorem calendar_year_clocks_consistent :
    oicFurnitureDutyFree false (ymd 2024 1 15) (ymd 2025 1 15) = true ∧
      oicFurnitureDutyFree false (ymd 2024 1 15) (ymd 2025 1 20) = false ∧
      teaCertificateValid (ymd 2024 1 15) (ymd 2025 1 10) = true ∧
      teaCertificateValid (ymd 2024 1 15) (ymd 2025 1 15) = true ∧
      teaCertificateValid (ymd 2024 1 15) (ymd 2025 1 20) = false ∧
      mofForeignNationalTaxFree (ymd 2024 1 15) (ymd 2027 1 10) = true ∧
      mofForeignNationalTaxFree (ymd 2024 1 15) (ymd 2027 1 15) = true ∧
      mofForeignNationalTaxFree (ymd 2024 1 15) (ymd 2027 1 20) = false := by
  decide +kernel

def mofSch17Text : StatutoryText :=
  { act := "Regulation of Mines and Oil-fields and Mineral Development (Government Control) Act, 1948 (Act No. XXIV of 1948)"
    citation := "Schedule, paragraph 17"
    pdfFile := mofPdf
    pdfPage := 7
    verbatim := "17. The above concessions in respect of Offshore Pakistan shall remain valid for a period of five years with effect from the 1st January, 1998." }

/-- **Schedule para. 17:** offshore concessions valid for five years from 1 January 1998. -/
def mofOffshoreConcessionsValid (date : Nat) : Bool :=
  decide (ymd 1998 1 1 ≤ date) && decide (date < ymd 2003 1 1)

theorem mof_offshore_window :
    mofOffshoreConcessionsValid (ymd 2002 12 31) = true ∧
      mofOffshoreConcessionsValid (ymd 2003 1 1) = false ∧
      mofOffshoreConcessionsValid (ymd 1997 12 31) = false := by decide +kernel


/-! ## 12. Claims for Maintenance (Recovery Abroad) Ordinance, 1959 (Ordinance No. L of 1959)

Verification notes against the official PDF (`RI - Date: 14-05-2024`):
- **Preamble:** Pakistan acceded on `the fourteenth day of July, 1959`; the Convention was open
  for **signature** only `until 31 December, 1956` (Art. 13(1)).
- **s. 2(b):** another State is a "Contracting Party" only once **notified** by the Federal
  Government in the Gazette.
- **Art. 7:** applies only if provision is made for letters of request in the laws of the two
  Contracting Parties concerned; **Art. 7(c):** reasons for non-execution after `four months`;
  **Art. 7(e):** refusal **only** for unestablished authenticity or sovereignty / safety.
- **Art. 9:** equal treatment with residents/nationals (9(1)); no security for costs **because
  of status as aliens or non-residents** (9(2)); no agency fees (9(3)).
- **Art. 14:** in force on the `thirtieth day` after the third deposit (or, for later States, after
  their own); **Art. 15(2):** denunciation effective `one year` after receipt, pending cases
  saved; **Art. 17(1):** objection within `ninety days` of communication (or by a State acceding
  thereafter, **at the time of its accession**) blocks entry into force between the two States.
- **Printing anomalies:** Art. 7 (p. 7) reads `"If provisions is made ... in the laws for the
  two"`; Art. 18 (p. 10) reads `"against other Contracting against other Contracting Parties"`;
  the Schedule ends at Art. 19. The Ordinance has no extent clause. -/

def mraPreambleText : StatutoryText :=
  { act := "Claims for Maintenance (Recovery Abroad) Ordinance, 1959 (Ordinance No. L of 1959)"
    citation := "Preamble; Section 2(b)"
    pdfFile := mraPdf
    pdfPage := 4
    verbatim := "AND WHEREAS Pakistan, being a Member of the United Nations, has, in pursuance of the aforesaid Article, acceded to the Convention on the fourteenth day of July, 1959; | (b) “Contracting Party” means Pakistan, and any other state whose instrument of ratification or accession is deposited under Article 13 and which is notified by the Federal Government in the official Gazette to be a contracting Party;" }

/-- **s. 2(b):** is a State a "Contracting Party" for the Ordinance? -/
def mraIsContractingParty (isPakistan instrumentDeposited gazetteNotified : Bool) : Bool :=
  isPakistan || (instrumentDeposited && gazetteNotified)

theorem mra_notification_required : mraIsContractingParty false true false = false := rfl

def mraPakistanAccession : Nat := ymd 1959 7 14

def mraSignatureDeadline : Nat := ymd 1956 12 31

/-- Pakistan acceded after the signature period closed (accession is open `"at any time"`). -/
theorem mra_pakistan_acceded_after_signature_closed : mraSignatureDeadline < mraPakistanAccession := by
  decide +kernel

def mraS4Text : StatutoryText :=
  { act := "Claims for Maintenance (Recovery Abroad) Ordinance, 1959 (Ordinance No. L of 1959)"
    citation := "Section 4; Schedule, Article 1(2)"
    pdfFile := mraPdf
    pdfPage := 5
    verbatim := "4. The Convention to have the force of law in Pakistan.___(1) Notwithstanding anything to the contrary contained in any other law, the provisions of the Convention set out in Schedule shall have the force of law in Pakistan. (2) The Federal Government may amend the Schedule in conformity with such amendments as may, from time to time, be made in the Convention. | 2. The remedies provided for in this Convention are in addition to, and not in substitution for, any remedies available under municipal or international law." }

/-- **Art. 1(2):** Convention remedies are cumulative with municipal / international remedies. -/
def mraOtherRemediesSurvive : Bool := true

theorem mra_remedies_cumulative : mraOtherRemediesSurvive = true := rfl

def mraArt3Text : StatutoryText :=
  { act := "Claims for Maintenance (Recovery Abroad) Ordinance, 1959 (Ordinance No. L of 1959)"
    citation := "Schedule, Articles 3(1), 3(4)(b) and 4(1)"
    pdfFile := mraPdf
    pdfPage := 6
    verbatim := "1. Where a claimant is in the territory of one Contracting Party, hereinafter referred to as the State of the claimant, and the respondent is subject to the jurisdiction of another Contracting Party, hereinafter referred to as the State of the respondent, the claimant may make application to a Transmitting Agency in the State of the claimant for the recovery of maintenance from the respondent. | (b) the full name of the respondent, and, so far as known to the claimant, his addresses during the preceding five years, date of birth, nationality, and occupation; | 1. The Transmitting Agency shall transmit the documents to the Receiving Agency of the State of the respondent, unless satisfied that the application is not made in good faith." }

/-- **Art. 3(4)(b):** the respondent's addresses are required for the preceding `five years`. -/
def mraAddressLookbackYears : Nat := 5

/-- **Art. 4(1):** the Transmitting Agency transmits unless satisfied the application is not in
good faith. -/
def mraMustTransmit (satisfiedNotInGoodFaith : Bool) : Bool := !satisfiedNotInGoodFaith

theorem mra_transmission_default : mraMustTransmit false = true ∧ mraAddressLookbackYears = 5 :=
  ⟨rfl, rfl⟩

def mraArt6Text : StatutoryText :=
  { act := "Claims for Maintenance (Recovery Abroad) Ordinance, 1959 (Ordinance No. L of 1959)"
    citation := "Schedule, Article 6(3)"
    pdfFile := mraPdf
    pdfPage := 7
    verbatim := "3. Notwithstanding anything in this Convention, the law applicable in the determination of all questions arising in any such action proceedings shall be the law of the State of the respondent, including its private international law." }

/-- **Art. 6(3):** the governing law is always that of the respondent's State (including its
private international law). -/
inductive MraState where
  | claimantState
  | respondentState
  deriving DecidableEq, Repr

def mraApplicableLaw : MraState := .respondentState

theorem mra_law_of_respondent : mraApplicableLaw = .respondentState := rfl

def mraArt7OpeningText : StatutoryText :=
  { act := "Claims for Maintenance (Recovery Abroad) Ordinance, 1959 (Ordinance No. L of 1959)"
    citation := "Schedule, Article 7 (opening precondition)"
    pdfFile := mraPdf
    pdfPage := 7
    verbatim := "If provisions is made for letters of request in the laws for the two Contracting Parties concerned, the following rules shall apply:" }

def mraArt7Text : StatutoryText :=
  { act := "Claims for Maintenance (Recovery Abroad) Ordinance, 1959 (Ordinance No. L of 1959)"
    citation := "Schedule, Articles 7(c)-(e), 9 and 10"
    pdfFile := mraPdf
    pdfPage := 8
    verbatim := "(c) Letters of request shall be executed with all convenient speed; in the event of such letters of request not being executed within four months from the receipt of the letters by the requested authority, the reasons for such non-execution or for such delay shall be communicated to the requesting authority. (d) The execution of letters of request shall not give rise to reimbursement of fees or costs of any kind whatsoever. (e) Execution of letters of request may only be refused: (1) If the authenticity of the letters is not established; (2) If the Contracting Party in whose territory the letters are to be executed deems that its sovereignty or safety would be compromised thereby. | 1. In proceedings under this Convention, claimants shall be accorded equal treatment and the same exemptions in the payment of costs and charges as are given to residents or national of the State where the proceedings are pending. 2. Claimants shall not be required, because of their status as aliens or non-residents, to furnish any bond or make any payment or deposit as security for costs or otherwise. 3. Transmitting and Receiving Agencies shall not charge any fees in respect of services rendered under this Convention. | A Contracting Party, under whose law the transfer of funds abroad is restricted, shall accord the highest priority to the transfer of funds payable as maintenance or to cover expenses in respect of proceedings under this Convention." }

/-- **Art. 7 (opening precondition) & Art. 7(c):** Article 7 applies **only** if provision is
made for letters of request in the laws of the two Contracting Parties concerned; where it
applies, once four months pass from receipt without execution, reasons for non-execution or
delay must be communicated. -/
def mraReasonsForDelayDue (lettersOfRequestProvidedInBothLaws : Bool)
    (receiptMonth nowMonth : Nat) (executed : Bool) : Bool :=
  lettersOfRequestProvidedInBothLaws && !executed && decide (receiptMonth + 4 < nowMonth)

theorem mra_art7_requires_both_laws_provision (r n : Nat) (e : Bool) :
    mraReasonsForDelayDue false r n e = false := rfl

theorem mra_four_month_clock (r : Nat) :
    mraReasonsForDelayDue true r (r + 4) false = false ∧
      mraReasonsForDelayDue true r (r + 4 + 1) false = true :=
  ⟨decide_eq_false (Nat.lt_irrefl _), decide_eq_true (Nat.lt_succ_self _)⟩

/-- **Art. 7(e):** the only grounds on which execution of letters of request may be refused. -/
inductive LorRefusalGround where
  | authenticityNotEstablished
  | sovereigntyOrSafetyCompromised
  | other
  deriving DecidableEq, Repr

def mraRefusalPermitted : LorRefusalGround → Bool
  | .other => false
  | _ => true

theorem mra_refusal_grounds_closed : mraRefusalPermitted .other = false := rfl

/-- **Art. 7(d), 9(1)–(3):** no reimbursement for letters of request; no agency fees; and under
Art. 9(2) claimants may not be required to furnish security for costs **because of their status
as aliens or non-residents** (while Art. 9(1) accords equal treatment with nationals/residents,
so Art. 9(2) does not bar security demandable on other generally applicable grounds). -/
def mraAgencyFee : Nat := 0

/-- **Art. 9(2):** returns `false` when security for costs is demanded solely because of the
claimant's status as an alien or non-resident; returns `true` (not barred by Art. 9(2)) on
generally applicable domestic grounds independent of alien/non-resident status. -/
def mraSecurityForCostsDemandable (solelyBecauseAlienOrNonResident : Bool) : Bool :=
  !solelyBecauseAlienOrNonResident

theorem mra_no_fees_and_no_alien_security :
    mraAgencyFee = 0 ∧ mraSecurityForCostsDemandable true = false ∧
      mraSecurityForCostsDemandable false = true := ⟨rfl, rfl, rfl⟩

def mraArt13Text : StatutoryText :=
  { act := "Claims for Maintenance (Recovery Abroad) Ordinance, 1959 (Ordinance No. L of 1959)"
    citation := "Schedule, Article 13(1)"
    pdfFile := mraPdf
    pdfPage := 9
    verbatim := "1. This Convention shall be open for signature until 31 December, 1956 on behalf of any Member of the United Nations, any non-member State which is a Party of the Statue of the International Court of Justice, or member of a specialized agency, and any other non-member State which has been invited by the Economic and Social Council to become a Party to the Convention." }

def mraArt14Text : StatutoryText :=
  { act := "Claims for Maintenance (Recovery Abroad) Ordinance, 1959 (Ordinance No. L of 1959)"
    citation := "Schedule, Articles 14, 15(2), 17(1) and 18"
    pdfFile := mraPdf
    pdfPage := 10
    verbatim := "1. This Convention shall come into force on the thirtieth day following the date of deposit of the third instrument of ratification or accession in accordance with article 13. 2. For each State ratifying or acceding to the Convention after the deposit of the third instrument of ratification or accession, the Convention shall enter into force on the thirtieth day following the date of the deposit by such State of its instrument of ratification or accession. | 2. Denunciation shall take effect one year after the date of receipt of the notification by the Secretary-General, except that it shall not prejudice cases pending at the time it becomes effective. | Any Contracting Party which objects to the reservation may, within a period of ninety days from the date of the communication, notify the Secretary-General that it does not accept it, and the Convention shall not then enter into force as between the objecting State and the State making the reservation. Any State thereafter acceding may make such notification at the time of its accession. | A Contracting Party shall not be entitled to avail itself of this Convention against other Contracting against other Contracting Parties except to the extent that it is itself bound by the Convention." }

/-- **Art. 14(1)–(2):** day the Convention enters into force for a State. -/
def mraEntryIntoForceDay (thirdDepositDay ownDepositDay : Nat) : Nat :=
  if ownDepositDay ≤ thirdDepositDay then thirdDepositDay + 30 else ownDepositDay + 30

theorem mra_entry_after_own_deposit (t o : Nat) : o + 30 ≤ mraEntryIntoForceDay t o := by
  change o + 30 ≤ (if o ≤ t then t + 30 else o + 30)
  by_cases h : o ≤ t
  · rw [if_pos h]; exact Nat.add_le_add_right h 30
  · rw [if_neg h]; exact Nat.le_refl _

theorem mra_entry_after_third_deposit (t o : Nat) : t + 30 ≤ mraEntryIntoForceDay t o := by
  change t + 30 ≤ (if o ≤ t then t + 30 else o + 30)
  by_cases h : o ≤ t
  · rw [if_pos h]; exact Nat.le_refl _
  · rw [if_neg h]; exact Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_of_not_ge h)) 30

/-- **Art. 15(2):** denunciation takes effect one year (12 months) after receipt; pending cases
are not prejudiced. -/
def mraDenunciationEffective (receiptMonth month : Nat) : Bool := decide (receiptMonth + 12 ≤ month)

def mraConventionAppliesToCase (pendingWhenDenunciationEffective denunciationEffective : Bool) : Bool :=
  !denunciationEffective || pendingWhenDenunciationEffective

theorem mra_pending_cases_survive_denunciation : mraConventionAppliesToCase true true = true := rfl

theorem mra_denunciation_one_year (r : Nat) :
    mraDenunciationEffective r (r + 11) = false ∧ mraDenunciationEffective r (r + 12) = true :=
  ⟨decide_eq_false (fun h => Nat.not_succ_le_self (r + 11) h), decide_eq_true (Nat.le_refl _)⟩

/-- **Art. 17(1):** where a reservation is made, an objection blocks entry into force between the
objecting and reserving States either (i) when an existing Contracting Party notifies its
objection within `ninety days` of the communication, or (ii) when a State acceding thereafter
notifies its objection at the time of its accession (`objectedAtLaterAccession = true`). -/
def mraInForceBetween (reservationMade objected objectedAtLaterAccession : Bool)
    (communicationDay objectionDay : Nat) : Bool :=
  !(reservationMade &&
    ((objected && withinDays 90 communicationDay objectionDay) || objectedAtLaterAccession))

/-- **Art. 17(1) (final sentence):** a State acceding after the 90-day communication window may
notify its objection at the time of its accession and prevent entry into force. -/
theorem mra_late_accession_objection_blocks (b : Bool) (c o : Nat) :
    mraInForceBetween true b true c o = false := by
  change (!(true && ((b && withinDays 90 c o) || true))) = false
  rw [Bool.or_true]; rfl

theorem mra_reservation_objection_window (c : Nat) :
    mraInForceBetween true true false c (c + 90) = false ∧
      mraInForceBetween true true false c (c + 90 + 1) = true ∧
      mraInForceBetween true true true c (c + 200) = false := by
  refine ⟨?_, ?_, ?_⟩
  · change (!(true && ((true && withinDays 90 c (c + 90)) || false))) = false
    rw [withinDays_last_day 90 c]; rfl
  · change (!(true && ((true && withinDays 90 c (c + 90 + 1)) || false))) = true
    rw [withinDays_day_after 90 c]; rfl
  · exact mra_late_accession_objection_blocks true c (c + 200)

/-- **Art. 18:** reciprocity — a Party may invoke the Convention only to the extent it is bound. -/
def mraMayInvoke (extentBound extentInvoked : Nat) : Bool := decide (extentInvoked ≤ extentBound)

theorem mra_reciprocity (b : Nat) : mraMayInvoke b (b + 1) = false :=
  decide_eq_false (Nat.not_succ_le_self b)

end Statutes.InternationalPrivilegesAndLabourLegacy
