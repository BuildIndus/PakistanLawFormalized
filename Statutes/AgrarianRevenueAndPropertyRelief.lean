import Statutes.Source

/-!
# Agrarian Debt-Relief, Encumbered-Estate, Revenue-Jurisdiction, Pension, and Property Statutes

Formalizes exact statutory debt-relief, interest-ceiling, and damdupat rules; encumbered-estate
eligibility, management, liquidation, and claim clocks; custom/personal-law decision hierarchies
and village-watchmen/track-law rules; civil-court revenue-jurisdiction bars, statutory savings,
and appeal-exhaustion gates; waste-land claim deadlines, Special Court composition, and post-sale
compensation ceilings; inter-district revenue-recovery certificates and payment-under-protest suits;
pension attachment-immunity and assignment-nullity rules; married-women's-property statutory trusts
and religious-community scopes; and federal-government-land summary-eviction clocks across
**12 federal agrarian, revenue, debt-relief, pension, and property statutes**, each verified
directly against its official primary-source PDF in `src-data/pdfs/`:

1. **Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)** — s. 1 territorial split
   (`ss. 1, 11, 56, 60, 62` whole of Pakistan; rest extendable *"wholly or in part"* to Sindh /
   Karachi Division by notification, with fn. 1 historical Balochistan / Leased & Federated Areas
   extensions, Sindh Act XVII of 1975 amendment, and repealed ss. 8, 9, 14, 15, 19, 73 excluded);
   ss. 3–4 pecuniary jurisdiction (`s. 3(a)` unlimited account suits; `≤ Rs. 500` first-class
   Subordinate Judge; `≤ Rs. 100` second-class; `Rs. 101–500` second-class only by consent;
   mandatory first-class filing under s. 4 where concurrent); s. 10A real-nature reopening (when an
   agriculturist is a party alleging a Ch. III transaction, with 12-year registered-deed bona-fide-
   transferee/representative shield); s. 13(a)–(g) interest-first payment appropriation and
   balance-based damdupat; ss. 15A & 15AA 6-month minimum redemption payment floor (noting s. 15B
   instalment/partial-sale powers); s. 18 court-deposit interest cutoff (from receipt of notice);
   s. 21 arrest/imprisonment bar (preserved for Co-operative Credit Societies by s. 74A, alongside
   independent CPC s. 56 women-arrest bar via s. 74); ss. 22, 22A, 73A immoveable property
   attachment bar (standing crops deemed moveable unless on reserved support land, alongside
   independent CPC ss. 60(1)(b)–(c) & 61 exemptions), 7-year Collector possession cap, and 30-day
   auction set-aside clock; ss. 24–30 insolvency (`≥ Rs. 50` s. 25 special-application threshold,
   nazir-only zero-commission receiver, 7-year-from-receiver-appointment surplus management,
   20-year secured letting for premium equal to debt with 7-year receiver rent window); ss. 34–36
   Village-munsifs (`≤ 2`-mile village-designation limit, `≤ Rs. 25` within designated area, own-case
   bar, 30-day District Judge revision with Limitation Act overlay); ss. 38, 44, 47–48 Conciliators
   (`≤ 3` yr term, strict expiry of 1-month show-cause clock plus recorded s. 44(5) extensions and
   mandatory s. 44(2)/(4) legality/equity/finality/anti-fraud scrutiny, 1-year certificate validity,
   s. 48 limitation exclusion); s. 56 Village-registrar execution & s. 70 necessary writing threshold
   (alongside TPA s. 59 registration/attestation); s. 61(2) `> 2` yr unclaimed document destruction
   by published Provincial Government Gazette order; s. 67 Rs. 100 fine-only penalty; s. 72
   limitation (12 yr registered / 6 yr other, debtor's district when cause arose, Provisos (i)–(ii),
   with the printed Poona/Satara/Sholapur/Ahmednagar anomaly).
   *Primary-source anomalies:* (i) s. 72 remains restricted by the 1895 amendment to Poona,
   Satara, Sholapur, and Ahmednagar (outside Pakistan); (ii) ss. 20 & 24 retain references to
   repealed s. 19, and s. 28 still cites `"sections 12 to 15, both inclusive"` (a range containing
   repealed ss. 14–15 alongside live ss. 12–13A).
2. **Sindh Incumbered Estates Act, 1896 (XX of 1896)** — s. 2 jagirdar (17 Feb 1843 possession AND
   governmental continuation as a jagir) and zamindar (`≥ Rs. 300` land revenue in any of the 5
   preceding revenue-years, ceased-jagir land `≥ Rs. 300`/yr, or partition-entitled member of a
   qualifying joint family/co-owner body) eligibility; ss. 3(1) & 4 mandatory vs. discretionary
   inquiry (including land charged with non-Government debts); ss. 5(2) & 9(2a) surety protection
   unless expressly waived by bond; s. 10 proviso 2-year pre-sanction lease cap; s. 11 5-tier
   payment waterfall & s. 22(3) cancelled-lease priority; ss. 12, 14, 19(2)(d)–(3) 6-month claim
   notification clock + 6-month inability extension (12 months total), Government non-bar, and
   relinquishment revival with management-period limitation exclusion; ss. 23 & 24(a) 20-year
   post-sanction lease vs. 20-year-from-order-of-management mortgage-demise ceilings; s. 29
   life-only alienation restriction scoped strictly to s. 27(2) termination-restored property (not
   s. 19 relinquishment); s. 31 6-week (`42`-day) appeal clock (for s. 37 limited to fine or
   imprisonment orders) & finality; s. 32 Provincial Government revision (orders must be consistent
   with the Act); ss. 6(2), 36, 37 PPC/CPC offence and witness-compulsion bridges (no standalone
   criminal penalty section in the Act).
   *Primary-source anomaly:* s. 7(2)(c) prints `"manage the moveable property of the debtor"`,
   a wording discordance with s. 8(1) (`"shall extend to all immoveable property"`).
3. **Punjab Laws Act, 1872 (IV of 1872)** — s. 2 Punjab extent; ss. 5–7 post-1981 rule-of-decision
   hierarchy (statutory displacement prevailing over Hindu law and over residual s. 6 equity,
   non-Muslim custom `(a)`, Hindu law `(b)`, Shariat-statute carve-out for Muslims, s. 6 residual
   justice/equity/good conscience, s. 7 local customs & mercantile usages); ss. 39B–39D
   watchman-obstruction warrantless arrest and 15-day local police-tax objection clock (report
   permitted strictly after expiry, i.e. day `n + 16`); ss. 41–42 track law (District Magistrate
   collective village fine requiring statutory withholding/connivance + untraced offenders +
   Commissioner's previous sanction, capped at `max 500 stolenPropertyValue`, High Court appeal;
   tracker fee `≤ 1/4` of stolen property value recovered through tracker); ss. 43, 47–48, 50–50B
   necessary s. 50A rule conditions (Punjab-law consistency + Gazette publication) and rule-breach
   penalty (`≤ 6` months imprisonment of either description, or `≤ Rs. 50` fine, or both).
   *Primary-source anomalies:* (i) s. 42 still names `"High Court of West Pakistan"`; (ii) s. 50
   heading still cites `"sections 43 to 48"` although ss. 44–46 were omitted and the body cites
   `"sections 43, 47 and 48"`; (iii) s. 50B prints `"beach"` for `"breach"`.
4. **Sindh Revenue Jurisdiction Act, 1876 (X of 1876)** — s. 1(2) Sindh & Karachi Division extent
   saving Pensions Act, 1871; s. 4 civil-court bars (with fraud exception for revenue sales and
   Proviso `(h)–(k)` exemption cognizance); s. 5 savings (unauthorized excess/satisfaction/non-
   liability, private-party rights, superior/inferior dues, non-Government **suits for possession**
   of a whole/recognized survey-number share); s. 6 bona-fide & absconding-officer immunities; s. 7
   criminal/departmental proceedings no civil bar; s. 11 mandatory administrative-appeal exhaustion
   before suing Government; ss. 12–14 High Court reference heard by a Bench of `≥ 3` Judges; s. 16
   Government trial/appeal precedence privilege.
   *Primary-source anomalies:* (i) s. 4 duplicates clause label `(a)` and omits `(b)`; (ii) sub-
   clause `(3)` of clause `(d)` is printed after clause `(e)`; (iii) Illustration (2) to Proviso
   `(h)` prints `"There is no exemption not before existing created by enactment, and A's claim is
   cognizable in a Civil Court"`, conflicting with Proviso `(h)` itself (consistent with an omitted
   `"not"`, though the PDF prints no editorial note).
5. **Waste Lands (Claims) Act, 1863 (XXIII of 1863)** — repealed for ICT by Ord. XXVII of 1981;
   s. 1 `≥ 3`-month advertisement claim clock; s. 5 1-week (`7`-day) written contest notice
   (with recorded-reason extension; Special Court suit limitation now 30 days from delivery of
   notice of Board's award under Limitation Act, 1908 First Sch. Art. 1); s. 6 12-month Government
   suit-direction window; ss. 7–8 odd-numbered `≥ 3`-member Special Court (including the District
   Judge / principal Civil Court officer unless he held the original enquiry, in which case the
   s. 7 proviso disqualifies him and an odd `≥ 3`-member bench excluding him is valid; s. 8
   exclusivity runs from **issue of proclamation**); ss. 14–16 no appeal/revision,
   discretionary/obligatory High Court reference, contingent-order-only rule; ss. 18–23 3-year
   post-sale claim ceiling, no-possession / unconditional-sale price-plus-costs compensation
   (ss. 19, 22) vs. value-of-interest awards for conditional sales or other dispositions
   (ss. 20, 23), and s. 21 full-satisfaction bar.
6. **Revenue Recovery Act, 1890 (I of 1890)** — s. 1(2) whole of Pakistan; s. 2(3) defaulter
   includes surety; ss. 3 & 5 cross-district Collector certificates (requiring territorial nexus
   that the defaulter is or has property in the receiving district; conclusive save under s. 4(3))
   and public-officer/local-authority recovery; s. 4 payment-under-written-signed-protest suit in
   issuing Collector's district governed by the law where the arrear accrued / liability arose
   (1-year limitation from payment under Limitation Act, 1908 First Sch. Art. 16; reciprocal Indian
   recovery under s. 4(4)); s. 6 proclamation (beat of drum + conspicuous posting), withdrawal /
   deemed withdrawal, voidness of intervening private alienations against Government/auction
   purchaser, preservation of prior good-faith encumbrances; s. 7(a)–(b) saving other revenue-
   recovery enactments while barring construction of ss. 1–6 to authorize arrest for municipal taxes;
   s. 10 inter-provincial remittance net of expenses.
7. **Usurious Loans Act, 1918 (X of 1918)** — s. 1(2)–(3) Pakistan extent & Provincial exemption
   (repealed in West Pakistan by W.P. Ord. XVIII of 1959 s. 6); s. 2(3) covered suits; s. 3(1)
   conjunctive (`excessive AND substantially unfair`) discretionary exercise of all or any listed
   powers with 12-year lookback from first transaction and no-affecting-decree proviso; s. 3(4)
   bona-fide transferee for value without actual/constructive/imputed notice shield (transferee
   burden of proof; printed cross-reference cites TPA s. 4 although TPA defines `"notice"` in
   s. 3); s. 4 insolvency proceedings parity.
8. **West Pakistan Usurious Loans Ordinance, 1959 (W.P. Ord. XVIII of 1959)** — s. 1(2) West
   Pakistan excluding Tribal Areas (extended to Karachi by W.P. Ord. VII of 1964); s. 3 post-
   22-March-1918 suit scope; s. 4(1) disjunctive (`excessive OR substantially unfair`) mandatory
   duty to exercise all or any listed powers (subject to 12-year closing-agreement, court-decree,
   and s. 4(4) bona-fide transferee safeguards); s. 4(2)(e) exact **statutory deeming thresholds**
   (`max(7.5%, bankRate + 2%)` p.a. simple for secured loans; `12.5%` p.a. simple for unsecured
   loans; not a safe harbor under s. 4(2)(a)–(d); lender-exemption proviso for scheduled/registered
   banks, co-operative societies, and notified credit institutions) with the high-bank-rate
   (`> 10.5%`) secured-over-unsecured crossover theorem; s. 6 & Schedule repeal of 1918 Act.
   (Modern domestic overlay: ICT Prohibition of Interest on Private Loans Act, 2023 ss. 3, 7, 14
   prohibits private money lending at interest in ICT, extinguishes interest obligations, and
   overrides contrary law.)
   *Primary-source anomalies:* (i) s. 5 (Insolvency proceedings) prints `"under section 3"`
   (`Application of the Ordinance`) rather than `"section 4"` (`Re-opening of transactions`),
   matching the section numbering of the repealed 1918 Act; (ii) s. 4(4) (like 1918 s. 3(4)) prints
   `"section 4 of the Transfer of Property Act, 1882"` for `"notice"`, whereas TPA defines `"notice"`
   in s. 3.
9. **West Pakistan Relief of Indebtedness Ordinance, 1960 (W.P. Ord. XV of 1960)** — s. 1(2) West
   Pakistan excluding Tribal Areas; s. 2(b)–(c) & Explanation covered-debt exclusions (including
   sums recoverable as arrears of land-revenue and Government/local-authority rates) & `"debtor"`
   qualification (`≤ Rs. 5,000` assets, agricultural landowner/tenant, agriculture-connected
   village artisan, plus retention on incapacity, involuntary unemployment, or Armed Forces
   pay/pension); s. 3 cumulative damdupat **decree/award ceiling** (not positive award entitlement);
   s. 4 court deposit stopping interest from date of deposit; s. 5 arrest/imprisonment immunity;
   s. 6 CPC O.21 r.2(3) exemption; ss. 7–9 house/building exemption (unless specifically charged
   with this debt or proved by decree-holder to be rented, lent outside enumerated family /
   dependents, or vacant `≥ 1` year), milch/draught-animal exemption, and anti-waiver bar;
   ss. 10–12 instalments and area rate caps (for qualifying statutory debtors/debts).
   *Primary-source anomaly:* the printed PDF title line prints `"WEST PAKISTAN ORDINANCE No. of
   1960"` (omitting the Roman numeral `"XV"`) above `"[27th April, 1960]"`.
10. **Pensions Act, 1871 (XXIII of 1871)** — s. 1 Pakistan extent; s. 3A Federal/Provincial
    appropriate Government; ss. 4–6 civil-suit bar lifted in an otherwise-competent Civil Court by
    Collector's certificate while barring orders affecting Government liability; ss. 7 & 9 Bengal
    perpetual-sanad indemnity pensions (expressly alienable/descendible) and admitted land-revenue
    grantee recovery from liable payers under rent-recovery law (not suits against Government);
    s. 10 consent-gated commutation; s. 11 attachment/seizure/sequestration immunity (non-bar for
    unqualified pensions preserves independent CPC s. 60 exemptions); s. 12 nullity of anticipatory
    (future-money) assignments; s. 13 6-month-pension informer's reward.
    *Primary-source anomalies:* s. 14(2) prints `"injuries into the identity of claimants"` (where
    `"inquiries"` would be expected), and text extraction of s. 14's first clause shows `(l)` rather
    than `(1)`.
11. **Married Women's Property Act, 1874 (III of 1874)** — s. 2 whole-of-Pakistan extent excluding
    Hindu, Muslim, Buddhist, Sikh, and Jaina marriages, Gazette-published full/partial race/sect/
    tribe exemptions & prospective-only Gazette-published revocations; ss. 4–5 separate earnings &
    wife's own policy; s. 6(1)–(2) husband's life-insurance statutory trust (with creditor-fraud
    exception) and 1923 cross-section override extending s. 6(1) to policies effected **in a
    Province** after 1 April 1923 by a husband who is Hindu, Muslim, Sikh, or Jain **when effecting
    the policy** (saving rights/liabilities under pre-1-April-1923 decrees) — exposing the
    **Buddhist statutory gap**; ss. 7–10 separate-property suits, separate-property-capped recovery
    for contracts made with reference to or on the faith of separate property (with restraint-on-
    anticipation & agency provisos), post-1865 antenuptial-debt immunity *"by reason only of such
    marriage"* (saving pre-Act contracts in consideration of antenuptial debts and not barring
    independent guarantees), and non-intermeddling trustee-husband statutory immunity.
12. **Federal Government Lands and Buildings (Recovery of Possession) Ordinance, 1965 (LIV of 1965)**
    — s. 1(2) whole of Pakistan; s. 2(a)–(e) non-agricultural `"land"` (vested in, possessed by, or
    managed/controlled by Federal Government, used or held for non-agricultural purposes) and
    `"building"` (including appurtenant land); s. 3 outgoing lessee/licensee entry by authorized
    officer on expiry or breach of public-purpose surrender covenant, hearing-first & demolition-
    notice rules; s. 4 building-licensee revocation (service-of-Pakistan triggers plus Easements Act
    s. 62 grounds), hearing, `≥ 14`-day notice expiry, failure to vacate, and authorized-officer
    eviction; s. 5 unauthorized-occupant enquiry, Government satisfaction, hearing, written order,
    expiry of specified period, continued refusal/failure to vacate, and authorized-officer eviction;
    s. 7 exact demolition-auction shortfall/excess conservation law; s. 8 arrears-of-rent recovery as
    land revenue; s. 10 narrow bar limited to **temporary or interim injunctions** (despite its
    broader marginal heading); s. 11 good-faith indemnity.

Conventions. Every timeliness predicate enforces chronological order and uses exact day coordinates
(for day/week clocks, `1 week = 7 days`) or `CalendarElapsed` `(onOrAfterTrigger, completedUnits,
extraDays)` (for calendar-month / calendar-year clocks so partial anniversaries such as
`Jan 1 2020 → Dec 31 2021` or `Feb 1 → Aug 31` cannot falsely pass). `"Not less than"` waiting
periods use `atLeastAfter` / `atLeastCalendarUnits`; `"after the expiry"` periods use strict
`strictlyAfterExpiry` / `strictlyAfterCalendarUnits`. Special-law limitation/appeal/revision clocks
carry the Limitation Act, 1908 `ss. 4, 12, 15(2), 29(2)` overlay (`withinSpecialLimitationWindow`)
without double-counting the trigger day. Penal bands reject zero sentences `(0, 0)`, enforce
conjunctive vs. disjunctive modes and imprisonment description, and require `fineNotExcessive`
(General Clauses Act, 1897 `s. 25` + PPC `s. 63`) whenever no numeric fine ceiling is expressed.
Every formalized statutory rule sits beneath its verbatim `StatutoryText` (with verbatim anchors
for cross-referenced overlay enactments as well); additional quoted sections provide verbatim
textual survey and context without purporting to formalize every clause of all 12 Acts. Every
public theorem is kernel-checked with **zero axioms**.
-/

namespace Statutes.AgrarianRevenueAndPropertyRelief

private def dekkhanPdf : String :=
  "pdfs/administrator09e29cb08a9a7e554129b256e81b89fb-b8fb6e05e6e8.pdf"

private def sindhIncPdf : String :=
  "pdfs/administrator920798ebe6866d66302cafae2e8c2c6e-5ca4fa539cd6.pdf"

private def punjabPdf : String :=
  "pdfs/administrator03228293f22331aa4d74568d913399ac-aad480c21d41.pdf"

private def sindhRevPdf : String :=
  "pdfs/administrator65be5a67a90779e2f64b6bea8a1368d6-589db9197d40.pdf"

private def wasteLandsPdf : String :=
  "pdfs/administrator4b50fb9f2a0417cc9afd65b75e8c292e-cb16fca9c18a.pdf"

private def revRecPdf : String :=
  "pdfs/administratord5b4fb41a79f41fd7f85175910ad4510-4db66a0b9133.pdf"

private def usurious1918Pdf : String :=
  "pdfs/administratord921936a6103b6b5035e8141f55e9ca3-c6ea23a6c969.pdf"

private def wpUsurious1959Pdf : String :=
  "pdfs/administratorc66e43065f9cfbeca6b2a2b293502d8e-d51c0c687bc7.pdf"

private def wpRelief1960Pdf : String :=
  "pdfs/administrator5806b3197739ea037a5336bad21fb995-2d2956d5f6c1.pdf"

private def pensionsPdf : String :=
  "pdfs/administratorede62fb0012b42c5d1aab4166249809a-48bd70ff0b09.pdf"

private def mwpPdf : String :=
  "pdfs/administrator838fddea2bd84054cde358506b537096-0b8684c041cf.pdf"

private def fglPdf : String :=
  "pdfs/administratorcbc496362ddd945945553a29ecd45074-03c7654c00de.pdf"

private def cpcPdf : String :=
  "pdfs/administrator6598dabbad120033d4d42d717dcf9755-509778a12e85.pdf"

private def limitation1908Pdf : String :=
  "pdfs/administrator3294e35255f255ea96b3356091fb4844-99f2a0fee4ac.pdf"

private def tpa1882Pdf : String :=
  "pdfs/administrator77923ce792b475e339e1f46ba0442da3-dea8c283836b.pdf"

private def gca1897Pdf : String :=
  "pdfs/administratore8a332cad1093952d0ecb86288b38c75-ded5b433181b.pdf"

private def ppc1860Pdf : String :=
  "pdfs/administratord5622ea3f15bfa00b17d2cf7770a8434-2e8ffbdbe21c.pdf"

private def ictPrivateLoans2023Pdf : String :=
  "pdfs/administratoref4a924e29a6e17e71c18569618ddf82-de800d876564.pdf"

/-! ## 0. Shared Zero-Axiom Primitives, Limitation Overlay, and Sentencing Guards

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

private theorem z_sub_eq_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a ih =>
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero a)
    | succ b =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem z_add_sub_cancel (a b : Nat) : (a + b) - b = a := by
  induction b with
  | zero => rw [Nat.add_zero, Nat.sub_zero]
  | succ b ih =>
    rw [Nat.add_succ, Nat.succ_sub_succ_eq_sub]
    exact ih

private theorem z_max_eq_left {a b : Nat} (h : b ≤ a) : max a b = a := by
  rw [Nat.max_def]
  by_cases hab : a ≤ b
  · rw [if_pos hab]; exact Nat.le_antisymm h hab
  · rw [if_neg hab]

private theorem z_max_eq_right {a b : Nat} (h : a ≤ b) : max a b = b := by
  rw [Nat.max_def, if_pos h]

private theorem z_min_eq_left {a b : Nat} (h : a ≤ b) : min a b = a := by
  rw [Nat.min_def, if_pos h]

private theorem z_min_eq_right {a b : Nat} (h : b ≤ a) : min a b = b := by
  rw [Nat.min_def]
  by_cases hab : a ≤ b
  · rw [if_pos hab]; exact Nat.le_antisymm hab h
  · rw [if_neg hab]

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

/-- Mandatory minimum-gap / waiting-period gate ONLY for provisions requiring `"not less than
minGap"` days from `trigger`: holds at `action` iff `trigger + minGap ≤ action`. (For provisions
reading `"after the expiry of limit"` where day `trigger + limit` is still inside the period, use
`strictlyAfterExpiry` below!) -/
def atLeastAfter (trigger action minGap : Nat) : Bool :=
  decide (trigger + minGap ≤ action)

/-- **Minimum-gap boundary:** `trigger + minGap` satisfies the `"not less than"` waiting period;
one unit earlier fails whenever `0 < minGap`. -/
theorem atLeastAfter_boundary (t g : Nat) (hg : 0 < g) :
    atLeastAfter t (t + g) g = true ∧ atLeastAfter t (t + g - 1) g = false := by
  have h1 : 1 ≤ t + g := Nat.le_trans hg (z_le_add_left t g)
  have hlt : t + g - 1 < t + g := by
    have heq : t + g - 1 + 1 = t + g := Statutes.z_sub_add_cancel h1
    rw [← heq]
    exact Nat.lt_succ_self (t + g - 1)
  exact ⟨decide_eq_true (Nat.le_refl (t + g)),
         decide_eq_false (Nat.not_le_of_gt hlt)⟩

/-- Strict post-expiry gate for provisions reading `"after the expiry of limit"` days where day
`trigger + limit` is still within the objection / notice / show-cause window (General Clauses Act,
1897 s. 9(1)–(2)): begins strictly on `trigger + limit + 1` (`trigger + limit < action`). -/
def strictlyAfterExpiry (trigger action limit : Nat) : Bool :=
  decide (trigger + limit < action)

/-- **Strict post-expiry disjointness from inclusive window:** on the terminal day `t + lim`,
`withinWindow` is still `true` while `strictlyAfterExpiry` is `false`; on `t + lim + 1`,
`withinWindow` is `false` and `strictlyAfterExpiry` becomes `true`; and no day can satisfy both. -/
theorem strictlyAfterExpiry_boundary (t a lim : Nat) :
    (withinWindow t (t + lim) lim = true ∧ strictlyAfterExpiry t (t + lim) lim = false) ∧
    (withinWindow t (t + lim + 1) lim = false ∧ strictlyAfterExpiry t (t + lim + 1) lim = true) ∧
    (withinWindow t a lim = true → strictlyAfterExpiry t a lim = false) := by
  have hb := withinWindow_boundary t lim
  refine ⟨⟨hb.1, decide_eq_false (Nat.lt_irrefl (t + lim))⟩,
          ⟨hb.2, decide_eq_true (Nat.lt_succ_self (t + lim))⟩, ?_⟩
  intro h
  exact decide_eq_false (Nat.not_lt_of_ge (of_decide_eq_true (z_and_right h)))

/-- Exact elapsed calendar time (in completed calendar months or calendar years measured
anniversary-to-anniversary) from a trigger date to a subsequent date:
* `onOrAfterTrigger`: `true` iff `action ≥ trigger` (chronology guard);
* `completedUnits`: number of full calendar months (or full calendar years) completed between
  trigger and action;
* `extraDays`: remaining calendar days past the last completed unit anniversary (`0` on an exact
  anniversary; `> 0` strictly past that anniversary).

Using `(completedUnits, extraDays)` eliminates calendar-label boundary errors:
* `Jan 1 2020 → Dec 31 2021` has `(1, 364)`, failing a 1-year upper bound;
* `Feb 1 → Aug 31` has `(6, 30)`, failing a 6-month upper bound;
* `Jan 31 → Jul 1` has `(5, 1)`, failing a 6-month minimum floor. -/
structure CalendarElapsed where
  onOrAfterTrigger : Bool
  completedUnits   : Nat
  extraDays        : Nat
  deriving DecidableEq, Repr

/-- Whether `e` represents a strictly positive chronological elapsed span (`> 0` days). -/
def positiveCalendarSpan (e : CalendarElapsed) : Bool :=
  e.onOrAfterTrigger && (decide (0 < e.completedUnits) || decide (0 < e.extraDays))

/-- Inclusive upper bound in calendar months or years (`≤ limit` exact units): `true` iff
chronological AND either `completedUnits < limit`, OR `completedUnits = limit` with `extraDays = 0`
(exact anniversary). -/
def withinCalendarUnits (e : CalendarElapsed) (limit : Nat) : Bool :=
  e.onOrAfterTrigger &&
  (decide (e.completedUnits < limit) ||
    (decide (e.completedUnits = limit) && decide (e.extraDays = 0)))

/-- Minimum-gap floor in calendar months or years (`"not less than minGap"`): `true` iff
chronological AND `minGap ≤ completedUnits`. -/
def atLeastCalendarUnits (e : CalendarElapsed) (minGap : Nat) : Bool :=
  e.onOrAfterTrigger && decide (minGap ≤ e.completedUnits)

/-- Strict exceedance over `(limitUnits, limitExtraDays)` in calendar months/years: `true` iff
chronological AND `(completedUnits, extraDays) >_lex (limitUnits, limitExtraDays)`. -/
def calendarSpanGt (e : CalendarElapsed) (limitUnits limitExtraDays : Nat) : Bool :=
  e.onOrAfterTrigger &&
  (decide (limitUnits < e.completedUnits) ||
    (decide (e.completedUnits = limitUnits) && decide (limitExtraDays < e.extraDays)))

/-- Strictly more than `limit` calendar months/years (`"exceeding"` / `"after the expiry of"` /
`"more than"` `limit` units). -/
def strictlyAfterCalendarUnits (e : CalendarElapsed) (limit : Nat) : Bool :=
  calendarSpanGt e limit 0

/-- Strict chronological ordering `e1 <_lex e2` between two spans measured from the same anchor. -/
def calendarSpanLt (e1 e2 : CalendarElapsed) : Bool :=
  e1.onOrAfterTrigger && e2.onOrAfterTrigger &&
  (decide (e1.completedUnits < e2.completedUnits) ||
    (decide (e1.completedUnits = e2.completedUnits) && decide (e1.extraDays < e2.extraDays)))

/-- **Exact calendar-unit boundary theorem:** for every `limit`:
1. An exact anniversary `(limit, 0)` is within `limit` units and NOT strictly past `limit` units;
2. One day past the anniversary `(limit, 1)` fails `withinCalendarUnits` and satisfies
   `strictlyAfterCalendarUnits`;
3. Non-chronological spans (`onOrAfterTrigger = false`) always fail all three predicates. -/
theorem calendarUnits_boundaries (lim u d : Nat) :
    (withinCalendarUnits ⟨true, lim, 0⟩ lim = true ∧
     strictlyAfterCalendarUnits ⟨true, lim, 0⟩ lim = false) ∧
    (withinCalendarUnits ⟨true, lim, 1⟩ lim = false ∧
     strictlyAfterCalendarUnits ⟨true, lim, 1⟩ lim = true) ∧
    (withinCalendarUnits ⟨false, u, d⟩ lim = false ∧
     atLeastCalendarUnits ⟨false, u, d⟩ lim = false ∧
     strictlyAfterCalendarUnits ⟨false, u, d⟩ lim = false) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨rfl, rfl, rfl⟩⟩
  · show (true && (decide (lim < lim) || (decide (lim = lim) && decide (0 = 0)))) = true
    rw [decide_eq_false (Nat.lt_irrefl lim), decide_eq_true rfl]; rfl
  · show (true && (decide (lim < lim) || (decide (lim = lim) && decide (0 < 0)))) = false
    rw [decide_eq_false (Nat.lt_irrefl lim), decide_eq_true rfl]; rfl
  · show (true && (decide (lim < lim) || (decide (lim = lim) && decide (1 = 0)))) = false
    rw [decide_eq_false (Nat.lt_irrefl lim), decide_eq_true rfl]; rfl
  · show (true && (decide (lim < lim) || (decide (lim = lim) && decide (0 < 1)))) = true
    rw [decide_eq_false (Nat.lt_irrefl lim), decide_eq_true rfl]; rfl

def gcaTimeAndFineOverlayText : StatutoryText :=
  { act := "General Clauses Act, 1897 (X of 1897)"
    citation := "s. 9(1)-(2)"
    pdfFile := gca1897Pdf
    pdfPage := 17
    verbatim := "9. Commencement and termination of time.-(1) In any Central Act or Regulation made after the commencement of this Act, it shall be sufficient, for the purpose of excluding the first in a series of days or any other period of time, to use the word “from”, and, for the purpose of including the last in a series of days or any other period of time, to use the word “to”. (2) This section applies also to all Central Acts made after the third day of January, 1868, and to all Regulations made on or after the fourteenth day of January, 1887." }

def gcaS25FineOverlayText : StatutoryText :=
  { act := "General Clauses Act, 1897 (X of 1897)"
    citation := "s. 25"
    pdfFile := gca1897Pdf
    pdfPage := 22
    verbatim := "25. Recovery of fines. Sections 63 to 70 of the Pakistan Penal Code and the 1 provisions of the Code of Criminal Procedure for the time being in force in relation to the issue and the execution of warrants for the levy of fines shall apply to all fines imposed under any Act Regulation, rule or bye-law unless the Act, Regulation, rule or bye-law contains an express provision to the contrary." }

def ppcS63FineOverlayText : StatutoryText :=
  { act := "Pakistan Penal Code, 1860 (XLV of 1860)"
    citation := "s. 63"
    pdfFile := ppc1860Pdf
    pdfPage := 41
    verbatim := "63. Amount of fine. Where no sum is expressed to which a fine may extend, the amount of fine to which the offender is liable is unlimited, but shall not be excessive." }

def limitationS4OverlayText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "s. 4"
    pdfFile := limitation1908Pdf
    pdfPage := 4
    verbatim := "4. Where Court is closed when period expires. Where the period of limitation prescribed for any suit, appeal or application expires on a day when the Court is closed, the suit, appeal or application may be instituted, preferred or made on the day that the Court re-opens." }

def limitationS12OverlayText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "s. 12(1)-(2)"
    pdfFile := limitation1908Pdf
    pdfPage := 7
    verbatim := "12. Exclusion of time in legal proceedings. (1) In computing the period of limitation prescribed for any suit, appeal or application, the day from which such period is to be reckoned shall be excluded. (2) In computing the period of limitation prescribed for an appeal, an application for leave to appeal and an application for a review of judgment, the day on which the judgment complained of was pronounced, and the time requisite for obtaining a copy of the decree, sentence or order appealed from or sought to be reviewed, shall be excluded." }

def limitationS15_2OverlayText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "s. 15(2)"
    pdfFile := limitation1908Pdf
    pdfPage := 8
    verbatim := "(2) In computing the period of limitation prescribed for any suit of which notice has been given in accordance with the requirements of any enactment for the time being in force, the period of such notice shall be excluded." }

def limitationS29_2OverlayText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "s. 29(2)(a)-(b)"
    pdfFile := limitation1908Pdf
    pdfPage := 13
    verbatim := "(2) Where any special or local law prescribes for any suit, appeal or application a period of limitation different from the period prescribed therefor by the first schedule, the provisions of section 3 shall apply, as if such period were prescribed therefor in that schedule, and for the purpose of determining any period of limitation prescribed for any suit, appeal or application by any special or local law (a) the provisions contained in section 4, sections 9 to 18, and section 22 shall apply only in so far as, and to the extent to which, they are not expressly excluded by such special or local law; and (b) the remaining provisions of this Act shall not apply." }

/-- **Limitation Act, 1908 `ss. 4, 12, 15(2), 29(2)` special-law overlay:**
Under Limitation Act, 1908 s. 29(2)(a), where a special or local law prescribes a different
period of limitation (`limit`) for a suit, appeal, or application, sections 4, 9–18, and 22 apply
insofar as not expressly excluded by the special law (while s. 5 condonation applies only when
expressly extended).
* **Important s. 12(1) non-double-counting rule:** `trigger + limit` ALREADY excludes the trigger
  day itself (e.g. a 42-day period from day `0` expires on day `42`, excluding day `0`). Therefore,
  `extraExcludedUnits` MUST contain ONLY **additional, non-overlapping** excluded time beyond the
  trigger/pronouncement day — such as s. 12(2)–(4) certified-copy requisite time, s. 15(2)
  mandatory statutory notice period, or an express special-law exclusion (Dekkhan Act s. 48
  conciliation period or Sindh Incumbered Estates Act s. 19(3) management period). Do NOT include
  the trigger day in `extraExcludedUnits`!
* `expiresOnClosedCourt` + `closedCourtCarryUnits` captures s. 4 (filing on the next day the Court
  re-opens when the prescribed period expires on a closed day). -/
def withinSpecialLimitationWindow (trigger filing limit extraExcludedUnits : Nat)
    (expiresOnClosedCourt : Bool) (closedCourtCarryUnits : Nat) : Bool :=
  let carry := if expiresOnClosedCourt then closedCourtCarryUnits else 0
  decide (trigger ≤ filing) && decide (filing ≤ trigger + limit + extraExcludedUnits + carry)

/-- **Special-law limitation overlay preserves timeliness:** any filing timely under the bare
`withinWindow` clock remains timely under the Limitation Act `ss. 4, 12, 15(2), 29(2)` overlay. -/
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

/-- Exact cross-multiplied fraction ceiling `part / whole ≤ num / den`, guarding both
denominators against zero so empty bases cannot pass vacuously. -/
def fractionAtMost (part whole num den : Nat) : Bool :=
  decide (0 < whole) && decide (0 < den) && decide (den * part ≤ num * whole)

/-- **Zero-base guard:** a zero base never satisfies a fraction ceiling. -/
theorem fractionAtMost_zero_whole (part num den : Nat) :
    fractionAtMost part 0 num den = false := rfl

/-- Description of imprisonment imposed. -/
inductive ImprisonmentKind where
  | simple
  | rigorous
  deriving DecidableEq, Repr

/-- Description of imprisonment required or permitted by an offence section. Under General
Clauses Act, 1897 s. 3(26), where an Act uses `"imprisonment"` without specifying simple or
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

/-- Unit of an imprisonment ceiling (kept in the statute's own unit without calendar conversion). -/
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

/-- Checks whether a positive fine `fineRs` satisfies the numeric bounds of `b`, AND when
`b.maxFineRs = none`, enforces PPC s. 63 (via General Clauses Act, 1897 s. 25) by requiring
`fineNotExcessive = true`. -/
def fineWithinBand (b : SentenceBand) (fineRs : Nat) (fineNotExcessive : Bool) : Bool :=
  decide (0 < fineRs) && decide (b.minFineRs ≤ fineRs) &&
    match b.maxFineRs with
    | none       => fineNotExcessive
    | some maxRs => decide (fineRs ≤ maxRs)

/-- Checks whether a concrete sentence `(term, kind, fineRs)` satisfies the statutory numeric,
description, mode, and (for uncapped fines) PPC s. 63 non-excessiveness band of `b`. A `0` entry
denotes an unimposed limb; zero sentences `(0, _, 0)` are universally rejected. (This checks the
statutory penalty band itself, not extrinsic trial/conviction preconditions.) -/
def sentenceWithinBand (b : SentenceBand) (term : Nat) (kind : ImprisonmentKind)
    (fineRs : Nat) (fineNotExcessive : Bool) : Bool :=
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

/-- **Zero-sentence rejection:** no statutory penalty band ever validates `(term = 0, fine = 0)`. -/
theorem sentenceWithinBand_rejects_zero (b : SentenceBand) (k : ImprisonmentKind) (ne : Bool) :
    sentenceWithinBand b 0 k 0 ne = false := by
  cases hm : b.mode <;>
    dsimp only [sentenceWithinBand, termWithinBand, fineWithinBand] <;>
    rw [hm] <;>
    rfl

/-- **Sentence-mode guards:** a `fineOnly` band rejects positive imprisonment; a `both` band
rejects omitting either limb; an `eitherOnly` band rejects combining positive imprisonment with a
positive fine. -/
theorem sentenceWithinBand_mode_guards (b : SentenceBand) (t f : Nat) (k : ImprisonmentKind)
    (ne : Bool) (ht : 0 < t) (hf : 0 < f) :
    (b.mode = .fineOnly → sentenceWithinBand b t k f ne = false) ∧
    (b.mode = .both → sentenceWithinBand b 0 k f ne = false ∧ sentenceWithinBand b t k 0 ne = false) ∧
    (b.mode = .eitherOnly → sentenceWithinBand b t k f ne = false) := by
  have ht0 : ¬ (t = 0) := fun h => Nat.lt_irrefl 0 (h ▸ ht)
  have hf0 : ¬ (f = 0) := fun h => Nat.lt_irrefl 0 (h ▸ hf)
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    dsimp only [sentenceWithinBand]
    rw [hm]
    show (decide (t = 0) && fineWithinBand b f ne) = false
    rw [decide_eq_false ht0]; rfl
  · intro hm
    refine ⟨?_, ?_⟩
    · dsimp only [sentenceWithinBand]
      rw [hm]
      show (termWithinBand b 0 k && fineWithinBand b f ne) = false
      rfl
    · dsimp only [sentenceWithinBand]
      rw [hm]
      show (termWithinBand b t k && fineWithinBand b 0 ne) = false
      exact z_and_false_right (termWithinBand b t k)
  · intro hm
    dsimp only [sentenceWithinBand]
    rw [hm]
    show ((termWithinBand b t k && decide (f = 0)) ||
          (decide (t = 0) && fineWithinBand b f ne)) = false
    rw [decide_eq_false hf0, decide_eq_false ht0, z_and_false_right]; rfl

/-- **Imprisonment-description guard:** a `simpleOnly` band rejects rigorous imprisonment, and a
`rigorousOnly` band rejects simple imprisonment. -/
theorem termWithinBand_kind_guards (b : SentenceBand) (t : Nat) :
    (b.reqKind = .simpleOnly → termWithinBand b t .rigorous = false) ∧
    (b.reqKind = .rigorousOnly → termWithinBand b t .simple = false) := by
  refine ⟨?_, ?_⟩
  · intro hk
    dsimp only [termWithinBand]
    rw [hk]
    exact z_and_false_right _
  · intro hk
    dsimp only [termWithinBand]
    rw [hk]
    exact z_and_false_right _

/-- **Uncapped-fine General Clauses Act s. 25 / PPC s. 63 guard:** when a statute expresses no
numeric upper rupee ceiling (`maxFineRs = none`), a positive fine `≥ minFineRs` satisfies the
band **if and only if** it is not excessive under PPC s. 63 (`fineNotExcessive = true`), and any
excessive fine (`fineNotExcessive = false`) is rejected! -/
theorem fineWithinBand_uncapped (b : SentenceBand) (f : Nat)
    (hnone : b.maxFineRs = none) (hpos : 0 < f) (hmin : b.minFineRs ≤ f) :
    fineWithinBand b f true = true ∧ fineWithinBand b f false = false := by
  refine ⟨?_, ?_⟩
  · dsimp only [fineWithinBand]
    rw [hnone, decide_eq_true hpos, decide_eq_true hmin]
    rfl
  · dsimp only [fineWithinBand]
    rw [hnone, decide_eq_true hpos, decide_eq_true hmin]
    rfl

/-! ## 1. Dekkhan Agriculturists' Relief Act, 1879 (Act No. XVII of 1879) -/

def dekkhanExtentText : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 1 and fn. 1"
    pdfFile := dekkhanPdf
    pdfPage := 6
    verbatim := "This section and sections 11, 56, 60 and 62 extend to the whole of Pakistan. The rest of this Act may, from time to time, be extended wholly or in part by the Provincial Government of West Pakistan to any part or parts of Sindh, or by the Federal Government to any part or parts of the Karachi Division. | It has also been extended to the Leased Areas of Balochistan, see the Leased Areas (Laws) Order, 1950 (G.G.O. 3 of 1950); and also applied in the Federated Areas of Balochistan, see Gazette of India, 1937, Pt. I, p. 1499. Ss. 2, 3 and 11 (ss. 2 and 11 subject to modifications) have been applied to Balochistan under ss. 5 and 5A of the Scheduled Districts Act, 1874 (14 of 1874), see Gazette of India, 1935, Pt. II-A, p.4. This Act has been amended in its application to the Province of Sindh by the Sindh Act No. 17 of 1975, s. 3 and 2nd Sch." }

/-- Territorial zones relevant to s. 1 and fn. 1 of the Dekkhan Agriculturists' Relief Act, 1879.
Distinguishes s. 1's statutory extension power (`"wholly or in part"`, per-section notification)
for Sindh (amended by Sindh Act XVII of 1975) and Karachi Division from the historical Balochistan
and Leased/Federated Areas extensions recorded in fn. 1 on PDF p. 6. -/
inductive DekkhanTerritory where
  | sindh
  | karachiDivision
  | balochistanScheduledDistricts
  | balochistanLeasedOrFederatedAreas
  | otherPakistan
  deriving DecidableEq, Repr

/-- Numbered sections explicitly repealed in the printed Pakistan Code PDF of the Dekkhan
Agriculturists' Relief Act, 1879 (ss. 8, 9, 14, 15, 19, 73; among lettered sections, ss. 2A and
48A are likewise repealed). -/
def dekkhanSectionRepealed (secNo : Nat) : Bool :=
  secNo == 8 || secNo == 9 || secNo == 14 || secNo == 15 || secNo == 19 || secNo == 73

/-- Section 1: sections directly extended to the whole of Pakistan by the text of s. 1 itself. -/
def dekkhanSectionDirectAllPakistan (secNo : Nat) : Bool :=
  secNo == 1 || secNo == 11 || secNo == 56 || secNo == 60 || secNo == 62

/-- Section 1 & fn. 1: whether numbered section `secNo` (`1..76`) is operative in `terr`:
* Repealed sections (including s. 19, PDF p. 14) and out-of-range section numbers return `false`;
* Sections 1, 11, 56, 60, and 62 extend to the whole of Pakistan by s. 1;
* For Sindh and Karachi Division, the rest of the Act operates only insofar as the specific
  section has been extended by notification (`sectionExtendedByNotification = true`, reflecting
  s. 1's `"wholly or in part"` power; note provincial amendments in Sindh by Sindh Act XVII of 1975);
* For Balochistan (fn. 1), ss. 2, 3, and 11 (ss. 2 and 11 subject to modifications) were applied
  under ss. 5 and 5A of the Scheduled Districts Act, 1874, and the Act was extended to the Leased
  Areas (G.G.O. 3 of 1950) and applied in the Federated Areas of Balochistan. -/
def dekkhanSectionOperative (secNo : Nat) (terr : DekkhanTerritory)
    (sectionExtendedByNotification : Bool) : Bool :=
  if secNo == 0 || 76 < secNo || dekkhanSectionRepealed secNo then
    false
  else if dekkhanSectionDirectAllPakistan secNo then
    true
  else
    match terr with
    | .sindh | .karachiDivision => sectionExtendedByNotification
    | .balochistanScheduledDistricts =>
        secNo == 2 || secNo == 3 || sectionExtendedByNotification
    | .balochistanLeasedOrFederatedAreas => true
    | .otherPakistan => false

def dekkhanJurisdictionP7Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 3(a)"
    pdfFile := dekkhanPdf
    pdfPage := 7
    verbatim := "3. Application of this Chapter. The provisions of this Chapter shall apply to- (a) suits for an account, whatever be the amount or value of the subject-matter thereof, instituted * * * by an agriculturist in the Court of a Subordinate Judge under the provisions hereinafter contained, and" }

def dekkhanJurisdictionP8Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "ss. 3(b)(1)-(3), 4"
    pdfFile := dekkhanPdf
    pdfPage := 8
    verbatim := "(1) when such suits are heard by Subordinate Judges of the first class and the subject-matter thereof does not exceed in amount or value five hundred rupees, or (2) when such suits are heard by Subordinate Judges of the second class and the subject matter thereof does not exceed in amount or value one hundred rupees, or (3) when such suits are heard by Subordinate Judges of the second class and the subject-matter thereof exceeds one hundred rupees, but does not exceed five hundred rupees, in amount or value, and the parties to the suits agree that such provisions shall apply thereto. | 4. Certain suits to be instituted in Courts of first class Subordinate Judges. Where a Subordinate Judge of the first class and a Subordinate Judge of the second class have ordinary jurisdiction in the same local area, every suit referred to in section 3, clause (b), and instituted in such local area, shall, if the amount or value of the subject-matter of such suits exceeds one hundred rupees and does not exceed five hundred rupees, be instituted in the Court of the Subordinate Judge of the first class." }

/-- Class of Subordinate Judge hearing a Chapter II suit under ss. 3–4. -/
inductive SubJudgeClass where
  | firstClass
  | secondClass
  deriving DecidableEq, Repr

/-- Kind of Chapter II suit under s. 3. -/
inductive DekkhanChIISuit where
  | accountByAgriculturist
  | clauseB
  deriving DecidableEq, Repr

/-- Section 3: whether Chapter II applies to a suit of `valueRs` heard by a Subordinate Judge of
class `cls` (with `partiesAgree` for the s. 3(b)(3) Rs. 101–500 consent tier). -/
def dekkhanChapterIIApplies (suit : DekkhanChIISuit) (cls : SubJudgeClass) (valueRs : Nat)
    (partiesAgree : Bool) : Bool :=
  match suit with
  | .accountByAgriculturist => true
  | .clauseB =>
    match cls with
    | .firstClass  => decide (valueRs ≤ 500)
    | .secondClass =>
        decide (valueRs ≤ 100) ||
        (decide (100 < valueRs) && decide (valueRs ≤ 500) && partiesAgree)

/-- Section 4: where both first-class and second-class Subordinate Judges have ordinary
jurisdiction in the same local area, every s. 3(b) suit valued strictly above Rs. 100 and at most
Rs. 500 MUST be instituted in the first-class Subordinate Judge's Court. -/
def dekkhanMustInstituteFirstClass (concurrentJurisdiction : Bool) (valueRs : Nat) : Bool :=
  concurrentJurisdiction && decide (100 < valueRs) && decide (valueRs ≤ 500)

/-- **Dekkhan ss. 1, 3, 4 exact pecuniary thresholds, fn. 1 Balochistan extensions, repeal guard,
and per-section notification split.** -/
theorem dekkhan_extent_and_jurisdiction :
    dekkhanSectionOperative 11 .otherPakistan false = true ∧
    dekkhanSectionOperative 21 .otherPakistan false = false ∧
    dekkhanSectionOperative 21 .sindh false = false ∧
    dekkhanSectionOperative 21 .sindh true = true ∧
    dekkhanSectionOperative 19 .sindh true = false ∧
    dekkhanSectionOperative 3 .balochistanScheduledDistricts false = true ∧
    dekkhanSectionOperative 21 .balochistanLeasedOrFederatedAreas false = true ∧
    dekkhanChapterIIApplies .accountByAgriculturist .secondClass 100000 false = true ∧
    dekkhanChapterIIApplies .clauseB .firstClass 500 false = true ∧
    dekkhanChapterIIApplies .clauseB .firstClass 501 false = false ∧
    dekkhanChapterIIApplies .clauseB .secondClass 100 false = true ∧
    dekkhanChapterIIApplies .clauseB .secondClass 101 false = false ∧
    dekkhanChapterIIApplies .clauseB .secondClass 101 true = true ∧
    dekkhanChapterIIApplies .clauseB .secondClass 500 true = true ∧
    dekkhanChapterIIApplies .clauseB .secondClass 501 true = false ∧
    dekkhanMustInstituteFirstClass true 100 = false ∧
    dekkhanMustInstituteFirstClass true 101 = true ∧
    dekkhanMustInstituteFirstClass true 500 = true ∧
    dekkhanMustInstituteFirstClass true 501 = false := by
  decide +kernel

def dekkhanS10AText : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 10A and provisos"
    pdfFile := dekkhanPdf
    pdfPage := 9
    verbatim := "Whenever it is alleged at any stage of any suit or proceeding to which an agriculturist is a party that any transaction in issue entered into by such agriculturist or the person, if any, through whom he claims was a transaction of such a nature that the rights and liabilities of the parties thereunder are triable wholly or in part under this Chapter, the Court shall, notwithstanding anything contained in section 92 of the Evidence Act, 1872 (I of 1872), or in section 49 of the Registration Act, 1908 (XVI of 1908) or in any other law for the time being in force, have power to inquire into and determine the real nature of such transaction and decide such suit or proceeding in accordance with such determination and shall be at liberty, notwithstanding anything contained in any law as aforesaid, to admit evidence of any oral agreement or statement or unregistered documents with a view to such determination and decision: Provided that such agriculturist or the person, if any, through whom he claims was an agriculturist at the time of such transaction: Provided further that nothing in this section shall be deemed to apply to any suit to which a bona fide transferee for value without notice of the real nature of such transaction or his representative is a party where such transferee or representative holds under a registered deed executed more than twelve years before the institution of such suit." }

/-- Section 10A: power to reopen the real nature of a transaction (and admit oral/unregistered
evidence notwithstanding Evidence Act s. 92 / Registration Act s. 49) requires:
1. An agriculturist is a party to the suit or proceeding (`agriculturistIsParty`);
2. It is alleged that a transaction in issue entered into by him (or predecessor) is triable
   wholly or in part under Chapter III (`allegesChIIITransaction`);
3. That agriculturist (or predecessor) was an agriculturist at the time of the transaction
   (`agriculturistAtTxn`, First Proviso); and
4. The Second Proviso does NOT bar the suit — i.e. not a suit to which a bona fide transferee
   for value without notice (or his representative) is a party holding under a registered deed
   executed **strictly more than 12 calendar years** before institution of the suit
   (`strictlyAfterCalendarUnits deedToSuit 12`). -/
def dekkhanS10AApplies
    (agriculturistIsParty allegesChIIITransaction agriculturistAtTxn
     bonaFideTransfereeOrRepForValueWithoutNotice registeredDeed : Bool)
    (deedToSuit : CalendarElapsed) : Bool :=
  agriculturistIsParty && allegesChIIITransaction && agriculturistAtTxn &&
  !(bonaFideTransfereeOrRepForValueWithoutNotice && registeredDeed &&
    strictlyAfterCalendarUnits deedToSuit 12)

/-- **Section 10A party/allegation gates and exact 12-year registered-deed transferee shield:**
s. 10A fails when no party is an agriculturist or no Chapter III transaction is alleged; at
exactly 12 years `(12, 0)` s. 10A still applies, while at 12 years + 1 day `(12, 1)` the bona fide
transferee (or representative) for value without notice holding under a registered deed is shielded. -/
theorem dekkhan_s10A_twelve_year_shield :
    dekkhanS10AApplies false true true false false ⟨true, 1, 0⟩ = false ∧
    dekkhanS10AApplies true false true false false ⟨true, 1, 0⟩ = false ∧
    dekkhanS10AApplies true true false false false ⟨true, 1, 0⟩ = false ∧
    dekkhanS10AApplies true true true true true ⟨true, 12, 0⟩ = true ∧
    dekkhanS10AApplies true true true true true ⟨true, 12, 1⟩ = false := by
  decide +kernel

def dekkhanS13P11Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 13(a)-(b)"
    pdfFile := dekkhanPdf
    pdfPage := 11
    verbatim := "open the account between the parties from the commencement of the transactions and take that account according to the following rules (that is to say):___ (a) separate accounts of principal and interest shall be taken: (b) in the account of principal there shall be debited to the debtor such money as may from time to time have been actually received by him or on his account from the creditor, and the price of goods, if any, sold to him by the creditor, as part of the transactions:" }

def dekkhanS13P12Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 13(d), (e), (f), (g)"
    pdfFile := dekkhanPdf
    pdfPage := 12
    verbatim := "(d) in the account of principal there shall not be debited to the debtor any accumulated interest which has been converted into principal at any statement or settlement of account or by any contract made in the course of the transactions, unless the Court, for, reasons to be recorded by it in writing, deems such debit to be reasonable: (e) in the account of interest there shall be debited to the debtor, monthly, simple interest on the balance of principal for the time being outstanding, at the rate allowed by the Court as hereinafter provided: (f) all money paid by or on account of the debtor to the creditor or on his account, and all profits, service or other advantages of every description, received by the creditor in the course of the transactions (estimated, if necessary, at such money-value as the Court in its discretion, or with the aid of arbitrators appointed by it, may determine), shall be credited first in the account of interest; and when any payment is more than sufficient to discharge the balance of interest due at the time it is made, the residue of such payment shall be credited to the debtor in the account of principal: (g) the accounts of principal and interest shall be made up to the date of instituting the suit, and the aggregate of the balances (if any) appearing due on both such accounts against the debtor on that date shall be deemed to be the amount due at that date, except when the balance appearing due on the interest-account exceed that appearing due on the principal-account, in which case double the latter balance shall be deemed to be the amount then due." }

/-- Section 13(f): single payment appropriation step — credit `payment` first against
`interestBal`, and apply any surplus `payment - interestBal` to reduce `principalBal`. Returns
`(newPrincipalBal, newInterestBal)`. -/
def dekkhanApplyPayment (principalBal interestBal payment : Nat) : Nat × Nat :=
  if payment ≤ interestBal then
    (principalBal, interestBal - payment)
  else
    (principalBal - (payment - interestBal), 0)

/-- Section 13(g): balance-based damdupat on the date of instituting the suit — if the interest
balance exceeds the principal balance, double the principal balance is deemed due; otherwise the
sum of the two balances is due. -/
def dekkhanDamdupatDue (principalBal interestBal : Nat) : Nat :=
  if principalBal < interestBal then 2 * principalBal else principalBal + interestBal

/-- **Section 13(f) payment-appropriation conservation:** whenever a payment does not exceed the
combined principal and interest balances, the post-payment balances plus the payment equal the
pre-payment total. -/
theorem dekkhanApplyPayment_conserves (p i pay : Nat) (h : pay ≤ p + i) :
    (dekkhanApplyPayment p i pay).1 + (dekkhanApplyPayment p i pay).2 + pay = p + i := by
  dsimp only [dekkhanApplyPayment]
  by_cases hpi : pay ≤ i
  · rw [if_pos hpi]
    show p + (i - pay) + pay = p + i
    rw [Nat.add_assoc, Statutes.z_sub_add_cancel hpi]
  · rw [if_neg hpi]
    show p - (pay - i) + 0 + pay = p + i
    have hip : i ≤ pay := Nat.le_of_lt (Nat.lt_of_not_ge hpi)
    have hrem : pay - i ≤ p := by
      have hsum : (pay - i) + i ≤ p + i := by
        rw [Statutes.z_sub_add_cancel hip]; exact h
      exact Statutes.z_le_of_add_le_add_right hsum
    rw [Nat.add_zero]
    have hsplit : p - (pay - i) + pay = p - (pay - i) + ((pay - i) + i) := by
      rw [Statutes.z_sub_add_cancel hip]
    rw [hsplit, ← Nat.add_assoc, Statutes.z_sub_add_cancel hrem]

/-- **Section 13(g) exact damdupat form and universal upper bound:** the amount deemed due on the
date of suit equals `principalBal + min principalBal interestBal`, and never exceeds
`2 * principalBal`. -/
theorem dekkhanDamdupatDue_bounds (p i : Nat) :
    dekkhanDamdupatDue p i = p + min p i ∧ dekkhanDamdupatDue p i ≤ 2 * p := by
  dsimp only [dekkhanDamdupatDue]
  have h2p : 2 * p = p + p := by
    rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
  by_cases hlt : p < i
  · rw [if_pos hlt]
    have hle : p ≤ i := Nat.le_of_lt hlt
    rw [z_min_eq_left hle, h2p]
    exact ⟨rfl, Nat.le_refl (p + p)⟩
  · rw [if_neg hlt]
    have hle : i ≤ p := Nat.le_of_not_lt hlt
    rw [z_min_eq_right hle, h2p]
    exact ⟨rfl, Nat.add_le_add_left hle p⟩

def dekkhanS15AText : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 15A"
    pdfFile := dekkhanPdf
    pdfPage := 12
    verbatim := "15A. Mortgagor entitled to decree for redemption through time fixed by mortgage has not arrived or debt has not been paid. In a suit of the description mentioned in section 3, clause (z), the Court shall not refuse to pass a decree for redemption merely on the ground that the time fixed for the payment of the principal of the mortgage-money has not arrived, or on the ground that the mortgage-debt has not been completely discharged, or on both." }

def dekkhanS15AAText : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "ss. 15AA, 15B(2)"
    pdfFile := dekkhanPdf
    pdfPage := 13
    verbatim := "15AA. Power of Court to name some future date for payment by the mortgagor. So far as it may be consistent with the provisions of this Act every decree for redemption or foreclosure of any mortgage, and every decree or order for the sale of any mortgaged property made at the instance of a mortgagee thereof, shall name such future day, not being less than six months after the date of such decree, as the Court may think reasonable for the payment by the mortgagor of the money payable under the decree, and no such foreclosure shall be made absolute nor shall any such sale take place before the day so named. | (2) If a sum payable under any such direction is not paid when due, the Court shall, except for reasons to be recorded by it in writing, instead of making an order for the sale of the entire property mortgaged or for foreclosure, order the sale of such portion only of the property as it may think necessary for the realisation of that sum." }

/-- Section 15AA: the future payment date named in a redemption, foreclosure, or mortgage-sale
decree must be **not less than 6 completed calendar months** after the decree date
(`atLeastCalendarUnits decreeToNamed 6`), rejecting partial intervals such as `Jan 31 → Jul 1`
(`(5, 1)`). -/
def dekkhanS15AADateValid (decreeToNamed : CalendarElapsed) : Bool :=
  atLeastCalendarUnits decreeToNamed 6

/-- Section 15AA necessary temporal floor: checks ONLY that the decree named a future payment day
at least 6 completed calendar months after the decree AND that `action` is on or after that named
day (`namedToAction.onOrAfterTrigger`). Meeting this floor is **necessary**, NOT positive
authorization to foreclose or sell (e.g. if the mortgagor has paid, or where a s. 15B instalment
order and partial-sale direction apply!). -/
def dekkhanS15AAMinimumPeriodMet (decreeToNamed namedToAction : CalendarElapsed) : Bool :=
  dekkhanS15AADateValid decreeToNamed && namedToAction.onOrAfterTrigger

/-- **Section 15AA 6-month minimum redemption floor:** whenever the s. 15AA floor is met, the
named future payment date lies at least 6 completed calendar months after the decree (and partial
intervals such as `Jan 31 → Jul 1`, `(5, 1)`, fail). -/
theorem dekkhan_s15AA_six_month_floor (d n : CalendarElapsed) :
    (dekkhanS15AAMinimumPeriodMet d n = true → 6 ≤ d.completedUnits) ∧
    dekkhanS15AAMinimumPeriodMet ⟨true, 5, 1⟩ ⟨true, 0, 0⟩ = false ∧
    dekkhanS15AAMinimumPeriodMet ⟨true, 6, 0⟩ ⟨true, 0, 0⟩ = true ∧
    dekkhanS15AAMinimumPeriodMet ⟨true, 6, 0⟩ ⟨false, 0, 1⟩ = false := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro h
  have hd : atLeastCalendarUnits d 6 = true := z_and_left h
  exact of_decide_eq_true (z_and_right hd)

def dekkhanDepositText : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 18"
    pdfFile := dekkhanPdf
    pdfPage := 14
    verbatim := "18. Payment into Court in cases under section 16. The plaintiff in any suit instituted under section 16 may at any stage of such suit deposit in Court such sum of money as he considers a satisfaction in full of the defendant’s claim against him. Notice of the deposit shall be given by the Court to the defendant, and the amount of the deposit shall (unless the Court otherwise directs) be paid to the defendant on his application. No interest shall be allowed to the defendant on any sum so deposited from the date of the receipt of such notice, whether the sum deposited be in full of the claim or fall short thereof." }

/-- Section 18: on a court deposit in a s. 16 account suit, interest on the deposited sum ceases
from `noticeReceiptDay` (the date the defendant receives notice of the deposit), not the earlier
deposit date — whether full or partial. -/
def dekkhanDepositInterestStopped (noticeReceiptDay evalDay : Nat) : Bool :=
  decide (noticeReceiptDay ≤ evalDay)

def dekkhanArrestAttachmentP15Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "ss. 21, 22, 22A"
    pdfFile := dekkhanPdf
    pdfPage := 15
    verbatim := "21. Arrest and imprisonment in execution of decree for money abolished. No agriculturist shall be arrested or imprisoned in execution of a decree for money lpassed whether before or after this Act comes into force. | Immoveable property belonging to an agriculturist * * *shall not be attached or sold in execution of any decree or order passsed whether before or after this Act comes into force, unless it has been specifically mortgaged for the repayment of the debt to which such decree or order relates, and the security still subsists. For the purposes of any such attachment or sale as aforesaid, standing crops shall be deemed to be moveable property. | direct the Collector to take possession, for any period not exceeding seven years, of any such property of the judgment-debtor to the possession of which he is entitled, and which, in the opinion of the Collector, is not required for his support and the support of the members of his family dependent on him, | 22A. Power of Collector to set aside sale.-(1) When any immoveable property belonging to an agriculturist has been sold by public auction under the provisions of section 325 of the 8Code of Civil Procedure (XIV of 1882), the sale may within thirty days from the date of the auction be set aside by the Collector, if he considers the price bid by the purchaser to be inadequate." }

def dekkhanProduceAndCoopP29Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "ss. 73A, 74, 74A"
    pdfFile := dekkhanPdf
    pdfPage := 29
    verbatim := "While any such order continues in force in respect of any immoveable property, agricultural produce grown on that property shall not be attached or sold in execution of a decree passed whether before or after this Act comes into force, and shall not vest in the receiver appointed in any insolvencyproceedings. | 74. Civil procedure Code to apply in Subordinate Judge’s Courts. Except in so far as it is inconsistent with this Act, the 9Code of Civil Procedure (X of 1877) shall apply in all suits and proceedings before Subordinate Judges under this Act. | 74A. Co-operative Credit Societies. Except section 2 and section 21, the provisions of this Act shall not apply to any matter to or in which any society registered under the 11Co-operative Credit Societies Act, 1904 (X of 1904), is a party." }

def cpcS56WomenArrestOverlayText : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "s. 56"
    pdfFile := cpcPdf
    pdfPage := 30
    verbatim := "56. Prohibition of arrest or detention of women in execution of decree for money. Notwithstanding anything in this Part, the Court shall not order the arrest or detention in the * prison of a women in execution of a decree for the payment of money." }

def cpcS60AgriExemptOverlayText : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "s. 60(1)(b)-(c)"
    pdfFile := cpcPdf
    pdfPage := 31
    verbatim := "(b) tools of artisans, and, where the judgment-debtor is an agriculturist, his implements of husbandry and such cattle and seed-grain as may, in the opinion of the Court, be necessary to enable him to earn his livelihood as such, and such portion of agricultural produce or of any class of agricultural produce as may have been declared to be free from liability under the provisions of the next following section; (c) houses and other buildings (with the materials and the sites thereof and the land immediately appurtenant thereto and necessary for their enjoyment) belonging to an agriculturist and occupied by him ;" }

def cpcS61ProduceExemptOverlayText : StatutoryText :=
  { act := "Code of Civil Procedure, 1908 (V of 1908)"
    citation := "s. 61"
    pdfFile := cpcPdf
    pdfPage := 34
    verbatim := "61. Partial exemption of agricultural produce. The Provincial Government * * * may, by general or special order published in the official Gazette, declare that such portion of agricultural produce, or of any class of agricultural produce, as may appear to the Provincial Government to be necessary for the purpose of providing until the next harvest for the due cultivation of the land and for the support of the judgment-debtor and his family, shall, in the case of all agriculturists or of any class of agriculturists, be exempted from liability to attachment or sale in execution of a decree." }

/-- Kind of asset targeted in execution against an agriculturist under ss. 22 & 73A. -/
inductive DekkhanAssetKind where
  | immoveableProperty
  | standingCropsOrProduce
  deriving DecidableEq, Repr

/-- Section 21 (with s. 74A): checks **ONLY** whether Dekkhan Act s. 21 does NOT itself bar
arrest or imprisonment in execution of a money decree (s. 21 bars arrest of an agriculturist even
when a registered Co-operative Credit Society is a party, per s. 74A).
**Crucial scope boundary:** returning `true` does **NOT** declare arrest positively lawful —
independent bars remain in force via s. 74, including CPC, 1908 s. 56 (absolute prohibition on
arresting or detaining women in execution of a money decree) and W.P. Relief of Indebtedness
Ordinance, 1960 s. 5. -/
def dekkhanSec21DoesNotBarArrest (isAgriculturist isMoneyDecree : Bool) : Bool :=
  !(isAgriculturist && isMoneyDecree)

/-- Sections 22, 73A, and 74A: checks **ONLY** whether Dekkhan Act ss. 22 & 73A do NOT themselves
bar attachment/sale of an asset in decree execution:
* If a registered Co-operative Credit Society is a party, ss. 22 & 73A do not apply (s. 74A);
* Otherwise, immoveable property of an agriculturist is barred unless specifically mortgaged for
  that debt and the security still subsists; standing crops are deemed moveable under s. 22,
  unless grown on property reserved for family support under s. 73A.
**Crucial scope boundary:** returning `true` does **NOT** declare attachment positively lawful —
independent CPC exemptions remain in force via s. 74, including CPC s. 60(1)(c) (an
agriculturist's own occupied house/building and appurtenant land, even against a co-op money
decree) and CPC ss. 60(1)(b) & 61 (implements of husbandry, necessary cattle/seed-grain, and
agricultural produce exempted by Provincial Government Gazette order even off s. 73A reserved
land). -/
def dekkhanSec22And73ADoesNotBarAttachment (isAgriculturist isCoopSocietyParty : Bool)
    (asset : DekkhanAssetKind)
    (specificallyMortgaged securitySubsists onReservedSupportLand : Bool) : Bool :=
  if !isAgriculturist || isCoopSocietyParty then
    true
  else
    match asset with
    | .immoveableProperty     => specificallyMortgaged && securitySubsists
    | .standingCropsOrProduce => !onReservedSupportLand

/-- Section 22 para 2: Collector possession of surplus immoveable property is capped at 7 calendar
years (`withinCalendarUnits span 7`) and excluded for property needed for the support of the
debtor and dependent family. -/
def dekkhanS22CollectorPossessionWithinLimits (requiredForSupport : Bool)
    (span : CalendarElapsed) : Bool :=
  !requiredForSupport && positiveCalendarSpan span && withinCalendarUnits span 7

/-- Section 22A(1): Collector may set aside an auction sale of an agriculturist's immoveable
property for inadequate price within 30 days of the auction date. -/
def dekkhanAuctionSetAsideTimely (auctionDay setAsideDay : Nat) (priceInadequate : Bool) : Bool :=
  priceInadequate && withinWindow auctionDay setAsideDay 30

/-- **Dekkhan ss. 21, 22, 22A, 73A, 74A execution bars and exact bounds (without converting
absence of a Dekkhan bar into positive arrest/attachment authority over CPC ss. 56, 60–61).** -/
theorem dekkhan_execution_shields :
    dekkhanSec21DoesNotBarArrest true true = false ∧
    dekkhanSec21DoesNotBarArrest false true = true ∧
    dekkhanSec22And73ADoesNotBarAttachment true false .immoveableProperty false false false = false ∧
    dekkhanSec22And73ADoesNotBarAttachment true false .immoveableProperty true false false = false ∧
    dekkhanSec22And73ADoesNotBarAttachment true false .immoveableProperty true true false = true ∧
    dekkhanSec22And73ADoesNotBarAttachment true true .immoveableProperty false false false = true ∧
    dekkhanSec22And73ADoesNotBarAttachment true false .standingCropsOrProduce false false false = true ∧
    dekkhanSec22And73ADoesNotBarAttachment true false .standingCropsOrProduce false false true = false ∧
    dekkhanS22CollectorPossessionWithinLimits false ⟨true, 7, 0⟩ = true ∧
    dekkhanS22CollectorPossessionWithinLimits false ⟨true, 7, 1⟩ = false ∧
    dekkhanS22CollectorPossessionWithinLimits true ⟨true, 3, 0⟩ = false ∧
    dekkhanAuctionSetAsideTimely 10 40 true = true ∧
    dekkhanAuctionSetAsideTimely 10 41 true = false ∧
    dekkhanAuctionSetAsideTimely 10 20 false = false := by
  decide +kernel

def dekkhanInsolvencyP15Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 24 (opening)"
    pdfFile := dekkhanPdf
    pdfPage := 15
    verbatim := "24. Subordinate Judges to have jurisdiction in agriculturists’ cases. Every Subordinate Judge shall have the powers conferred by sections 344 to 359 (both inclusive) of the Code of Civil Procedure, as modified by the provisions next hereinafter contained, for the purpose of dealing with applications under the 10Code of Civil Procedure (X of 1877) or under this Act to have agriculturists" }

def dekkhanInsolvencyP16Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "ss. 24 (closing), 25, 27, 29"
    pdfFile := dekkhanPdf
    pdfPage := 16
    verbatim := "residing within the local limits of his ordinary jurisdiction declared insolvent and proceedings, taken under orders passed under the second clause of section 19; and, except as provided in Chapter VII of this Act, no such application or proceeding shall be dealt with by any other Court. | 25. Agriculturists may apply for adjudication in cases not provided for by Code. Any agriculturist whose debts (if any) amount to fifty rupees or upwards may apply to any Subordinate Judge within the local limits of whose ordinary jurisdiction he resides to be declared an insolvent, though he has not been arrested or imprisoned, and though no order of attachment has issued against his property, in execution of a decree. | 27. Receiver. No person other than the nazir of the Court shall be appointed as receiver, and no receiver shall be entitled to commission. | 29. Immoveable property not to vest in receiver, but may be managed for benefit of creditors. No immoveable property of the insolvent shall vest in the receiver; but the Court, on application or of its own motion, may direct the Collector to take into his possession, for any period not exceeding seven years from the date on which the receiver has been appointed, any immoveable property to the possession of which the insolvent is entitled, and which, in the opinion of the Collector, is not required for the support of the insolvent and the members of his family dependent on him, | Nothing in this section shall authorise the Court to direct the Collector to take into his possession any houses or other buildings belonging to and occupied by an agriculturist." }

def dekkhanInsolvencyP17Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 30"
    pdfFile := dekkhanPdf
    pdfPage := 17
    verbatim := "30. Secured debts. When any scheduled debt is secured by a mortgage of any portion of the insolvent’s immoveable property, the Court, lon application or of its own motion, may direct the Collector, if he can obtain a premium equal to the amount of such debt by letting such property for a term not exceeding twenty years, to let such property, and if he cannot so obtain such premium, to sell such property under section 325 of the 2Code of Civil Procedure (X of 1877). Where property is let under this section the premium shall be applied to the payment of the debt, and the rent, if any, shall for a period of seven years from the date of such letting be paid to the receiver and thereafter to the insolvent or his representative in interest." }

/-- Section 25: special application eligibility for an agriculturist with debts `≥ Rs. 50` to
apply for insolvency adjudication even without prior arrest or execution attachment. (This is
special-application eligibility under s. 25, NOT the sole adjudication test: under s. 26 the Court
determines actual insolvent circumstances and also entertains proper CPC applications.)
Note primary-source drafting anomalies: ss. 20 & 24 still cite repealed s. 19, and s. 28 still
cites `"sections 12 to 15, both inclusive"` (a range containing repealed ss. 14–15 alongside live
ss. 12–13A). -/
def dekkhanS25SpecialApplicationEligible (isAgriculturist : Bool) (totalDebtsRs : Nat) : Bool :=
  isAgriculturist && decide (50 ≤ totalDebtsRs)

def dekkhanReceiverLawful (isCourtNazir : Bool) (commissionRs : Nat) : Bool :=
  isCourtNazir && decide (commissionRs = 0)

/-- Section 29: Collector possession of surplus immoveable property (excluding property needed for
support and houses/buildings belonging to and occupied by the agriculturist) may not extend beyond
**7 calendar years from the date on which the receiver has been appointed** — NOT 7 years from a
later management order! -/
def dekkhanS29MgmtWithinLimits (requiredForSupport isOccupiedHouse : Bool)
    (receiverToMgmtStart receiverToMgmtEnd : CalendarElapsed) : Bool :=
  !requiredForSupport && !isOccupiedHouse &&
  calendarSpanLt receiverToMgmtStart receiverToMgmtEnd &&
  withinCalendarUnits receiverToMgmtEnd 7

/-- Section 30: secured-debt letting requires a premium **strictly equal to the amount of the
debt** (`premiumRs = debtRs` — balance disposition in para 3 applies only to *sale* proceeds, not
letting premiums) for a positive term not exceeding 20 calendar years. -/
def dekkhanS30LettingLawful (debtRs premiumRs : Nat) (termYears : CalendarElapsed) : Bool :=
  decide (premiumRs = debtRs) && positiveCalendarSpan termYears &&
  withinCalendarUnits termYears 20

inductive DekkhanRentPayee where
  | receiver
  | insolventOrRepresentative
  deriving DecidableEq, Repr

/-- Section 30 para 2: rent from letting under s. 30 goes to the receiver for 7 calendar years
from the date of letting (`withinCalendarUnits elapsedSinceLetting 7`), and thereafter to the
insolvent or his representative in interest. -/
def dekkhanS30RentPayee (elapsedSinceLetting : CalendarElapsed) : DekkhanRentPayee :=
  if withinCalendarUnits elapsedSinceLetting 7 then .receiver else .insolventOrRepresentative

/-- **Dekkhan Chapter IV insolvency application threshold, nazir-only rule, s. 29 7-year-from-
receiver-appointment cap, and s. 30 exact-premium / 20-yr / 7-yr bounds.** -/
theorem dekkhan_insolvency_rules :
    dekkhanS25SpecialApplicationEligible true 49 = false ∧
    dekkhanS25SpecialApplicationEligible true 50 = true ∧
    dekkhanS25SpecialApplicationEligible false 500 = false ∧
    dekkhanReceiverLawful true 0 = true ∧
    dekkhanReceiverLawful true 1 = false ∧
    dekkhanReceiverLawful false 0 = false ∧
    dekkhanS29MgmtWithinLimits false false ⟨true, 0, 0⟩ ⟨true, 7, 0⟩ = true ∧
    dekkhanS29MgmtWithinLimits false false ⟨true, 4, 0⟩ ⟨true, 7, 0⟩ = true ∧
    dekkhanS29MgmtWithinLimits false false ⟨true, 4, 0⟩ ⟨true, 11, 0⟩ = false ∧
    dekkhanS29MgmtWithinLimits false false ⟨true, 0, 0⟩ ⟨true, 7, 1⟩ = false ∧
    dekkhanS29MgmtWithinLimits false true ⟨true, 0, 0⟩ ⟨true, 1, 0⟩ = false ∧
    dekkhanS30LettingLawful 1000 1000 ⟨true, 20, 0⟩ = true ∧
    dekkhanS30LettingLawful 1000 1500 ⟨true, 20, 0⟩ = false ∧
    dekkhanS30LettingLawful 1000 999 ⟨true, 20, 0⟩ = false ∧
    dekkhanS30LettingLawful 1000 1000 ⟨true, 20, 1⟩ = false ∧
    dekkhanS30RentPayee ⟨true, 7, 0⟩ = .receiver ∧
    dekkhanS30RentPayee ⟨true, 7, 1⟩ = .insolventOrRepresentative := by
  decide +kernel

def dekkhanVillageMunsifP17Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "ss. 34, 35"
    pdfFile := dekkhanPdf
    pdfPage := 17
    verbatim := "34. Appointment of Village-munsifs. The Provincial Government may, from time to time, appoint any patel of a village or any other person possessing local influence in a village to be a Village-munsif for such village or for such village and for any other villages the sites of which are situate in the same district not more than two miles from the site of such village, and may cancel any such appointment. | 35. Suits triable by them. Every Village-munsif so appointed shall take cognizance of suits of the description mentioned in section 3, clauses (w) and (x), when the subject-matter thereof does not exceed twenty-five rupees in amount or value, and all the defendants at the time of the commencement of the suit actually and voluntarily reside or carry on business or personally work for gain within the local area for which such Village-munsif is appointed." }

def dekkhanVillageMunsifAndConcilP18Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "ss. 35 proviso, 36, 38"
    pdfFile := dekkhanPdf
    pdfPage := 18
    verbatim := "Provided also that no Village-munsif shall try any suit to or in which he is a party or is personally interested, or shall adjudicate upon any proceeding connected with or arising out of such suit. | 36. District Judge’s power of revision. The District Judge may, on a petition being presented within thirty days from the date of any decree or order of a Village-munsif by any party deeming himself aggrieved by such decree or order, set aside such decree or order | 38. Appointment of Conciliators. The Provincial Govemment may, from time to time, appoint any person other than an officer of Police to be a Conciliator and may cancel any such appointment. Every Conciliator appointed under this section shall be appointed only for a term not exceeding three years, but may, on the expiration of the period for which he has been appointed, be again appointed for a further term not exceeding three years. | The expression “officer of Police” in this section shall not be deemed to include a Police patel appointed under Bombay Act No. VIII of 1867" }

def dekkhanConcilP20Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 44(1)-(2), (4)-(5)"
    pdfFile := dekkhanPdf
    pdfPage := 20
    verbatim := "deliver to each of the parties a written notice to show cause before such Judge, within one month from the date of such delivery, why such agreement ought not to be filed in such Court. | (2) The Court which receives the agreement shall in all cases scrutinise the same, and if it thinks that the agreement is a legal and equitable one finally disposing of the matter, and that it has not been made in fraud of the stamp or registration laws, it shall, after the expiry of the said period of one month, unless cause has been shown as aforesaid, order such agreement to be filed; and it shall then take effect as if it were a decree of the said Court passed on the day on which it is ordered to be filed and from which no appeal lies. | (4) If on the other hand, the said Court finds that the agreement does not constitute a legal or equitable agreement, or that it does not finally dispose of the matter, or that it has been made in fraud of the stamp or registration laws, it shall return the said agreement to the Conciliator, and such Conciliator shall thereupon be bound to furnish on demand to the parties or any one of them a certificate under section 46. (5) The Court may in any case, for reasons to be recorded by it in writing, from time to time extend the period of one month allowed for showing cause under this section." }

def dekkhanConcilP21Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "ss. 47, 48"
    pdfFile := dekkhanPdf
    pdfPage := 21
    verbatim := "47. Suit, or application for execution, not to be entertained by Civil Court unless such certificate is produced. No suit, and no application for execution of a decree passed before the date on which this Act comes into force, to which any agriculturist residing within any local area for which a Conciliator has been appointed is a party, shall be entertained by any Civil Court unless the plaintiff produces a certificate in reference thereto obtained by him under section 46 within the year immediately preceding. | 48. Allowance to be made in period of limitation. In computing the period of limitation prescribed for any such suit or application the time intervening between the application made by the plaintiff under section 39 and the grant of the certificate under section 46 shall be excluded." }

/-- Section 34: the `≤ 2`-mile radius is the statutory limit on additional villages in the same
district that the Provincial Government may **designate** in a Village-munsif's appointment — NOT
automatic jurisdiction over every neighbouring village within 2 miles! -/
def dekkhanS34AppointmentAreaValid (sameDistrict : Bool) (distanceMiles : Nat) : Bool :=
  sameDistrict && decide (distanceMiles ≤ 2)

/-- Section 35 & provisos: Village-munsif cognizance requires a s. 3(w)/(x) suit valued `≤ Rs. 25`
where all defendants reside/work within the **designated** local area for which that Village-munsif
was appointed, the Village-munsif is neither a party nor personally interested (proviso 2), and
the District Judge has not transferred the suit away (proviso 1). -/
def dekkhanS35SuitCognizable (isClauseWOrX : Bool) (valueRs : Nat)
    (allDefendantsInDesignatedArea villageMunsifPartyOrPersonallyInterested
     transferredByDistrictJudge : Bool) : Bool :=
  isClauseWOrX && decide (valueRs ≤ 25) && allDefendantsInDesignatedArea &&
  !villageMunsifPartyOrPersonallyInterested && !transferredByDistrictJudge

/-- Section 36 (wired to Limitation Act, 1908 `ss. 4, 12, 29(2)` via
`withinSpecialLimitationWindow`): 30-day District Judge revision clock from the decree/order date,
honoring extra excluded time (e.g. copy time — NOT double-counting the decree day) and s. 4
closed-court next-open-day carry! -/
def dekkhanVillageMunsifRevisionTimely (decreeDay petitionDay extraExcludedDays : Nat)
    (expiresOnClosedCourt : Bool) (closedCarryDays : Nat) : Bool :=
  withinSpecialLimitationWindow decreeDay petitionDay 30 extraExcludedDays
    expiresOnClosedCourt closedCarryDays

/-- Section 38: Conciliator eligibility (non-Police or Bombay Act VIII of 1867 Police patel) and
positive term `≤ 3` calendar years. -/
def dekkhanConciliatorAppointable (isPoliceOfficer isPolicePatel : Bool)
    (termYears : CalendarElapsed) : Bool :=
  (!isPoliceOfficer || isPolicePatel) && positiveCalendarSpan termYears &&
  withinCalendarUnits termYears 3

/-- Section 44(1), (2), (5): filing an uncontested conciliation agreement (which takes effect as an
unappealable decree!) requires ALL of:
1. No cause shown (`!causeShown`);
2. Court scrutiny and satisfaction under s. 44(2) that the agreement is legal and equitable,
   finally disposes of the matter, and was NOT made in fraud of the stamp or registration laws;
3. **Strict expiry** of the 1-month show-cause period PLUS any extension validly granted by the
   Court for reasons recorded in writing under s. 44(5) (`calendarSpanGt noticeToFiling
   (1 + effExtMonths) effExtDays`) — filing is forbidden while parties may still show cause! -/
def dekkhanS44FilingPermitted (noticeToFiling : CalendarElapsed)
    (extensionReasonsRecorded : Bool) (extMonths extDays : Nat)
    (causeShown courtSatisfiedLegalAndEquitable courtSatisfiedFinalDisposal
     noStampOrRegistrationFraud : Bool) : Bool :=
  let totalLimitMonths := 1 + if extensionReasonsRecorded then extMonths else 0
  let totalLimitExtraDays := if extensionReasonsRecorded then extDays else 0
  !causeShown &&
  courtSatisfiedLegalAndEquitable &&
  courtSatisfiedFinalDisposal &&
  noStampOrRegistrationFraud &&
  calendarSpanGt noticeToFiling totalLimitMonths totalLimitExtraDays

/-- Section 44(4): if after scrutiny/inquiry the Court finds the agreement fails legality/equity,
final disposal, or anti-stamp/registration-fraud scrutiny, it **must return** the agreement to
the Conciliator (who must furnish a s. 46 certificate on demand). -/
def dekkhanS44ReturnRequired (courtSatisfiedLegalAndEquitable courtSatisfiedFinalDisposal
    noStampOrRegistrationFraud : Bool) : Bool :=
  !(courtSatisfiedLegalAndEquitable && courtSatisfiedFinalDisposal && noStampOrRegistrationFraud)

/-- Section 47: conciliation failure certificate must be obtained within the **immediately
preceding 1 calendar year** (`withinCalendarUnits certToSuit 1`), rejecting spans such as
`Jan 1 2020 → Dec 31 2021` (`⟨true, 1, 364⟩`). -/
def dekkhanS47CertificateFresh (certToSuit : CalendarElapsed) : Bool :=
  withinCalendarUnits certToSuit 1

/-- Section 48 (harmonizing with Limitation Act, 1908 ss. 15(2) & 29(2)): in computing suit
limitation of `prescribedDays` from `accrualDay`, the conciliation interval `concilDays` between
the s. 39 application and the s. 46 certificate (plus any s. 4 closed-court carry) is excluded. -/
def dekkhanS48SuitTimely (accrualDay filingDay prescribedDays concilDays : Nat)
    (expiresOnClosedCourt : Bool) (closedCarryDays : Nat) : Bool :=
  withinSpecialLimitationWindow accrualDay filingDay prescribedDays concilDays
    expiresOnClosedCourt closedCarryDays

/-- **Dekkhan Village-munsif (`≤ 2 mi` designation limit, `≤ Rs. 25` designated-area cognizance,
30-day revision with s. 4 closed-court overlay) and Conciliator (s. 44(2)/(4)/(5) scrutiny &
extension, s. 47 exact 1-year certificate) rules.** -/
theorem dekkhan_village_munsif_and_conciliation :
    dekkhanS34AppointmentAreaValid true 2 = true ∧
    dekkhanS34AppointmentAreaValid true 3 = false ∧
    dekkhanS35SuitCognizable true 25 true false false = true ∧
    dekkhanS35SuitCognizable true 26 true false false = false ∧
    dekkhanS35SuitCognizable true 25 false false false = false ∧
    dekkhanS35SuitCognizable true 25 true true false = false ∧
    dekkhanS35SuitCognizable true 25 true false true = false ∧
    dekkhanVillageMunsifRevisionTimely 0 30 0 false 0 = true ∧
    dekkhanVillageMunsifRevisionTimely 0 31 0 false 0 = false ∧
    dekkhanVillageMunsifRevisionTimely 0 31 0 true 1 = true ∧
    dekkhanVillageMunsifRevisionTimely 0 32 0 true 1 = false ∧
    dekkhanConciliatorAppointable false false ⟨true, 3, 0⟩ = true ∧
    dekkhanConciliatorAppointable false false ⟨true, 3, 1⟩ = false ∧
    dekkhanConciliatorAppointable true false ⟨true, 2, 0⟩ = false ∧
    dekkhanConciliatorAppointable true true ⟨true, 2, 0⟩ = true ∧
    dekkhanS44FilingPermitted ⟨true, 1, 0⟩ false 0 0 false true true true = false ∧
    dekkhanS44FilingPermitted ⟨true, 1, 1⟩ false 0 0 false true true true = true ∧
    dekkhanS44FilingPermitted ⟨true, 2, 0⟩ true 2 0 false true true true = false ∧
    dekkhanS44FilingPermitted ⟨true, 3, 1⟩ true 2 0 false true true true = true ∧
    dekkhanS44FilingPermitted ⟨true, 2, 0⟩ false 0 0 false true true false = false ∧
    dekkhanS44ReturnRequired true true false = true ∧
    dekkhanS47CertificateFresh ⟨true, 1, 0⟩ = true ∧
    dekkhanS47CertificateFresh ⟨true, 1, 364⟩ = false ∧
    dekkhanS48SuitTimely 0 400 365 40 false 0 = true ∧
    dekkhanS48SuitTimely 0 406 365 40 false 0 = false := by
  decide +kernel

def dekkhanS56P24Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 56 and proviso"
    pdfFile := dekkhanPdf
    pdfPage := 24
    verbatim := "56. Instruments executed by agriculturist not to be deemed valid unless executed before a Village-registrar. No instrument which purports to create, modify, transfer, evidence or extinguish an obligation for the payment of money or a charge upon any property, or to be a conveyance or lease, and which is executed after this Act comes into force by an agriculturist residing in any local area for which a Village-registrar has been appointed, shall be admitted in evidence for any purpose by any person having by law or consent of parties authority to receive evidence, or shall be acted upon by any such person or by any public officer, unless such instrument is written by, or under the superintendence of, and is attested by, a Village-registrar: Provided that nothing herein contained shall prevent the admission of any instrument in evidence in any criminal proceeding, or apply to any instrument which is executed by an agriculturist merely as a surety, or to any instrument required by section 17 of the 3lndian Registration Act, 1877 (III of 1877), to be registered under that Act." }

def tpaS59OverlayText : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "s. 59"
    pdfFile := tpa1882Pdf
    pdfPage := 30
    verbatim := "*59. Mortgage when to be by assurance.-Where the principal money secured is one hundred rupees or upwards, a mortgage other than a mortgage by deposit of title-deeds can be effected only by a registered instrument signed by the mortgagor and attested by at least two witnesses." }

def dekkhanWrittenMortgageP28Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 70"
    pdfFile := dekkhanPdf
    pdfPage := 28
    verbatim := "70. Mortgages, etc., to be valid only when written. No mortgage, lien or charge of or upon any immoveable property belonging to an agriculturist shall be valid unless it is created by an instrument in writing under the hand of the person creating such mortgage, lien or charge. Nothing in this section shall apply to any mortgage, lien or charge created by mere operation of law, or in favour of the Government or of any" }

/-- Section 70: **necessary** writing-and-signature threshold for a consensual private mortgage,
lien, or charge upon an agriculturist's immoveable property (saving charges by mere operation of
law or in favour of the Government / a Government officer).
**Crucial scope boundary:** satisfying s. 70's writing check is **NOT sufficient** for full
validity of a mortgage! Where the Transfer of Property Act, 1882 s. 59 applies, a mortgage
securing `≥ Rs. 100` (other than mortgage by deposit of title-deeds) additionally requires a
**registered** instrument attested by at least **two witnesses**; and in a Village-registrar area
under Dekkhan Act s. 56 (subject to its provisos, e.g. criminal proceedings, mere surety, and
s. 17 Registration Act instruments governed by s. 63A Sub-registrar execution), execution before
and attestation by the Village-registrar is additionally required. -/
def dekkhanS70WritingRequirementMet (writtenAndSigned byOperationOfLaw
    inFavourOfGovtOrOfficer : Bool) : Bool :=
  writtenAndSigned || byOperationOfLaw || inFavourOfGovtOrOfficer

def dekkhanRecordsP26Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 61(2)"
    pdfFile := dekkhanPdf
    pdfPage := 26
    verbatim := "(2) The Provincial Government may, by order to be published in the official Gazette, declare that any documents other than wills remaining unclaimed in any registration office in any district or part of a district to which this Act applies, for a period exceeding two years, may be destroyed." }

def dekkhanPenaltyP27Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 67"
    pdfFile := dekkhanPdf
    pdfPage := 27
    verbatim := "67. Penalty for contravention of sections 64 to 66. Any person who, in contravention of section 64, 65 or 66, refuses or neglects to tender a receipt or a statement of account or a pass-book, or to write, or cause to be written, any account or any part of an account in a pass-book, or to attest the same when so written, shall be punished for each such offence with fine which may extend to one hundred rupees." }

def dekkhanLimitationP29Text : StatutoryText :=
  { act := "Dekkhan Agriculturists' Relief Act, 1879 (XVII of 1879)"
    citation := "s. 72 and provisos (i)-(ii)"
    pdfFile := dekkhanPdf
    pdfPage := 29
    verbatim := "72. Limitation. In any suit of the description mentioned in section 3, clause (w), for the recovery of money from a person * * * who at the time when the cause of action arose was an agriculturist in any of the districts of Poona, Satara, Sholapur and Ahmednagar, the following periods of limitation shall be deemed to be substituted for those prescribed in the second column of the Second Schedule annexed to the 5Indian Limitation Act, 1877 (XV of 1877) (that is to say):- 6 (a) when such suit is founded on a written instrument registered under this Act or any law in force at the date of the execution of such instrument,-twelve years; (b) in any other case,-six years: Provided that nothing in this section shall- (i) apply to a suit for the recovery of money from a person who is a surety merely of the principal debtor if the principal debtor was not, at the time when the cause of action arose, an agriculturist in any of the districts aforesaid, or (ii) revive the right to bring any suit which would have been barred by limitation if it had been instituted immediately before this Act comes into force." }

/-- Section 61(2): unclaimed documents (other than wills) in a registration office in a district or
part of a district to which this Act applies may be destroyed ONLY if:
1. The Provincial Government has issued an authorizing order **published in the official Gazette**;
2. The document is in a covered registration office and is NOT a will; and
3. It has remained unclaimed for a period **strictly exceeding 2 calendar years**
   (`strictlyAfterCalendarUnits unclaimedSpan 2`). -/
def dekkhanUnclaimedDocDestroyable (publishedProvincialGovtGazetteOrder
    inCoveredRegistrationOffice isWill : Bool) (unclaimedSpan : CalendarElapsed) : Bool :=
  publishedProvincialGovtGazetteOrder && inCoveredRegistrationOffice &&
  !isWill && strictlyAfterCalendarUnits unclaimedSpan 2

/-- Section 67 penalty band: fine only, `≤ Rs. 100`. -/
def dekkhanS67Band : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 0, minFineRs := 0, maxFineRs := some 100,
    reqKind := .eitherDescription, mode := .fineOnly }

/-- Districts named literally in s. 72 (as amended by Act VI of 1895, s. 18 — unadapted in
Pakistan Code). Anchored to the debtor's status **at the time when the cause of action arose**
(NOT suit venue). -/
inductive DekkhanS72District where
  | poona | satara | sholapur | ahmednagar
  | pakistanDistrict
  deriving DecidableEq, Repr

/-- Section 72 substituted limitation period (in years) on the literal printed text: returns
`some 12` (registered written instrument) or `some 6` (other s. 3(w) money suits) ONLY when:
1. The debtor was an agriculturist in Poona, Satara, Sholapur, or Ahmednagar **when the cause of
   action arose** (`debtorDistrictWhenCauseArose`);
2. Proviso (i): if sued as mere surety, the principal debtor was ALSO an agriculturist in one of
   those districts when the cause of action arose; and
3. Proviso (ii): the suit would NOT already have been barred immediately before the Act came into
   force (`!alreadyBarredBeforeActCommencement`).
Returns `none` (general Limitation Act applies) for any Pakistani district! -/
def dekkhanS72SubstitutedYears (debtorDistrictWhenCauseArose : DekkhanS72District)
    (registeredInstrument mereSurety principalWasScheduledDistrictAgriculturist
     alreadyBarredBeforeActCommencement : Bool) : Option Nat :=
  if alreadyBarredBeforeActCommencement then
    none
  else
    match debtorDistrictWhenCauseArose with
    | .pakistanDistrict => none
    | .poona | .satara | .sholapur | .ahmednagar =>
      if mereSurety && !principalWasScheduledDistrictAgriculturist then
        none
      else
        some (if registeredInstrument then 12 else 6)

/-- **Dekkhan ss. 61(2), 67, 70, and s. 72 provisos & territorial anomaly:** s. 70 is a necessary
writing threshold, s. 61(2) requires a published Provincial Government Gazette order and > 2
calendar years (never wills), s. 67 caps fines at Rs. 100 (fine-only), and s. 72 excludes already-
barred pre-commencement claims (Proviso (ii)) and never triggers in any Pakistani district on the
unadapted printed text. -/
theorem dekkhan_records_penalty_and_s72_anomaly :
    dekkhanS70WritingRequirementMet false false false = false ∧
    dekkhanS70WritingRequirementMet true false false = true ∧
    dekkhanS70WritingRequirementMet false true false = true ∧
    dekkhanS70WritingRequirementMet false false true = true ∧
    dekkhanUnclaimedDocDestroyable false true false ⟨true, 3, 0⟩ = false ∧
    dekkhanUnclaimedDocDestroyable true true false ⟨true, 2, 0⟩ = false ∧
    dekkhanUnclaimedDocDestroyable true true false ⟨true, 2, 1⟩ = true ∧
    dekkhanUnclaimedDocDestroyable true true true ⟨true, 10, 0⟩ = false ∧
    sentenceWithinBand dekkhanS67Band 0 .simple 100 true = true ∧
    sentenceWithinBand dekkhanS67Band 0 .simple 101 true = false ∧
    sentenceWithinBand dekkhanS67Band 1 .simple 0 true = false ∧
    dekkhanS72SubstitutedYears .poona true false true false = some 12 ∧
    dekkhanS72SubstitutedYears .satara false false true false = some 6 ∧
    dekkhanS72SubstitutedYears .sholapur true true false false = none ∧
    dekkhanS72SubstitutedYears .poona true false true true = none ∧
    dekkhanS72SubstitutedYears .pakistanDistrict true false true false = none := by
  decide +kernel

/-! ## 2. Sindh Incumbered Estates Act, 1896 (Act No. XX of 1896) -/

def sindhIncEligibilityP4Text : StatutoryText :=
  { act := "Sindh Incumbered Estates Act, 1896 (XX of 1896)"
    citation := "s. 2(1)-(3)"
    pdfFile := sindhIncPdf
    pdfPage := 4
    verbatim := "does not include siri or mamul or garden grants: | (2) “jagirdar” means a person who, or whoes ancestor, was found in possession of jagir land in Sindh on the seventeenth day of February, 1843, and to whom the said land, or a portion of the same, or other land in lieu thereof, has been continued by the *Government, as a jagir: (3) “zamindar” means a person holding lands in Sindh on the aggregate of which he or his ancestor has been assessed by the Government, on account of land-revenue for any one of the five revenue-years next before the making of an application under section 3 by or in respect of or on behalf of such person a sum not less than three hundred rupees; and a person holding lands in Sindh which, having been comprised in the jagir lands of a jagirdar and having ceased to be jagir lands, are as essed by the Government on account of land revenue at a sum not less than three hundred rupees per year, and, where a joint family or any other body of co - owners hold lands of either of those descriptions, each member of that family or body who would be entitled to demand a partition of the lands:" }

def sindhIncAppAndInquiryP5Text : StatutoryText :=
  { act := "Sindh Incumbered Estates Act, 1896 (XX of 1896)"
    citation := "ss. 3(1), 4(1)-(2)"
    pdfFile := sindhIncPdf
    pdfPage := 5
    verbatim := "stating that such jagirdar or zamindar is subject to debts or liabilities, other than debts due, or liabilities incurred, lto the Government, or that his immoveable property is charged with debts or liabilities other, than as aforesaid, and requesting that the provisions of this Act be applied to his case. | 4. Order to inquire.-(1) When any such application is made by or on behalf of a jagirdar or the person who would be his sole heir if he then died, the Commissioner shall direct an inquiry to be made by such officer, as he thinks fit, into the nature and amount of such debts and liabilities, and the sufficiency of the debtor's property, whether moveable or immoveable, to discharge the same. (2) When such an application is made in any other case, it shall be in the discretion of the Commissioner, subject to any general rules which may from time to time be made by the Pro vincial Government in this behalf, either to reject such application, or to direct an inquiry to be made as aforesaid." }

/-- Section 2(2): jagirdar eligibility requires BOTH possession of jagir land in Sindh on
17 February 1843 (personally or through ancestor) AND ongoing governmental continuation of that
land (or portion/lieu land) **as a jagir**. -/
def sindhIncJagirdarEligible (possessedInSindh17Feb1843 continuedByGovtAsJagir : Bool) : Bool :=
  possessedInSindh17Feb1843 && continuedByGovtAsJagir

/-- Section 2(3): zamindar eligibility via:
1. Personal/ancestral land in Sindh assessed `≥ Rs. 300` land-revenue in any of the 5 preceding
   revenue-years, OR ceased-jagir land assessed `≥ Rs. 300`/yr; OR
2. Being a member of a joint family or body of co-owners holding qualifying Sindh land of either
   description who would be **entitled to demand a partition** of those lands (even with Rs. 0
   personally assessed revenue!). -/
def sindhIncZamindarEligible
    (holdsLandInSindh : Bool) (revY1 revY2 revY3 revY4 revY5 ceasedJagirAnnualRevRs : Nat)
    (jointFamilyOrCoOwnerPartitionEntitled : Bool)
    (jointRevY1 jointRevY2 jointRevY3 jointRevY4 jointRevY5 jointCeasedJagirRevRs : Nat) : Bool :=
  let personalQual := holdsLandInSindh &&
    (decide (300 ≤ revY1) || decide (300 ≤ revY2) || decide (300 ≤ revY3) ||
     decide (300 ≤ revY4) || decide (300 ≤ revY5) || decide (300 ≤ ceasedJagirAnnualRevRs))
  let jointQual := jointFamilyOrCoOwnerPartitionEntitled &&
    (decide (300 ≤ jointRevY1) || decide (300 ≤ jointRevY2) || decide (300 ≤ jointRevY3) ||
     decide (300 ≤ jointRevY4) || decide (300 ≤ jointRevY5) ||
     decide (300 ≤ jointCeasedJagirRevRs))
  personalQual || jointQual

/-- Applicant status under ss. 3–4. -/
inductive SindhIncApplicantKind where
  | jagirdarOrSoleHeir
  | jagirdarCoHeir
  | zamindarOrHeir
  deriving DecidableEq, Repr

/-- Sections 3(1) & 4(1)–(2): a qualifying application requires that the jagirdar/zamindar is
EITHER personally subject to non-Government debts/liabilities OR his immoveable property is
**charged with** non-Government debts/liabilities (even another's debt). Inquiry is mandatory
(`true`) for a jagirdar or sole heir; in all other cases (co-heir or zamindar) the Commissioner
has discretion to reject or inquire. -/
def sindhIncInquiryMandatory (kind : SindhIncApplicantKind)
    (hasPersonalNonGovtDebts propertyChargedWithNonGovtDebts : Bool) : Bool :=
  (hasPersonalNonGovtDebts || propertyChargedWithNonGovtDebts) &&
  (kind == .jagirdarOrSoleHeir)

/-- **Sindh Incumbered Estates ss. 2–4: jagirdar continuation, Rs. 300 land-revenue floor
(including partition-entitled joint-family members), charged-land eligibility, and mandatory
inquiry rule.** -/
theorem sindhInc_eligibility_and_inquiry :
    sindhIncJagirdarEligible true true = true ∧
    sindhIncJagirdarEligible true false = false ∧
    sindhIncZamindarEligible true 299 299 299 299 299 0 false 0 0 0 0 0 0 = false ∧
    sindhIncZamindarEligible true 0 0 300 0 0 0 false 0 0 0 0 0 0 = true ∧
    sindhIncZamindarEligible true 0 0 0 0 0 300 false 0 0 0 0 0 0 = true ∧
    sindhIncZamindarEligible false 0 0 0 0 0 0 true 0 300 0 0 0 0 = true ∧
    sindhIncZamindarEligible false 500 500 500 500 500 500 false 0 0 0 0 0 0 = false ∧
    sindhIncInquiryMandatory .jagirdarOrSoleHeir true false = true ∧
    sindhIncInquiryMandatory .jagirdarOrSoleHeir false true = true ∧
    sindhIncInquiryMandatory .jagirdarOrSoleHeir false false = false ∧
    sindhIncInquiryMandatory .zamindarOrHeir true false = false ∧
    sindhIncInquiryMandatory .jagirdarCoHeir true false = false := by
  decide +kernel

def sindhIncOrderAndAnomalyP6Text : StatutoryText :=
  { act := "Sindh Incumbered Estates Act, 1896 (XX of 1896)"
    citation := "ss. 5(2), 7(2)(c), 8(1)"
    pdfFile := sindhIncPdf
    pdfPage := 6
    verbatim := "(2) Every direction given under sub-section (1) shall be deemed to afford protection to sureties of the debtor as well as to the debtor himself, unless in any case a surety has, by his bond, expressly accepted liability thereunder in the event of an 'order being made in respect of the debtor's property under section 7, sub-section (2), clause (c). | (c) by order published in the official Gazette, appoint an officer (hereinafter called the manager) to manage the moveable property of the debtor, and to arrange for the liquidation of his debts in manner hereinafter provided. | 8. Order of management.-(1) An order made under section 7, sub-section (2), clause (c) (hereinafter called “the order of management”), shall extend to all immoveable property, including any interest in joint immoveable property, of or to which the debtor is on the date of its publication possessed or entitled in his own right," }

def sindhIncPreSanctionLeaseP8Text : StatutoryText :=
  { act := "Sindh Incumbered Estates Act, 1896 (XX of 1896)"
    citation := "s. 10 proviso"
    pdfFile := sindhIncPdf
    pdfPage := 8
    verbatim := "Provided that he shall not, before the liquidation-scheme hereinafter mentioned has been sanctioned, demise the property under management, or any part thereof, for any term exceeding two years, to take effect in possession." }

/-- Property class named in the printed text of s. 7(2)(c) vs. s. 8(1). -/
inductive SindhIncPropertyClass where
  | moveable
  | immoveable
  deriving DecidableEq, Repr

/-- **Primary-source printed wording discordance:** s. 7(2)(c) prints `"manage the moveable
property of the debtor"`, whereas s. 8(1) provides that the order of management `"shall extend to
all immoveable property"` (a real wording mismatch in the printed text; neither clause says
`"only"`). -/
def sindhIncS7_2_cPrintedScope : SindhIncPropertyClass := .moveable
def sindhIncS8_1PrintedScope   : SindhIncPropertyClass := .immoveable

/-- Sections 5(2) and 9(2a): interim protection / management order shields sureties unless the
surety expressly accepted liability in his bond in the event of a s. 7(2)(c) order. -/
def sindhIncSuretyProtected (orderInForce suretyExpresslyAcceptedInBond : Bool) : Bool :=
  orderInForce && !suretyExpresslyAcceptedInBond

/-- Section 10 proviso: before sanction of the liquidation-scheme, the manager may not demise
managed property for a term exceeding 2 calendar years (to take effect in possession). -/
def sindhIncPreSanctionLeaseLawful (takesEffectInPossession : Bool)
    (termYears : CalendarElapsed) : Bool :=
  takesEffectInPossession && positiveCalendarSpan termYears && withinCalendarUnits termYears 2

/-- **Sindh Incumbered Estates ss. 5(2), 7(2)(c)/8(1) wording discordance, and s. 10 2-year lease
cap.** -/
theorem sindhInc_anomaly_surety_and_pre_sanction_lease :
    (sindhIncS7_2_cPrintedScope ≠ sindhIncS8_1PrintedScope) ∧
    sindhIncSuretyProtected true false = true ∧
    sindhIncSuretyProtected true true = false ∧
    sindhIncPreSanctionLeaseLawful true ⟨true, 2, 0⟩ = true ∧
    sindhIncPreSanctionLeaseLawful true ⟨true, 2, 1⟩ = false ∧
    sindhIncPreSanctionLeaseLawful false ⟨true, 1, 0⟩ = false := by
  decide +kernel

def sindhIncPriorityP8Text : StatutoryText :=
  { act := "Sindh Incumbered Estates Act, 1896 (XX of 1896)"
    citation := "s. 11(1)-(2)"
    pdfFile := sindhIncPdf
    pdfPage := 8
    verbatim := "11. Payments to be made by manager and order thereof.-(1) From the sums received or recovered under section 10, the manager shall payfirst, the costs of the management, including the costs of necessary repairs; secondly, the Government revenue and all debts and liabilities for the time being due or incurred to the Government in respect of the property under management; thirdly, the rent (if any) due to the jagirdar or other superior holder in respect of the said property; fourthly, such periodical allowances as the Commissioner may, from time to time, fix for the maintenance of the debtor and his family; fifthly, the cost of such improvements of the said property as he thinks necessary, and are approved by the Commissioner. (2) The residue shall be retained by the manager for the liquidation, in manner hereinafter provided, of the debts and liabilities mentioned in section 8 other than those so due or incurred lto the Government, and also for the repayment, either before or after the liquidation of such debts and liabilities, of any loan received by the manager under this Act." }

def sindhIncCancelledLeasePriorityP11Text : StatutoryText :=
  { act := "Sindh Incumbered Estates Act, 1896 (XX of 1896)"
    citation := "s. 22(3)"
    pdfFile := sindhIncPdf
    pdfPage := 11
    verbatim := "(3) Any compensation awarded by the manager under sub-section (2) shall be deemed to be a debt mentioned in section 8, and shall rank in priority to all other debts and liabilities other than debts or liabilities due or incurred to the Government." }

/-- Statutory payment tiers under s. 11(1)–(2) and s. 22(3) cancelled-lease compensation. -/
inductive SindhIncPaymentTier where
  | managementAndRepairs
  | govtRevenueAndDebts
  | superiorHolderRent
  | debtorFamilyMaintenance
  | approvedImprovements
  | cancelledLeaseCompensation
  | scheduledNonGovtDebtsAndLoans
  deriving DecidableEq, Repr

/-- Priority rank (lower number = paid earlier) under s. 11(1)–(2) and s. 22(3). -/
def sindhIncPaymentRank (tier : SindhIncPaymentTier) : Nat :=
  match tier with
  | .managementAndRepairs          => 1
  | .govtRevenueAndDebts           => 2
  | .superiorHolderRent            => 3
  | .debtorFamilyMaintenance       => 4
  | .approvedImprovements          => 5
  | .cancelledLeaseCompensation    => 6
  | .scheduledNonGovtDebtsAndLoans => 7

/-- **Section 11 & s. 22(3) strict payment waterfall ordering.** -/
theorem sindhInc_payment_waterfall_order :
    sindhIncPaymentRank .managementAndRepairs < sindhIncPaymentRank .govtRevenueAndDebts ∧
    sindhIncPaymentRank .govtRevenueAndDebts < sindhIncPaymentRank .superiorHolderRent ∧
    sindhIncPaymentRank .superiorHolderRent < sindhIncPaymentRank .debtorFamilyMaintenance ∧
    sindhIncPaymentRank .debtorFamilyMaintenance < sindhIncPaymentRank .approvedImprovements ∧
    sindhIncPaymentRank .approvedImprovements < sindhIncPaymentRank .cancelledLeaseCompensation ∧
    sindhIncPaymentRank .cancelledLeaseCompensation <
      sindhIncPaymentRank .scheduledNonGovtDebtsAndLoans := by
  decide +kernel

def sindhIncClaimClockP8Text : StatutoryText :=
  { act := "Sindh Incumbered Estates Act, 1896 (XX of 1896)"
    citation := "s. 12"
    pdfFile := sindhIncPdf
    pdfPage := 8
    verbatim := "12. Notice to claimants against debtors. On the publication of the order of management, the manager shall publish in the official Gazette a notice in English and Sindhi, calling upon all persons having claims against the debtor, or the property under management, to notify the same in writing to such manager within six months from the date of the publication," }

def sindhIncClaimBarP9Text : StatutoryText :=
  { act := "Sindh Incumbered Estates Act, 1896 (XX of 1896)"
    citation := "s. 14 and proviso"
    pdfFile := sindhIncPdf
    pdfPage := 9
    verbatim := "14. Claim not duly notified to be barred. Every such claim (other than claims of the Government not notified to the manager within the time and in the manner required by such notice shall, except as provided in section 19, clause (d), be deemed for all purposes and on all occasions, whether during the continuance of the management or afterwards, to have been duly discharged: Provided that, when proof is made to the manager that the claimant was unable to comply with the provisions of section 12, the manager may receive such claim within the further period of six months from the expiration of the original period of six months." }

def sindhIncRelinquishP10Text : StatutoryText :=
  { act := "Sindh Incumbered Estates Act, 1896 (XX of 1896)"
    citation := "s. 19(1), (2)(d), (3)"
    pdfFile := sindhIncPdf
    pdfPage := 10
    verbatim := "19. Power to relinquish management.-(1) At any time before he has sanctioned a liquidation scheme under section 18, the Commissioner may, by an order published in the lofficial Gazette, direct that on a date fixed by such order the management shall be relinquished. | (d) the proceedings, processes, executions and attachments stayed and suspended under section 9, and the debts and liabilities barred by section 14, shall revive. In calculating the periods of limitation applicable to suits to recover and enforce debts and liabilities revived under this section, the time during which the management has continued shall be excluded." }

/-- Sections 12 & 14: whether a post-publication claim notification (`gazetteToNotify` in exact
completed calendar months + extra days) is NOT barred/discharged by s. 14:
* Enforces chronological order (`gazetteToNotify.onOrAfterTrigger`) for EVERY claim, including
  Government claims;
* Government claims are exempt from the s. 14 discharge bar (`not barred`, even past 12 months);
* Private claims must be notified within 6 exact calendar months (rejecting e.g. `Feb 1 → Aug 31`
  = `(6, 30)`), or within 12 exact calendar months on proved inability under the s. 14 proviso. -/
def sindhIncClaimNotBarredByS14 (isGovtClaim proofOfInability : Bool)
    (gazetteToNotify : CalendarElapsed) : Bool :=
  gazetteToNotify.onOrAfterTrigger &&
  (isGovtClaim ||
    withinCalendarUnits gazetteToNotify (if proofOfInability then 12 else 6))

/-- Sections 19(2)(d) & 19(3): when management is relinquished by Gazette order before scheme
sanction under s. 19(1), debts/liabilities barred by s. 14 **revive** (`s. 19(2)(d)`), and in
computing suit limitation for a revived debt the duration of management (`managementDays`) is
excluded (`s. 19(3)`). -/
def sindhIncS19BarredDebtRevived (relinquishedBeforeSanction : Bool) : Bool :=
  relinquishedBeforeSanction

def sindhIncS19RevivedSuitTimely (relinquishedBeforeSanction : Bool)
    (accrualDay filingDay prescribedDays managementDays : Nat)
    (expiresOnClosedCourt : Bool) (closedCarryDays : Nat) : Bool :=
  relinquishedBeforeSanction &&
  withinSpecialLimitationWindow accrualDay filingDay prescribedDays managementDays
    expiresOnClosedCourt closedCarryDays

/-- **Sindh Incumbered Estates ss. 12, 14 & 19(2)(d)/(3) exact calendar claim clocks, Government
chronology/non-bar, and relinquishment revival + management-period exclusion.** -/
theorem sindhInc_claim_clocks :
    sindhIncClaimNotBarredByS14 false false ⟨true, 6, 0⟩ = true ∧
    sindhIncClaimNotBarredByS14 false false ⟨true, 6, 30⟩ = false ∧
    sindhIncClaimNotBarredByS14 false true ⟨true, 12, 0⟩ = true ∧
    sindhIncClaimNotBarredByS14 false true ⟨true, 12, 1⟩ = false ∧
    sindhIncClaimNotBarredByS14 true false ⟨true, 100, 0⟩ = true ∧
    sindhIncClaimNotBarredByS14 true false ⟨false, 0, 1⟩ = false ∧
    sindhIncS19BarredDebtRevived true = true ∧
    sindhIncS19BarredDebtRevived false = false ∧
    sindhIncS19RevivedSuitTimely true 0 1000 365 700 false 0 = true ∧
    sindhIncS19RevivedSuitTimely false 0 1000 365 700 false 0 = false ∧
    sindhIncS19RevivedSuitTimely true 0 1066 365 700 false 0 = false := by
  decide +kernel

def sindhIncPostSanctionLeasesP11Text : StatutoryText :=
  { act := "Sindh Incumbered Estates Act, 1896 (XX of 1896)"
    citation := "ss. 23, 24(a)"
    pdfFile := sindhIncPdf
    pdfPage := 11
    verbatim := "23. Power to lease. Subject to the rules made under section 33, the manager, after the liquidation-scheme has been sanctioned as aforesaid, shall have power to demise all or any part of the property under management for any term of years not exceeding twenty years absolute, to take effect in possession, | (a) by demising by way of mortgage the whole or any part of the property under management for a term not exceeding twenty years from the publication of the order of management; or" }

def sindhIncRestoredLifeP13Text : StatutoryText :=
  { act := "Sindh Incumbered Estates Act, 1896 (XX of 1896)"
    citation := "s. 29"
    pdfFile := sindhIncPdf
    pdfPage := 13
    verbatim := "29. Mortgages, etc., made by restored jagirdar valid only for this life. When a jagirdar or zamindar has been restored under section 27, sub-section (2), to the possession of any property, no mortgage, charge, lease or alienation of such property, or of any part thereof, made or granted by such jagirdar or zamindar shall be valid as to any time beyond his natural life unless made or granted with the previous sanction of the Commissioner, or in the case of a loan granted under the Land Improvement Loans Act, 1883 (XIX of 1883), or the Agriculturists, Loans Act, 1884 (XII of 1884), with the previous sanction of the officer granting such loan." }

/-- Section 23: post-sanction lease ceiling is `≤ 20` exact calendar years absolute from the
lease's start (taking effect in possession). -/
def sindhIncPostSanctionLeaseLawful (schemeSanctioned takesEffectInPossession : Bool)
    (termYears : CalendarElapsed) : Bool :=
  schemeSanctioned && takesEffectInPossession &&
  positiveCalendarSpan termYears && withinCalendarUnits termYears 20

/-- Section 24(a): post-sanction mortgage demise must end within 20 exact calendar years **from
publication of the order of management** (`calendarSpanLt orderToStart orderToEnd` and
`withinCalendarUnits orderToEnd 20`) and have the Commissioner's previous assent. -/
def sindhIncMortgageDemiseLawful (schemeSanctioned commissionerAssent : Bool)
    (orderToStart orderToEnd : CalendarElapsed) : Bool :=
  schemeSanctioned && commissionerAssent &&
  calendarSpanLt orderToStart orderToEnd &&
  withinCalendarUnits orderToEnd 20

/-- Route by which property was restored to the proprietor: s. 27(2) (termination after full
liquidation) vs. s. 19 (relinquishment of management before scheme sanction). -/
inductive SindhIncRestorationMode where
  | s27_2TerminationOfManagement
  | s19RelinquishmentOfManagement
  deriving DecidableEq, Repr

/-- Section 29: the life-only post-restoration alienation bar (requiring previous sanction of the
Commissioner or the loan-granting officer under the 1883/1884 Acts to bind beyond natural life)
applies **STRICTLY** to property restored under **s. 27(2)** — NOT property restored upon **s. 19**
relinquishment of management! -/
def sindhIncS29DoesNotBarBeyondLifeAlienation (mode : SindhIncRestorationMode)
    (commissionerSanction agriLoanOfficerSanction : Bool) : Bool :=
  match mode with
  | .s19RelinquishmentOfManagement => true
  | .s27_2TerminationOfManagement  => commissionerSanction || agriLoanOfficerSanction

/-- **Section 23 vs. s. 24(a) anchor-date asymmetry:** if management has already run `elapsed > 0`
years (or even 1 day!) before a post-sanction demise begins, a full 20-year s. 23 lease is lawful
whereas a 20-year s. 24(a) mortgage demise exceeds the 20-year-from-order ceiling! -/
theorem sindhInc_lease_vs_mortgage_anchor_gap (elapsed : Nat) (hpos : 0 < elapsed) :
    sindhIncPostSanctionLeaseLawful true true ⟨true, 20, 0⟩ = true ∧
    sindhIncMortgageDemiseLawful true true ⟨true, elapsed, 0⟩ ⟨true, elapsed + 20, 0⟩ = false ∧
    sindhIncMortgageDemiseLawful true true ⟨true, 0, 1⟩ ⟨true, 20, 1⟩ = false := by
  refine ⟨rfl, ?_, rfl⟩
  have hgt : 20 < elapsed + 20 := by
    rw [Nat.add_comm]
    exact Nat.lt_add_of_pos_right hpos
  have hnotlt : ¬ (elapsed + 20 < 20) := Nat.not_lt_of_ge (Nat.le_of_lt hgt)
  have hnoteq : ¬ (elapsed + 20 = 20) := fun heq => by
    rw [heq] at hgt; exact Nat.lt_irrefl 20 hgt
  dsimp only [sindhIncMortgageDemiseLawful, withinCalendarUnits]
  rw [decide_eq_false hnotlt, decide_eq_false hnoteq]
  exact z_and_false_right _

def sindhIncAppealP13Text : StatutoryText :=
  { act := "Sindh Incumbered Estates Act, 1896 (XX of 1896)"
    citation := "ss. 31, 32"
    pdfFile := sindhIncPdf
    pdfPage := 13
    verbatim := "31. Appeal.-(1) An appeal against any decision or order under sections 14, 15, 16 and 22, and imposing a fine or imprisonment in exercise of the powers conferred by section 37, shall lie to the Commissioner, if preferred within six weeks from the date of such decision or order. (2) There shall be no appeal against the decision of the Commissioner on such appeal. | 32. Power to call for proceedings and pass order thereon. The Provincial Government may, of its own motion or on the application of any person concerned, call for the proceedings in any case under this Act, and pass such order thereon consistent with the provisions of this Act as it thinks fit." }

def sindhIncFalseStatementP6Text : StatutoryText :=
  { act := "Sindh Incumbered Estates Act, 1896 (XX of 1896)"
    citation := "s. 6(2)"
    pdfFile := sindhIncPdf
    pdfPage := 6
    verbatim := "(2) If any such statement contains any averment which the person making the verification knows or believes to be false, or does not know or believe to be true, such person shall be deemed to have intentionally given false evidence within the meaning of the Pakistan Penal Code (XLV of 1860)." }

def sindhIncWitnessP14Text : StatutoryText :=
  { act := "Sindh Incumbered Estates Act, 1896 (XX of 1896)"
    citation := "ss. 36, 37"
    pdfFile := sindhIncPdf
    pdfPage := 14
    verbatim := "36. Investigation to be deemed a judicial proceeding. Every investigation conducted by the manager with reference to any claim preferred before him under this Act, or to any matter connected with any such claim, shall be taken to be a judicial proceeding within the meaning of the Pakistan Penal Code (XLV of 1860). | 37. Power to summon witnesses and compel production of documents. For the purposes of this Act, the manager or any officer subordinate to him, not below the rank of a Mukhtiarkar, may summon and enforce the attendance of witnesses and compel them to g ive evidence, and compel the production of documents, by the same means and, as far as possible in the same manner, as is provided in the case of a Civil Court by the 3Code of Civil Procedure." }

/-- Classification of orders for s. 31(1) appealability: under s. 37, ONLY an order imposing a
**fine or imprisonment** is appealable (NOT a mere witness summons or document-production order!). -/
inductive SindhIncOrderKind where
  | s14ClaimOrder
  | s15ClaimOrder
  | s16ClaimOrder
  | s22LeaseOrder
  | s37FineOrImprisonment
  | s37WitnessSummonsOrDocProduction
  | otherOrder
  deriving DecidableEq, Repr

/-- Section 31(1): appeal to the Commissioner within 6 weeks (`6 * 7 = 42` days; subject to
Limitation Act ss. 4, 12, 29(2) via `withinSpecialLimitationWindow`). Only orders under ss. 14,
15, 16, 22, and orders imposing a fine or imprisonment under s. 37 are appealable, and no second
appeal lies (s. 31(2)). Under s. 32, Provincial Government revision orders must be **consistent
with the provisions of the Act**. The Act creates no standalone criminal penalties; false verified
statements invoke PPC false evidence (s. 6(2)) and s. 37 invokes CPC witness-compulsion powers. -/
def sindhIncOrderAppealable (kind : SindhIncOrderKind) : Bool :=
  match kind with
  | .s14ClaimOrder | .s15ClaimOrder | .s16ClaimOrder
  | .s22LeaseOrder | .s37FineOrImprisonment => true
  | .s37WitnessSummonsOrDocProduction | .otherOrder => false

def sindhIncAppealTimelyDays (kind : SindhIncOrderKind) (orderDay appealDay : Nat) : Bool :=
  sindhIncOrderAppealable kind && withinWindow orderDay appealDay (6 * 7)

/-- Section 31(1) with the Limitation Act, 1908 `ss. 4, 12, 29(2)` special-law overlay
(extra non-overlapping certified-copy days + closed-court next-open-day carry). -/
def sindhIncAppealTimelyWithLimitationOverlay (kind : SindhIncOrderKind)
    (orderDay appealDay extraCopyExcludedDays : Nat)
    (expiresOnClosedCourt : Bool) (closedCarryDays : Nat) : Bool :=
  sindhIncOrderAppealable kind &&
  withinSpecialLimitationWindow orderDay appealDay (6 * 7) extraCopyExcludedDays
    expiresOnClosedCourt closedCarryDays

/-- **Sindh Incumbered Estates ss. 29 & 31 exact 6-week (`42`-day) appeal clock, s. 37 fine-only
appealability, Limitation Act overlay, and s. 27(2)-vs.-s. 19 restoration rule.** -/
theorem sindhInc_appeal_and_restored_alienation :
    sindhIncAppealTimelyDays .s14ClaimOrder 0 42 = true ∧
    sindhIncAppealTimelyDays .s14ClaimOrder 0 43 = false ∧
    sindhIncAppealTimelyDays .s37FineOrImprisonment 10 52 = true ∧
    sindhIncAppealTimelyDays .s37WitnessSummonsOrDocProduction 10 52 = false ∧
    sindhIncAppealTimelyDays .otherOrder 0 5 = false ∧
    sindhIncAppealTimelyWithLimitationOverlay .s14ClaimOrder 0 47 4 true 1 = true ∧
    sindhIncAppealTimelyWithLimitationOverlay .s14ClaimOrder 0 48 4 true 1 = false ∧
    sindhIncS29DoesNotBarBeyondLifeAlienation .s27_2TerminationOfManagement false false = false ∧
    sindhIncS29DoesNotBarBeyondLifeAlienation .s27_2TerminationOfManagement true false = true ∧
    sindhIncS29DoesNotBarBeyondLifeAlienation .s27_2TerminationOfManagement false true = true ∧
    sindhIncS29DoesNotBarBeyondLifeAlienation .s19RelinquishmentOfManagement false false = true := by
  decide +kernel

/-! ## 3. Punjab Laws Act, 1872 (Act No. IV of 1872) -/

def punjabDecisionP4Text : StatutoryText :=
  { act := "Punjab Laws Act, 1872 (IV of 1872)"
    citation := "ss. 2, 5(a)"
    pdfFile := punjabPdf
    pdfPage := 4
    verbatim := "2. Local extent. It extends to the 2 territories comprised in the Punjab, | 5. Decisions in certain cases to be according to Native law.-In questions regarding succession, special property of females betrothal, marriage, divorce, dower, adoption, guardianship, minority, bastardy, family relations, wills, legacies, gifts, partitions, or any religious usage or institution, the rule of decision shall be- (a) Where the parties are not Muslims, any custom applicable to the parties concerned, which is not contrary to justice, equity or good conscience, and has not been by this or any other enactment altered or abolished, and has not been declared to be void by any competent authority;" }

def punjabDecisionP5Text : StatutoryText :=
  { act := "Punjab Laws Act, 1872 (IV of 1872)"
    citation := "ss. 5(b), 6, 7"
    pdfFile := punjabPdf
    pdfPage := 5
    verbatim := "the Hindu law, in cases where the parties are Hindus, except in so far as such law has been altered or abolished by legislative enactment, or is opposed to the provisions of this Act, or has been modified by any such custom as is above referred to. | 6. Decisions in cases not specially provided for.-In cases not otherwise specially provided for, the Judges shall decide according to justice, equity and good conscience. | 7. Local customs and mercantile usages when valid.-All local customs and mercantile usages shall be regarded as valid, unless they are contrary to justice, equity or good conscience, or have, before the passing of this Act, been declared to be void by any competent authority." }

/-- Religious community of parties for Punjab Laws Act, 1872 s. 5 (post-Ord. XXVII of 1981 text). -/
inductive PunjabPartyCommunity where
  | muslim
  | hindu
  | otherNonMuslim
  deriving DecidableEq, Repr

/-- Governing rule of decision returned by ss. 5–6 of the Punjab Laws Act, 1872. -/
inductive PunjabRuleOfDecision where
  | statutoryRule
  | custom
  | hinduLaw
  | governedByShariatStatutes
  | justiceEquityGoodConscience
  deriving DecidableEq, Repr

/-- Sections 5–6 (post-1981 printed text):
* On a non-enumerated matter (`!enumeratedS5Matter`), s. 6 (`justice, equity and good conscience`)
  is **strictly residual** (`"In cases not otherwise specially provided for"`): if another statute
  specially provides for the case (`coveredBySpecificStatute = true`), `.statutoryRule` governs!
* On an enumerated s. 5 personal/family/succession question:
  - if parties are Muslims, s. 5(a) excludes them and s. 5(b)'s Muslim branch was omitted by Ord.
    XXVII of 1981 (superseded by the Muslim Personal Law (Shariat) Application statutes, fn. 5);
  - if parties are non-Muslims and a valid, unaltered, non-void custom applies, custom governs
    (`s. 5(a)`);
  - otherwise, if parties are Hindus, s. 5(b) applies Hindu law **EXCEPT** insofar as altered or
    abolished by legislative enactment or opposed to the provisions of this Act
    (`statutorilyDisplacedOrOpposedToAct || coveredBySpecificStatute` yields `.statutoryRule`!);
  - otherwise (other non-Muslims with no applicable custom), `.statutoryRule` governs if specially
    provided for by statute, else residual s. 6 `.justiceEquityGoodConscience`. -/
def punjabRuleOfDecision
    (enumeratedS5Matter coveredBySpecificStatute : Bool)
    (comm : PunjabPartyCommunity)
    (applicableCustom customConformsJEGC customAlteredByStatute customDeclaredVoid
     statutorilyDisplacedOrOpposedToAct : Bool) :
    PunjabRuleOfDecision :=
  if !enumeratedS5Matter then
    if coveredBySpecificStatute then .statutoryRule else .justiceEquityGoodConscience
  else
    match comm with
    | .muslim => .governedByShariatStatutes
    | .hindu =>
        if applicableCustom && customConformsJEGC && !customAlteredByStatute && !customDeclaredVoid
        then .custom
        else if statutorilyDisplacedOrOpposedToAct || coveredBySpecificStatute
        then .statutoryRule
        else .hinduLaw
    | .otherNonMuslim =>
        if applicableCustom && customConformsJEGC && !customAlteredByStatute && !customDeclaredVoid
        then .custom
        else if coveredBySpecificStatute
        then .statutoryRule
        else .justiceEquityGoodConscience

/-- Section 7: validity of a local custom or mercantile usage. -/
def punjabLocalCustomValid (contraryToJEGC declaredVoidBeforeAct : Bool) : Bool :=
  !contraryToJEGC && !declaredVoidBeforeAct

/-- **Punjab Laws Act ss. 5–7 exact decision hierarchy, statutory displacement over s. 5(b) and
residual s. 6, and post-1981 Muslim carve-out.** -/
theorem punjab_s5_s6_s7_decision_hierarchy :
    punjabRuleOfDecision true false .muslim true true false false false =
      .governedByShariatStatutes ∧
    punjabRuleOfDecision true false .hindu true true false false false = .custom ∧
    punjabRuleOfDecision true false .hindu true false false false false = .hinduLaw ∧
    punjabRuleOfDecision true false .hindu false true false false false = .hinduLaw ∧
    punjabRuleOfDecision true false .hindu false true false false true = .statutoryRule ∧
    punjabRuleOfDecision true true .hindu false true false false false = .statutoryRule ∧
    punjabRuleOfDecision true false .otherNonMuslim true true false false false = .custom ∧
    punjabRuleOfDecision true false .otherNonMuslim false true false false false =
      .justiceEquityGoodConscience ∧
    punjabRuleOfDecision false false .hindu true true false false false =
      .justiceEquityGoodConscience ∧
    punjabRuleOfDecision false true .hindu true true false false false = .statutoryRule ∧
    punjabLocalCustomValid false false = true ∧
    punjabLocalCustomValid true false = false ∧
    punjabLocalCustomValid false true = false := by
  decide +kernel

def punjabWatchmenTaxP7Text : StatutoryText :=
  { act := "Punjab Laws Act, 1872 (IV of 1872)"
    citation := "ss. 39B, 39D"
    pdfFile := punjabPdf
    pdfPage := 7
    verbatim := "Person obstructing watchman or headman may be arrested without warrant.-Any person who obstructs such watchman or headman in the discharge of such duties may be arrested without warrant by a Police-officer or by any watchman or village-headman empowered in this behalf by the Provincial Government. | Objections to taxation.-Any inhabitant of such town or village objecting to the taxation thus proposed may, within fifteen days from the publication of such notice, send his objection in writing to the Deputy Commissioner. Procedure thereon.-After the expiry of fifteen days from the publication of the notice, the Deputy Commissioner may submit for the information of lthe Provincial Government a report of the proposal made by him. Such report shall contain specific mention of the objections (if any) urged to his proposal and his opinion on such objections. No such tax shall be levied until it has, upon such report, been approved by the Provincial Government." }

/-- Section 39D: inhabitants have 15 days from public notice (`noticeDay .. noticeDay + 15`,
excluding publication day per General Clauses Act s. 9) to lodge written objections; the Deputy
Commissioner may submit his report ONLY **strictly after the expiry** of those 15 days
(`strictlyAfterExpiry noticeDay reportDay 15`, beginning on `noticeDay + 16`), so day `n + 15`
objections are still timely and cannot be bypassed by an early report; and no tax may be levied
until approved by the Provincial Government upon that report. -/
def punjabS39DObjectionTimely (noticeDay objectionDay : Nat) : Bool :=
  withinWindow noticeDay objectionDay 15

def punjabS39DReportPermitted (noticeDay reportDay : Nat) : Bool :=
  strictlyAfterExpiry noticeDay reportDay 15

def punjabS39DTaxLevyLawful (noticeDay reportDay : Nat) (provGovtApproved : Bool) : Bool :=
  punjabS39DReportPermitted noticeDay reportDay && provGovtApproved

/-- **Punjab Laws Act s. 39D strict 15-day local police-tax clock:** day `n + 15` is still inside
the objection window (report/levy NOT permitted); day `n + 16` is strictly after expiry. -/
theorem punjab_s39D_fifteen_day_clock (n : Nat) :
    punjabS39DObjectionTimely n (n + 15) = true ∧
    punjabS39DObjectionTimely n (n + 16) = false ∧
    punjabS39DReportPermitted n (n + 15) = false ∧
    punjabS39DReportPermitted n (n + 16) = true ∧
    punjabS39DTaxLevyLawful n (n + 15) true = false ∧
    punjabS39DTaxLevyLawful n (n + 16) false = false ∧
    punjabS39DTaxLevyLawful n (n + 16) true = true := by
  have hb := strictlyAfterExpiry_boundary n (n + 15) 15
  refine ⟨hb.1.1, hb.2.1.1, hb.1.2, hb.2.1.2, ?_, ?_, ?_⟩
  · show (strictlyAfterExpiry n (n + 15) 15 && true) = false
    rw [hb.1.2]; rfl
  · show (strictlyAfterExpiry n (n + 16) 15 && false) = false
    rw [z_and_false_right]
  · show (strictlyAfterExpiry n (n + 16) 15 && true) = true
    rw [hb.2.1.2]; rfl

def punjabTrackLawP8Text : StatutoryText :=
  { act := "Punjab Laws Act, 1872 (IV of 1872)"
    citation := "s. 42"
    pdfFile := punjabPdf
    pdfPage := 8
    verbatim := "If such headman or watchman do not forthwith give such assistance, or if the inhabitants of such village do not afford full opportunity for search in their houses for the offenders, or, if from the circumstances of the case, there shall appear good reason to believe that the inhabitants of such village, or any of them were conniving at the offence or at the escape of the offenders, and such offenders cannot be traced beyond the village, the Magistrate of that District may, with the previous sanction of the Commissioner of the Division inflict a fine upon such village not exceeding five hundred rupees, except in the case of stolen property over five hundred rupees in value, in which case the fine shall not exceed the value of such property. Appeal to High Court.-An appeal against all convictions under this section shall lie to the High Court of West Pakistan. | in the case of stolen property recovered through the agency of a tracker, may direct that such property be not restored to its owner until he has paid to such tracker such fee, not exceeding one-fourth part of the value of the stolen property, as the said Magistrate seems fit." }

/-- Section 42 track-law village fine ceiling: Rs. 500 ordinarily, or `stolenPropertyValueRs`
whenever `stolenPropertyValueRs > 500` — i.e., exactly `max 500 stolenPropertyValueRs`! -/
def punjabS42VillageFineMax (stolenPropertyValueRs : Nat) : Nat :=
  max 500 stolenPropertyValueRs

/-- Section 42 village fine preconditions & numeric ceiling: requires ALL of:
1. Statutory misconduct/tracing basis (`statutoryGroundAndUntraced`: headman/watchman withheld
   assistance, or inhabitants failed to afford full house-search opportunity, or good reason to
   believe inhabitants connived at offence/escape, AND offenders cannot be traced beyond the
   village);
2. Previous sanction of the Commissioner of the Division (`commissionerSanction`); and
3. Positive fine `≤ max 500 stolenPropertyValueRs`. -/
def punjabS42VillageFineLawful (statutoryGroundAndUntraced commissionerSanction : Bool)
    (stolenPropertyValueRs fineRs : Nat) : Bool :=
  statutoryGroundAndUntraced && commissionerSanction &&
  decide (0 < fineRs) &&
  decide (fineRs ≤ punjabS42VillageFineMax stolenPropertyValueRs)

/-- Section 42 tracker fee preconditions & ceiling: applies ONLY where stolen property was
actually **recovered through the agency of a tracker** (`stolenPropertyRecoveredThroughTracker`),
capped at one-fourth (`1/4`) of the stolen property's value. -/
def punjabS42TrackerFeeLawful (stolenPropertyRecoveredThroughTracker : Bool)
    (stolenPropertyValueRs feeRs : Nat) : Bool :=
  stolenPropertyRecoveredThroughTracker &&
  fractionAtMost feeRs stolenPropertyValueRs 1 4

/-- **Punjab Laws Act s. 42 track-law fine and `1/4` tracker-fee preconditions & ceilings:** when
stolen property is worth `≤ Rs. 500`, the ceiling is fixed at Rs. 500; when `> Rs. 500`, the
ceiling rises to the stolen property's value; and neither fine nor tracker fee is lawful without
its statutory misconduct/recovery basis. -/
theorem punjab_s42_track_law_bounds (v : Nat) :
    (v ≤ 500 → punjabS42VillageFineMax v = 500) ∧
    (500 ≤ v → punjabS42VillageFineMax v = v) ∧
    punjabS42VillageFineLawful true true 400 500 = true ∧
    punjabS42VillageFineLawful false true 400 500 = false ∧
    punjabS42VillageFineLawful true true 400 501 = false ∧
    punjabS42VillageFineLawful true true 1200 1200 = true ∧
    punjabS42VillageFineLawful true true 1200 1201 = false ∧
    punjabS42VillageFineLawful true false 400 100 = false ∧
    punjabS42TrackerFeeLawful true 1000 250 = true ∧
    punjabS42TrackerFeeLawful false 1000 250 = false ∧
    punjabS42TrackerFeeLawful true 1000 251 = false ∧
    punjabS42TrackerFeeLawful true 0 0 = false := by
  refine ⟨fun h => z_max_eq_left h, fun h => z_max_eq_right h, ?_⟩
  decide +kernel

def punjabRulesP9Text : StatutoryText :=
  { act := "Punjab Laws Act, 1872 (IV of 1872)"
    citation := "ss. 43, 47, 48, 50, 50A (opening)"
    pdfFile := punjabPdf
    pdfPage := 9
    verbatim := "43. Control of slaughter of kine and sale of beef.-The slaughter of kine and the sale of beef shall not take place except * * * subject to rules to be from time to time, either generally or in any particular instance, prescribed by the Provincial Government. | 47. Crossing of streams on buoys or skins.-No person shall cross any river or stream on a buoy or inflated skin, nor shall have in his possession or custody any buoy or skin for the purpose of being used in crossing any river or stream, except * * * subject to rules to be from time to time either generally or in any particular instance, prescribed by the Provincial Government. 48. Use of pasturage or natural product of Government land.-No person shall make use of the pasturage or other natural product of any land being the property of the Government, except with the consent and subject to rules to be from time to time, either generally or in any particular instance, prescribed by the government concerned. | 50. Power to make rules as to matters mentioned in sections 43 to 48.-The Provincial Government may from time to time make rules as to the matters mentioned in sections 43,47 and 48 inclusive. | 50A. Conditions of validity of rules hereafter made under this Act.-Rules made under this Act shall not be valid unless:" }

def punjabPenaltyP10Text : StatutoryText :=
  { act := "Punjab Laws Act, 1872 (IV of 1872)"
    citation := "ss. 50A(a)-(b), 50B"
    pdfFile := punjabPdf
    pdfPage := 10
    verbatim := "(a) they are consistent with the laws for the time being in force in the Punjab; (b) they are published in the official Gazette; | 50B. Penalties for beach of rules.-Whoever breaks any rule made by the Provincial Government under this Act shall be punished with imprisonment for a term which may extend to six months, or with fine which may extend to fifty rupees, or with both." }

/-- Regulated activities under ss. 43, 47, and 48. Notice the 1878 amendment asymmetry:
ss. 43 & 47 require compliance with Provincial Government rules alone (`"with the consent and"`
repealed by Act XII of 1878, s. 6), whereas s. 48 STILL requires BOTH consent AND compliance
with rules! -/
inductive PunjabRegulatedActivity where
  | kineSlaughterOrBeefSale
  | streamCrossingBuoyOrSkin
  | govtLandPasturageOrProduct
  deriving DecidableEq, Repr

def punjabActivityLawful (act : PunjabRegulatedActivity)
    (hasGovtConsent compliesWithRules : Bool) : Bool :=
  match act with
  | .kineSlaughterOrBeefSale | .streamCrossingBuoyOrSkin => compliesWithRules
  | .govtLandPasturageOrProduct => hasGovtConsent && compliesWithRules

/-- Section 50A: **necessary** statutory conditions (`"shall not be valid unless"`) for rules
made under the Punjab Laws Act: consistency with Punjab laws AND publication in the official
Gazette. Meeting s. 50A does NOT affirmatively validate a rule that is ultra vires the Act! -/
def punjabS50AConditionsMet (consistentWithPunjabLaws publishedInGazette : Bool) : Bool :=
  consistentWithPunjabLaws && publishedInGazette

/-- Section 50B penalty band (note printed heading typo `"beach"` for `"breach"`): imprisonment
up to 6 months (either description via General Clauses Act, 1897 s. 3(26)), or fine up to Rs. 50,
or both. -/
def punjabS50BBand : SentenceBand :=
  { termUnit := .months, minTerm := 0, maxTerm := 6, minFineRs := 0, maxFineRs := some 50,
    reqKind := .eitherDescription, mode := .eitherOrBoth }

/-- **Punjab Laws Act ss. 43, 47, 48, 50A & 50B consent asymmetry, necessary rule conditions, and
penalty band.** -/
theorem punjab_s50A_and_s50B :
    punjabActivityLawful .kineSlaughterOrBeefSale false true = true ∧
    punjabActivityLawful .streamCrossingBuoyOrSkin false true = true ∧
    punjabActivityLawful .govtLandPasturageOrProduct false true = false ∧
    punjabActivityLawful .govtLandPasturageOrProduct true true = true ∧
    punjabS50AConditionsMet true true = true ∧
    punjabS50AConditionsMet true false = false ∧
    punjabS50AConditionsMet false true = false ∧
    sentenceWithinBand punjabS50BBand 6 .rigorous 50 true = true ∧
    sentenceWithinBand punjabS50BBand 6 .simple 0 true = true ∧
    sentenceWithinBand punjabS50BBand 0 .simple 50 true = true ∧
    sentenceWithinBand punjabS50BBand 0 .simple 0 true = false ∧
    sentenceWithinBand punjabS50BBand 7 .simple 0 true = false ∧
    sentenceWithinBand punjabS50BBand 0 .simple 51 true = false := by
  decide +kernel

/-! ## 4. Sindh Revenue Jurisdiction Act, 1876 (Act No. X of 1876) -/

def sindhRevExtentP2Text : StatutoryText :=
  { act := "Sindh Revenue Jurisdiction Act, 1876 (X of 1876)"
    citation := "s. 1"
    pdfFile := sindhRevPdf
    pdfPage := 2
    verbatim := "1.Short Tittle and extent.-(1) This Act may be called the Sindh Revenue Jurisdiction Act, 1876 (2) It extends to * * * Sindh and the Karachi Division, but not so as to affect any of the provisions of Act XXIII of 1871." }

def sindhRevBarsP3Text : StatutoryText :=
  { act := "Sindh Revenue Jurisdiction Act, 1876 (X of 1876)"
    citation := "s. 4(a), duplicate (a), (c), (d)"
    pdfFile := sindhRevPdf
    pdfPage := 3
    verbatim := "4. Bar of certain suits.___ Subject to the exceptions hereinafter appearing no Civil Court shall exercise jurisdiction as to any of the following matters: | claims against the Government relating to lands held under treaty or to lands granted or held as saranjam, or on other political tenure, or to lands declared by the Provincial Government or any officer duly authorized in that behalf to be held for service; (a) objections-to the amount or incidence of any assessment of land-revenue authorized by the Provincial Government, or to the mode of assessment, or to the principal on which such assessment is fixed, | (c) claims connected with or arising out of any proceedings for the realization of land-revenue or the rendering of assistance by the Provincial Government or any officer duly authorized in hat behalf to superior holders or occupants for the recovery of their dues from inferior holders or tenants; claims to set aside, on account of irregularity, mistake or any other ground except fraud, sales for arrears of land-revenue; (d) claims against the Government____" }

def sindhRevBarsP4Text : StatutoryText :=
  { act := "Sindh Revenue Jurisdiction Act, 1876 (X of 1876)"
    citation := "s. 4(e)-(g) and Proviso (h)-(k)"
    pdfFile := sindhRevPdf
    pdfPage := 4
    verbatim := "(e) the distribution of land or allotment of land-revenue on partition of any estate under 1Bombay Act IV of 1868 or any other law for the time being in force; (3) to have any such entry either omitted or amended; (f) claims against the Government___ to hold land wholly or partially free from payment of land-revenue or to receive payments charged on or payable out of the land-revenue, or to set aside any cess or rate authorized by the Provincial Government under the provisions of any law for the time being in force, or respecting the occupation of waste or vacant land belonging to the Government; (g) claims regarding boundaries fixed under 6Bombay Act No. I of 1865, or any other law for the time being in force, or to set aside any order passed by a competent officer under any such law with regard to boundary marks: Proviso. Provided that, if any person claim to hold wholly or partially exempt from payment. of land-revenue under (h) any enactment for the time being in force expressly creating an exemption not before existing in favour of an individual or of any class of persons, or expressly confirming such an exemption on the ground of its being shown in a public record, or of its having existed for a specified term of years, or (i) an instrument or sanad given by or by order of the Provincial Government under 8Bombay Act No. II of 1863 section 1, clause first, or 9Bombay Act No. VII of 1863 section 2, clause first, or (j) any other written grant by the British Government expressly creating or confirming such exemption, or (k) a Judgment by a Court of Law, or an adjudication duly passed by a competent officer under 10Bombay Regulation XVII of 1827 Chapter X, or under 11Act No. XI of 1852, which declares the particular property in dispute to be exempt, such claim shall be cognizable in the Civil Courts." }

def sindhRevSavingsP5Text : StatutoryText :=
  { act := "Sindh Revenue Jurisdiction Act, 1876 (X of 1876)"
    citation := "s. 4 Illustration (2) to (h) and s. 5"
    pdfFile := sindhRevPdf
    pdfPage := 5
    verbatim := "There is no exemption not before existing created by enactment, and A’s claim is cognizable in a Civil Court. | 5. Saving of certain suits.___ Nothing in section 4 shall be held to prevent the Civil Courts from entertaining the following suits: (a) suits lagainst the Government to contest the amount claimed, or paid under protect, or recovered, as land revenue, on the ground that such amount is in excess of the amount authorized in that behalf by the Provincial Government, or that such amount had, previous to such claim, payment or recovery, been satisfied, in whole or in part, or that the plaintiff, or the person whom he represents, is not the person liable for such amount; (b) suits between private parties for the purpose of establishing any private right, although it may be affected by any entry in any record of revenue-surveyor settlement or in any village-papers; (c) suits between superior holders or occupants and inferior holders or tenants regarding the dues claimed or recovered from the latter; and nothing in section 4, clause (g), shall be held to prevent the Civil Courts from entertaining suits, other than suits lagainst the Government, for possession of any land being a whole survey number or a recognized share of a survey-number;" }

/-- Subject-matter categories of suits governed by ss. 4–5 of the Sindh Revenue Jurisdiction Act,
1876. (Note primary-source printing defects in s. 4: duplicate label `(a)` / missing `(b)`, and
sub-clause `(3)` of `(d)` misplaced after `(e)`.) -/
inductive SindhRevSuitMatter where
  | politicalOrServiceLandVsGovt
  | assessmentObjection
  | revenueRealizationOrAssistance
  | setAsideRevenueSale
  | surveyOrSettlementEntryVsGovt
  | partitionAllotment
  | revenueExemptionClaimVsGovt
  | cessOrGovtWasteLandVsGovt
  | boundaryOrBoundaryMark
  | ordinaryCivilMatter
  deriving DecidableEq, Repr

/-- Statutory saving / exception grounds under s. 4 (fraud; Proviso `(h)–(k)`) and s. 5. -/
structure SindhRevSuitContext where
  matter                          : SindhRevSuitMatter
  againstGovt                     : Bool
  allegesFraud                    : Bool
  hasProvisoHToKExemptionBasis    : Bool
  s5aExcessOrSatisfiedOrNotLiable : Bool
  s5bPrivateRightBetweenPrivate   : Bool
  s5cSuperiorVsInferiorDues       : Bool
  isSuitForPossession             : Bool
  s5WholeOrRecognizedSurveyShare  : Bool
  deriving DecidableEq, Repr

/-- Sections 4–5: whether a Civil Court is NOT barred by s. 4 from entertaining the suit.
Notice s. 5's final paragraph: the saving from s. 4(g) applies **ONLY** to non-Government
**suits for possession** (`isSuitForPossession = true`) of a whole survey-number or recognized
share of a survey-number — a boundary-mark order challenge NOT for possession remains barred!
(For suits against Government on a Revenue-officer's act/omission, s. 11's appeal-exhaustion bar
applies cumulatively below.) -/
def sindhRevS4S5Cognizable (c : SindhRevSuitContext) : Bool :=
  if c.s5aExcessOrSatisfiedOrNotLiable && c.againstGovt then true
  else if c.s5bPrivateRightBetweenPrivate && !c.againstGovt then true
  else if c.s5cSuperiorVsInferiorDues then true
  else
    match c.matter with
    | .politicalOrServiceLandVsGovt   => !c.againstGovt
    | .assessmentObjection            => false
    | .revenueRealizationOrAssistance => false
    | .setAsideRevenueSale            => c.allegesFraud
    | .surveyOrSettlementEntryVsGovt  => !c.againstGovt
    | .partitionAllotment             => false
    | .revenueExemptionClaimVsGovt    => !c.againstGovt || c.hasProvisoHToKExemptionBasis
    | .cessOrGovtWasteLandVsGovt      => !c.againstGovt
    | .boundaryOrBoundaryMark         =>
        !c.againstGovt && c.isSuitForPossession && c.s5WholeOrRecognizedSurveyShare
    | .ordinaryCivilMatter            => true

/-- **Primary-source Illustration (2) printed discordance:** Proviso `(h)` makes a revenue-
exemption claim against Government cognizable ONLY when an exemption is expressly created or
confirmed by enactment (or under `(i)–(k)`). Yet Illustration (2) on p. 5 of the Pakistan Code PDF
prints `"There is no exemption not before existing created by enactment, and A's claim is
cognizable in a Civil Court"`, conflicting with Proviso `(h)`'s operative rule (a discordance
consistent with an omitted `"not"`, though the PDF prints no editorial note). -/
def sindhRevIllus2PrintedOutcome : Bool := true

def sindhRevIllus2Context : SindhRevSuitContext :=
  { matter := .revenueExemptionClaimVsGovt, againstGovt := true, allegesFraud := false,
    hasProvisoHToKExemptionBasis := false, s5aExcessOrSatisfiedOrNotLiable := false,
    s5bPrivateRightBetweenPrivate := false, s5cSuperiorVsInferiorDues := false,
    isSuitForPossession := false, s5WholeOrRecognizedSurveyShare := false }

/-- **Sindh Revenue Jurisdiction ss. 4–5 matrix, s. 4(g)/s. 5 possession-only saving, fraud/
Proviso overrides, and Illustration (2) printed discordance.** -/
theorem sindhRev_s4_s5_and_illus2_anomaly :
    sindhRevS4S5Cognizable sindhRevIllus2Context = false ∧
    sindhRevS4S5Cognizable sindhRevIllus2Context ≠ sindhRevIllus2PrintedOutcome ∧
    sindhRevS4S5Cognizable { sindhRevIllus2Context with hasProvisoHToKExemptionBasis := true } = true ∧
    sindhRevS4S5Cognizable
      { sindhRevIllus2Context with matter := .setAsideRevenueSale, allegesFraud := false } = false ∧
    sindhRevS4S5Cognizable
      { sindhRevIllus2Context with matter := .setAsideRevenueSale, allegesFraud := true } = true ∧
    sindhRevS4S5Cognizable
      { sindhRevIllus2Context with
          matter := .assessmentObjection, s5aExcessOrSatisfiedOrNotLiable := true } = true ∧
    sindhRevS4S5Cognizable
      { sindhRevIllus2Context with
          matter := .boundaryOrBoundaryMark, againstGovt := false,
          isSuitForPossession := true, s5WholeOrRecognizedSurveyShare := true } = true ∧
    sindhRevS4S5Cognizable
      { sindhRevIllus2Context with
          matter := .boundaryOrBoundaryMark, againstGovt := false,
          isSuitForPossession := false, s5WholeOrRecognizedSurveyShare := true } = false ∧
    sindhRevS4S5Cognizable
      { sindhRevIllus2Context with
          matter := .boundaryOrBoundaryMark, againstGovt := true,
          isSuitForPossession := true, s5WholeOrRecognizedSurveyShare := true } = false := by
  decide +kernel

def sindhRevExhaustionAndRefP6Text : StatutoryText :=
  { act := "Sindh Revenue Jurisdiction Act, 1876 (X of 1876)"
    citation := "ss. 6, 7, 11, 12"
    pdfFile := sindhRevPdf
    pdfPage := 6
    verbatim := "6. Bar of certain suits against Revenue-officers.___ Revenue-officers shall not be liable to be sued for damages in any Civil Court for any act bona-fide done or ordered to be done by them as such in pursuance of the provisions of any law for the time being in force. | 7. Punishment or prosecution of Revenue-officers no bar to civil remedies. Nothing in any law for the time being in force which authorizes the punishment departmentally of any Revenue-officer for any offence or breach of duty, or which sanctions his prosecution criminally for such offence or breach, shall be held to bar any remedy which may be had in the Civil Court against such officer. | 11. Suits not to be entertained unless plaintiff has exhausted right of appeal.___ No Civil Court shall entertain any suit lagainst the Government on account of any act or omission of any Revenue-officer unless the plaintiff first proves that, previously to bringing his suit, he has presented all such appeals allowed by the law for the time being in force as, within the period of limitation allowed for bringing such suit, it was possible to present. | 12. Power of Government to refer questions for decision of High Court.-If, in the trial or investigation of any suit, claim or objection which, but for the passing of this Act, might have been tried or investigated by a Civil Court, there arises any question on which * * * the Provincial Government desires to have the decision of the High Court," }

def sindhRevBenchP7Text : StatutoryText :=
  { act := "Sindh Revenue Jurisdiction Act, 1876 (X of 1876)"
    citation := "ss. 13, 14, 16"
    pdfFile := sindhRevPdf
    pdfPage := 7
    verbatim := "13. Power of Civil Judge to refer questions of jurisdiction to High Court.___ If in any suit instituted, or in any appeal presented, in a Civil Court, the Judge doubts whether he is precluded by this Act from taking cognizance of the suit or appeal, he may refer the matter to the High Court. | 14. Composition of Bench.___ Every reference under section 12 or section 13 shall be heard by a Bench consisting of such number of Judges, not less than three, as the Chief Justice from time to time directs. | by certificate signed by a Secretary thereto, to require that the trial of any such suit shall have precedence over the trial of any other suit or other civil proceeding then pending" }

/-- Section 6: damages immunity of a Revenue-officer for bona-fide statutory acts (s. 7 confirms
departmental punishment or criminal prosecution never bars an otherwise available civil remedy). -/
def sindhRevOfficerDamagesSuitBarred (bonaFideStatutoryAct : Bool) : Bool :=
  bonaFideStatutoryAct

/-- Section 11: a suit against the Government on account of any act or omission of a Revenue-
officer cannot be entertained unless the plaintiff first proves presentation of all statutory
appeals that were possible to present within the suit's limitation period. -/
def sindhRevS11Entertainable (againstGovtOnOfficerAct : Bool)
    (possibleAppealsPresented : Bool) : Bool :=
  !againstGovtOnOfficerAct || possibleAppealsPresented

/-- Section 14: a High Court Bench hearing a s. 12 or s. 13 reference must consist of at least
3 Judges. -/
def sindhRevReferenceBenchValid (judgesCount : Nat) : Bool :=
  decide (3 ≤ judgesCount)

/-- **Sindh Revenue Jurisdiction ss. 6, 11, 14 immunity, exhaustion, and 3-judge reference Bench.** -/
theorem sindhRev_exhaustion_and_reference_bench :
    sindhRevOfficerDamagesSuitBarred true = true ∧
    sindhRevOfficerDamagesSuitBarred false = false ∧
    sindhRevS11Entertainable true false = false ∧
    sindhRevS11Entertainable true true = true ∧
    sindhRevS11Entertainable false false = true ∧
    sindhRevReferenceBenchValid 2 = false ∧
    sindhRevReferenceBenchValid 3 = true ∧
    sindhRevReferenceBenchValid 5 = true := by
  decide +kernel

/-! ## 5. Waste Lands (Claims) Act, 1863 (Act No. XXIII of 1863) -/

def wasteLandsNoticeP4Text : StatutoryText :=
  { act := "Waste Lands (Claims) Act, 1863 (XXIII of 1863)"
    citation := "s. 1 and fn. 1"
    pdfFile := wasteLandsPdf
    pdfPage := 4
    verbatim := "shall, if the claim or objection be preferred within the period mentioned in the advertisement to be issued for the sale or other disposition of such land, which period shall not be less than three months, proceed to make an enquiry into the claim or objections. | This Act bas been repealed to the extent of Islamabad Capital Territory, see Ordinance No. 27 of. 1981, s. 4 and 3rd Sch." }

def wasteLandsContestP5Text : StatutoryText :=
  { act := "Waste Lands (Claims) Act, 1863 (XXIII of 1863)"
    citation := "ss. 5, 6 and fn. 5"
    pdfFile := wasteLandsPdf
    pdfPage := 5
    verbatim := "Order when final. and if such claimant or objector shall not, within one week from the delivery of such copy, or within such further time as the Collector or other officer as aforesaid, for any special reason to be recorded, shall see fit to grant, give notice in writing to such Collector or other officer as aforesaid that he intends to contest such order, the order shall be final. | 6. Power to order suit to try claim admitted by Collector. The Provincial Government may, within twelve months after the date on which the claim of any claimant of waste land, or the objection of any objector, as aforesaid, shall have been admitted under this Act by the Collector or other officer as aforesaid, direct a suit to be brought to try the claim or objection of the claimant or objector, in a Court constituted as hereinafter provided. | The words \"within thirty days from the delivery of such notice from the Court\" were rep. by the Indian Limitation Act, 1871 (9 of 1871). For limitation, see now the Limitation Act, 1908 (9 of 1908)." }

def limitationArt1WasteLandsOverlayText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "First Schedule, Art. 1"
    pdfFile := limitation1908Pdf
    pdfPage := 14
    verbatim := "1.- To contest an award of the Board of Revenue Under the Waste Lands (Claims) Act, 1863 (XXII of 1863). | Thirty days.. | When notice of the award is delivered to the plaintiff." }

/-- Section 1: advertisement notice period for claims/objections to proposed waste-land sales
must be **not less than 3 completed calendar months** (`atLeastCalendarUnits advertSpan 3`).
Note fn. 1: repealed to the extent of Islamabad Capital Territory by Ord. XXVII of 1981. -/
def wasteLandsAdvertisementPeriodValid (advertSpan : CalendarElapsed) : Bool :=
  atLeastCalendarUnits advertSpan 3

/-- Section 5: claimant's written notice of intention to contest a Collector's rejection or
conditional-sale order must be given within 1 week (`7` days) from delivery of the order copy,
plus `grantedExtensionDays` if granted by the Collector for a special reason recorded in writing. -/
def wasteLandsContestNoticeTimely (deliveryDay noticeDay grantedExtensionDays : Nat)
    (reasonRecorded : Bool) : Bool :=
  let ext := if reasonRecorded then grantedExtensionDays else 0
  withinWindow deliveryDay noticeDay (7 + ext)

/-- Limitation Act, 1908 First Schedule, Art. 1 (governing suits to contest a Board of Revenue
award under s. 5 after the original in-section 30-day clause was repealed by Act IX of 1871,
fn. 5): **30 days from delivery of notice of the award to the plaintiff**, with Limitation Act
`ss. 4, 12` overlay (extra excluded days + closed-court next-open-day carry). -/
def wasteLandsBoardAwardSuitTimely (awardNoticeDeliveryDay suitDay extraExcludedDays : Nat)
    (expiresOnClosedCourt : Bool) (closedCarryDays : Nat) : Bool :=
  withinSpecialLimitationWindow awardNoticeDeliveryDay suitDay 30 extraExcludedDays
    expiresOnClosedCourt closedCarryDays

/-- Section 6 (and s. 23A): Provincial Government (or Board of Revenue / Financial Commissioner)
has 12 exact calendar months from the Collector's admission of a claim/objection to direct a suit
in the Special Court (`withinCalendarUnits admissionToDirection 12`). -/
def wasteLandsGovtSuitDirectionTimely (admissionToDirection : CalendarElapsed) : Bool :=
  withinCalendarUnits admissionToDirection 12

/-- **Waste Lands (Claims) Act ss. 1, 5, 6 and Limitation Act Art. 1 notice, 1-week contest,
30-day award-suit, and 12-month direction clocks.** -/
theorem wasteLands_notice_contest_and_s6_clocks (d : Nat) :
    wasteLandsAdvertisementPeriodValid ⟨true, 2, 29⟩ = false ∧
    wasteLandsAdvertisementPeriodValid ⟨true, 3, 0⟩ = true ∧
    wasteLandsContestNoticeTimely d (d + 7) 0 false = true ∧
    wasteLandsContestNoticeTimely d (d + 8) 0 false = false ∧
    wasteLandsContestNoticeTimely d (d + 10) 3 true = true ∧
    wasteLandsContestNoticeTimely d (d + 10) 3 false = false ∧
    wasteLandsBoardAwardSuitTimely d (d + 30) 0 false 0 = true ∧
    wasteLandsBoardAwardSuitTimely d (d + 31) 0 false 0 = false ∧
    wasteLandsBoardAwardSuitTimely d (d + 31) 0 true 1 = true ∧
    wasteLandsGovtSuitDirectionTimely ⟨true, 12, 0⟩ = true ∧
    wasteLandsGovtSuitDirectionTimely ⟨true, 12, 1⟩ = false := by
  have hb7 := withinWindow_boundary d 7
  have hb10 := withinWindow_boundary d 10
  have hb30 := withinWindow_boundary d 30
  have h10gt7 : ¬ (d + 10 ≤ d + 7) :=
    Nat.not_le_of_gt (Nat.add_lt_add_left (by decide : 7 < 10) d)
  have h31gt30 : ¬ (d + 31 ≤ d + 30) :=
    Nat.not_le_of_gt (Nat.lt_succ_self (d + 30))
  refine ⟨rfl, rfl, hb7.1, hb7.2, hb10.1, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · show (decide (d ≤ d + 10) && decide (d + 10 ≤ d + (7 + 0))) = false
    rw [Nat.add_zero, decide_eq_false h10gt7, z_and_false_right]
  · exact withinSpecialLimitationWindow_extends_plain hb30.1
  · show (decide (d ≤ d + 31) && decide (d + 31 ≤ d + 30 + 0 + 0)) = false
    rw [Nat.add_zero, Nat.add_zero, decide_eq_false h31gt30, z_and_false_right]
  · show (decide (d ≤ d + 31) && decide (d + 31 ≤ d + 30 + 0 + 1)) = true
    rw [Nat.add_zero]
    exact z_and_intro (decide_eq_true (z_le_add_right d 31))
      (decide_eq_true (Nat.le_refl (d + 31)))

def wasteLandsCourtP6Text : StatutoryText :=
  { act := "Waste Lands (Claims) Act, 1863 (XXIII of 1863)"
    citation := "ss. 7, 8"
    pdfFile := wasteLandsPdf
    pdfPage := 6
    verbatim := "a Court consisting of an uneven number of persons, not less than three, of whom the Judge of the district, or the officer presiding in the principal Civil Court of original jurisdiction in the district, by whatever name his office may be designated, shall be one. | Exclusion of officer making original enquiry. Provided that, whenever the Collector, or other officer, by whom the original enquiry was held, is the officer presiding in the principal Civil Court of original jurisdiction in the district, such officer shall not be a member of such Court. | Claims not cognizable in other Courts. and from the date of the issue of such proclamation no other Court shall be competent to entertain any claim or objection belonging to the class of claims or objections for the trial and determination of which such Court is constituted." }

def wasteLandsRefP7Text : StatutoryText :=
  { act := "Waste Lands (Claims) Act, 1863 (XXIII of 1863)"
    citation := "ss. 14, 15, 16"
    pdfFile := wasteLandsPdf
    pdfPage := 7
    verbatim := "14. No appeal or revision. No appeal shall lie from any decision or order passed under this Act, nor shall any such decision or order be open to revision. | When reference obligatory. Provided that it shall be the duty of every Court held under this Act to make such reference to such High Court, or Court of Appeal, if, in any suit under this Act, any question shall arise involving any principle of general importance, or the rights of a class. | But not make final order. but no final order for the sale or other disposition of the land in question in the suit, or for the admission or rejection of any claim or objection which shall be before the Court in such suit, shall be passed, until the receipt of the order of the said High Court, or highest Civil Court of Appeal." }

/-- Section 7 & Proviso: Special Court composition requires an odd number of members `≥ 3`.
* When the District Judge / presiding officer of the principal Civil Court of original jurisdiction
  did **NOT** hold the original enquiry (`principalOfficerHeldOriginalEnquiry = false`), he MUST be
  one of the members (`includesPrincipalCivilCourtOfficer = true`).
* Under the Proviso to s. 7, whenever that presiding officer **WAS** the Collector or other officer
  who held the original enquiry (`principalOfficerHeldOriginalEnquiry = true`), he is disqualified
  and MUST BE **OFF** the bench (`includesPrincipalCivilCourtOfficer = false`), so an odd
  `≥ 3`-member bench excluding him IS valid! -/
def wasteLandsSpecialCourtValid (memberCount : Nat)
    (principalOfficerHeldOriginalEnquiry includesPrincipalCivilCourtOfficer : Bool) : Bool :=
  decide (3 ≤ memberCount) && decide (memberCount % 2 = 1) &&
  (if principalOfficerHeldOriginalEnquiry then
    !includesPrincipalCivilCourtOfficer
   else
    includesPrincipalCivilCourtOfficer)

/-- Section 8: other Courts lose competence to entertain covered claims/objections ONLY **from the
date of the issue of the written proclamation** notifying the Special Court's constitution — NOT
merely upon constitution before proclamation is issued! -/
def wasteLandsOtherCourtExcluded (courtConstituted proclamationIssued : Bool)
    (proclamationDay suitDay : Nat) : Bool :=
  courtConstituted && proclamationIssued && decide (proclamationDay ≤ suitDay)

/-- Section 15 proviso & s. 16: a High Court reference is obligatory when a question involves a
principle of general importance or the rights of a class; while a reference is pending, no final
order may be passed until the High Court's order is received. -/
def wasteLandsReferenceObligatory (generalImportancePrinciple classRights : Bool) : Bool :=
  generalImportancePrinciple || classRights

def wasteLandsFinalOrderPermitted (referencePending highCourtOrderReceived : Bool) : Bool :=
  !referencePending || highCourtOrderReceived

/-- **Waste Lands (Claims) Act ss. 7, 8, 15, 16 Special Court odd-member (`≥ 3`), conflicted-
presiding-officer proviso, proclamation-date exclusivity, and reference rules.** -/
theorem wasteLands_special_court_and_reference :
    wasteLandsSpecialCourtValid 3 false true = true ∧
    wasteLandsSpecialCourtValid 4 false true = false ∧
    wasteLandsSpecialCourtValid 1 false true = false ∧
    wasteLandsSpecialCourtValid 5 false true = true ∧
    wasteLandsSpecialCourtValid 3 false false = false ∧
    wasteLandsSpecialCourtValid 3 true false = true ∧
    wasteLandsSpecialCourtValid 3 true true = false ∧
    wasteLandsOtherCourtExcluded true false 10 15 = false ∧
    wasteLandsOtherCourtExcluded true true 10 9 = false ∧
    wasteLandsOtherCourtExcluded true true 10 10 = true ∧
    wasteLandsReferenceObligatory true false = true ∧
    wasteLandsReferenceObligatory false true = true ∧
    wasteLandsReferenceObligatory false false = false ∧
    wasteLandsFinalOrderPermitted true false = false ∧
    wasteLandsFinalOrderPermitted true true = true ∧
    wasteLandsFinalOrderPermitted false false = true := by
  decide +kernel

def wasteLandsPostSaleP7Text : StatutoryText :=
  { act := "Waste Lands (Claims) Act, 1863 (XXIII of 1863)"
    citation := "s. 18 (opening)"
    pdfFile := wasteLandsPdf
    pdfPage := 7
    verbatim := "18. Limitation as to claims to land sold or dealt with. No claim to any land, or to compensation or damages in respect of any land, sold or otherwise dealt with on account of lthe Provincial Government as waste land, shall be received after the expiration of three years from the date on which such land shall have been delivered by lthe Provincial Government to the purchaser, or otherwise dealt with." }

def wasteLandsPostSaleP8Text : StatutoryText :=
  { act := "Waste Lands (Claims) Act, 1863 (XXIII of 1863)"
    citation := "ss. 18 (provision), 19, 20, 21, 22"
    pdfFile := wasteLandsPdf
    pdfPage := 8
    verbatim := "If within three years after any lands have been delivered by the Provincial Government to the purchaser, or otherwise dealt with, any claimant or objector shall prefer a claim to the land so delivered, or otherwise dealt with, or an objection to such sale, or to compensation or damages in respect thereof, in the Court constituted under this Act for the district in which the land is situate; and shall show good and sufficient reason for not having preferred his claim or objection to the Collector or other officer as aforesaid, within the period limited under section 1 of this Act; | 19. If claim established, possession not to be given, but compensation. In any case in which the land has been sold, if the Court shall be of opinion that the claim of the claimant is established, the Court shall not award the claimant possession of the land in dispute; but shall order him to receive from the Provincial Government Treasury, by way of compensation, a sum equal to the price at which the land was sold, in addition to the costs of suit. 20. When land sold not absolutely, or not sold, but otherwise dealt with. If the land shall have been sold subject to any condition or reservation, or shall not have been sold, but shall have been otherwise dealt with on account of the Provincial Government, and the Court shall be of opinion that the claim to such land, or the objection of an objector, is established, the Court shall award the claimant or objector to receive such sum, in respect of his interest in such land, as shall be awarded in that behalf under the provisions of 3Act, VI of 1857 (for the acquisition of land for public purposes), | 21. Award under two last sections to be in full satisfaction. An award under any of the provisions of the two last preceding sections shall be in full satisfaction of the claim of the claimant or objector; and shall bar any future claim on his part, | 22. Government not barred from awarding compensation for land absolutely sold, though claim be not preferred in time. Nothing in this Act shall be held to prevent the Provincial Government from awarding, to any claimant of waste land sold on account of the Provincial Government, on proof to the satisfaction of the Provincial Government of the claim of such claimant (notwithstanding that he may not have preferred his claim either to the Collector or other officer as aforesaid, or to the proper Court constituted under this Act, within the period prescribed by this Act), such amount as compensation for the said land, within the limits as to amount mentioned in section 19 of this Act, if the land have been sold not subject to any condition or reservation, as to such Provincial Government may seem proper." }

def wasteLandsConditionalExGratiaP9Text : StatutoryText :=
  { act := "Waste Lands (Claims) Act, 1863 (XXIII of 1863)"
    citation := "s. 23"
    pdfFile := wasteLandsPdf
    pdfPage := 9
    verbatim := "23. Compensation for land sold. subject to condition, if claim proved, though not preferred in time. If the land have been sold subject to any condition or reservation, or have been otherwise disposed of, on account of the Provincial Government, and any claim to such land, or objection to the sale or other disposition of the land, shall be proved to the satisfaction of the l Provincial Government, although not preferred to the Collector or other officer as aforesaid, or to the Court constituted under this Act, within the period prescribed by this Act, the l Provincial Government may award to such claimant or objector such amount as to such l Provincial Government may appear to be the value of the interest of such claimant or objector in such land." }

/-- Section 18: post-sale judicial claim is receivable only within 3 exact calendar years from
delivery to the purchaser / dealing with the land (`withinCalendarUnits deliveryToClaim 3`), AND
only if the claimant shows good and sufficient reason for missing the s. 1 advertisement period. -/
def wasteLandsPostSaleClaimReceivable (deliveryToClaim : CalendarElapsed)
    (goodReasonForMissingS1 : Bool) : Bool :=
  goodReasonForMissingS1 && withinCalendarUnits deliveryToClaim 3

/-- Section 19 (unconditional/absolute sale only): on an established post-sale claim for land
sold absolutely, possession is NEVER awarded; the statutory monetary award equals
`salePriceRs + suitCostsRs`. (For land sold subject to a condition/reservation or otherwise dealt
with, s. 20 instead directs valuation of the claimant's interest under land-acquisition law.) -/
def wasteLandsS19AbsoluteSaleAward (salePriceRs suitCostsRs : Nat) : Nat :=
  salePriceRs + suitCostsRs

/-- Section 22 (unconditional/absolute sale only): even when a claim is time-barred under s. 18,
the Provincial Government (or Board of Revenue / Financial Commissioner under s. 23A) may award
discretionary compensation for land sold **not subject to any condition or reservation**, capped at
the s. 19 sale price (`compensationRs ≤ salePriceRs`). (For conditional sales or other dispositions,
s. 23 instead permits awarding what appears to Government to be the value of the claimant's
interest.) -/
def wasteLandsS22AbsoluteSaleExGratiaWithinCap (soldUnconditionally : Bool)
    (salePriceRs compensationRs : Nat) : Bool :=
  soldUnconditionally && decide (compensationRs ≤ salePriceRs)

/-- **Waste Lands (Claims) Act ss. 18, 19, 22 exact 3-year ceiling and unconditional-sale
compensation caps.** -/
theorem wasteLands_three_year_ceiling_and_compensation (p c : Nat) :
    wasteLandsPostSaleClaimReceivable ⟨true, 3, 0⟩ true = true ∧
    wasteLandsPostSaleClaimReceivable ⟨true, 3, 1⟩ true = false ∧
    wasteLandsPostSaleClaimReceivable ⟨true, 1, 0⟩ false = false ∧
    p ≤ wasteLandsS19AbsoluteSaleAward p c ∧
    wasteLandsS22AbsoluteSaleExGratiaWithinCap true p p = true ∧
    wasteLandsS22AbsoluteSaleExGratiaWithinCap true p (p + 1) = false ∧
    wasteLandsS22AbsoluteSaleExGratiaWithinCap false p p = false := by
  refine ⟨rfl, rfl, rfl, z_le_add_right p c,
          decide_eq_true (Nat.le_refl p),
          decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self p)), rfl⟩

/-! ## 6. Revenue Recovery Act, 1890 (Act No. I of 1890) -/

def revRecCertP2Text : StatutoryText :=
  { act := "Revenue Recovery Act, 1890 (I of 1890)"
    citation := "ss. 1(2), 2(3), 3(1)"
    pdfFile := revRecPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan. | (3) “defaulter” means a person from whom an arrear of land-revenue, or a sum recoverable as an arrear of land-revenue, is due, and includes a person who is responsible as surety for the payment of any such arrear or sum. | Where an arrear of land-revenue, or a sum-recoverable as an arrear of land-revenue, is payable to a Collector by a defaulter being or having property in a district other than that in which the arrear accrued or the sum is payable, the Collector of may send to the collector of that other district a certificate in the form as nearly as may be of the schedule, stating- (a) the name of the defaulter and such other particulars as may be necessary for his identification, and (b) the amount payable by him and the account on which it is due." }

def revRecProtestP3Text : StatutoryText :=
  { act := "Revenue Recovery Act, 1890 (I of 1890)"
    citation := "ss. 3(2)-(3), 4(1)-(4), 5, 6(2)"
    pdfFile := revRecPdf
    pdfPage := 3
    verbatim := "(2) The certificate shall be signed by the Collector making it or by any officer to whom such Collector may, by order in writing, delegate this duty, and, save as otherwise provided by this Act, shall be conclusive proof of the matters therein stated. (3) The Collector of the other district shall, on receiving the certificate, proceed to recover the amount stated therein as if it were an arrear of land-revenue which had accrued in his own district. | 4. Remedy available to person denying liability to pay amount recovered under last foregoing section.-(1) When proceedings are taken against a person under the last foregoing section for the recovery of an amount stated in a certificate, that person may, if he denies his liability to pay the amount or any part thereof and pays the same under pro test made in writing at the time of payment and signed by him or his agent, institute a suit for the repayment of the amount or the part thereof so paid. (2) A suit under-sub-section (1) must be instituted in a Civil Court having jurisdiction in the local area in which the office of the Collector who made the certificate is situate, and the suit shall be determined in accordance with the law in force at the place where the arrear accrued or the liability for the payment of the sum arose. (3) In the suit the plaintiff may, notwithstanding anything in the last foregoing section, but subject to the law in force at the place aforesaid, give evidence with respect to any matter stated in the certificate. (4) This section shall apply if under this Act as in force as part of the law of India, or under any other similar Act forming part of the law of India, proceedings are taken against a person in India for the recovery of an amount stated in a certificate made by a Collector in Pakistan. 5. Recovery by Collectors of sums recoverable as arrears of revenue by other public officers or by local authorities. Where any sum is recoverable as an arrear of land-revenue by any public officer other than a Collector or by any local authority, the Collector of the district in which the office of that officer or authority is situate shall, on the request of the officer or authority, proceed to recover the sum as if it were an arrear of land-revenue which has accrued in his own district, and may send a certificate of the amount to be recovered to the Collector of another district under the foregoing provisions of this Act, as if the sum were payable to himself. | (2) The Collector may at any time, by order in writing, withdraw the proclamation, and it shall be deemed to be withdrawn when either the amount stated in the certificate has been recovered or the property has been sold for the recovery of that amount." }

def revRecProclamationP4Text : StatutoryText :=
  { act := "Revenue Recovery Act, 1890 (I of 1890)"
    citation := "ss. 6(3)-(5), 7(a)-(b), 10"
    pdfFile := revRecPdf
    pdfPage := 4
    verbatim := "(3) Any private alienation of the property or of any interest of the defaulter therein, whether by sale, gift, mortgage or otherwise, made after the issue of the proclamation and before the withdrawal thereof, shall be void as lagainst the Government and any person who may purchase the property at a sale held for the recovery of the amount stated in the certificate. (4) Subject to the foregoing provisions of this section, when proceedings are taken against any immoveable property under this Act for the recovery of an amount stated in a certificate the interests of the defaulter alone therein shall be so proceeded against, and no incumbrances created, grants made or contracts entered into by him in 3good faith shall be rendered invalid by reason only of proceedings being taken against those interests. (5) A proclamation under this section shall be made by beat of drum or other customary method and by the posting of a copy thereof on a conspicuous place in or near the property to which it relates. 7. Saving of local laws relating to revenue. Nothing in the foregoing sections shall be construed- (a) to impair any security provided by, or affect the provisions of, any other enactment for the time being in force for the recovery of land-revenue or of sums recoverable as arrears of land-revenue, or (b) to authorize the arrest of any person for the recovery of any tax, payable to the corporation, commissioner, committee, board, council or person having authority over a municipality under any enactment for the time being in force. | 10. Duty of Collectors to remit moneys collected in certain cases. Where a Collector receives a certificate under this Act from a Collector in the other Province or a Collector in India * * he shall remit any sum recovered by him by virtue of that certificate to that Collector, after deducting his expenses in connection with the matter." }

def revRecScheduleP5Text : StatutoryText :=
  { act := "Revenue Recovery Act, 1890 (I of 1890)"
    citation := "Schedule (s. 3(1))"
    pdfFile := revRecPdf
    pdfPage := 5
    verbatim := "who is believed (to be at) ( to have property consisting of at ) in your district." }

def limitationArt16RevRecOverlayText : StatutoryText :=
  { act := "Limitation Act, 1908 (IX of 1908)"
    citation := "First Schedule, Art. 16"
    pdfFile := limitation1908Pdf
    pdfPage := 19
    verbatim := "16.-Against Government to recover money paid under protest in satisfaction of a claim made by the revenue authorities on account of arrears of revenue or on account of demands recoverable as such arrears. | One year. .. | When the payment is made." }

/-- Section 3(1)–(2) & Schedule: validity of an inter-district Collector's certificate requires:
1. Receiving district is different from the issuing district (`!sameDistrict`);
2. **Statutory territorial nexus (`s. 3(1)`):** the defaulter actually is, or has property, in the
   receiving district (`defaulterOrPropertyInReceivingDistrict`);
3. Signed by the issuing Collector or written delegate; and
4. States defaulter identification, amount payable, and account. -/
def revRecCertificateValid (sameDistrict defaulterOrPropertyInReceivingDistrict
    signedByCollectorOrWrittenDelegate hasDefaulterId hasAmountAndAccount : Bool) : Bool :=
  !sameDistrict && defaulterOrPropertyInReceivingDistrict &&
  signedByCollectorOrWrittenDelegate && hasDefaulterId && hasAmountAndAccount

/-- Section 4(1)–(2), (4) & Limitation Act, 1908 First Schedule Art. 16: payment-under-protest
suit maintainability requires:
1. s. 3 (or reciprocal Indian s. 4(4)) proceedings, denial of liability, payment under a
   **written** protest made **at the time of payment** and **signed** by the payer or agent;
2. Institution in a Civil Court having jurisdiction over the **issuing Collector's office**
   (note s. 4(2) choice of law: determined according to the law in force at the place **where the
   arrear accrued or the liability arose**, not necessarily forum law!); and
3. Timeliness under **Limitation Act, 1908 First Schedule, Art. 16**: chronological filing within
   **1 exact calendar year from payment** (`withinCalendarUnits paymentToSuit 1`), or timely via
   an applicable Limitation Act exclusion (such as s. 15(2) statutory notice period or s. 4 closed
   court, `timelyViaLimitationActExclusion`). -/
def revRecS4ProtestSuitMaintainable (s3OrReciprocalProceedings deniesLiability
    paidUnderWrittenProtestAtPayment protestSignedByPayerOrAgent
    filedInIssuingCollectorArea : Bool)
    (paymentToSuit : CalendarElapsed) (timelyViaLimitationActExclusion : Bool) : Bool :=
  s3OrReciprocalProceedings && deniesLiability && paidUnderWrittenProtestAtPayment &&
  protestSignedByPayerOrAgent && filedInIssuingCollectorArea &&
  paymentToSuit.onOrAfterTrigger &&
  (withinCalendarUnits paymentToSuit 1 || timelyViaLimitationActExclusion)

/-- Section 6(2)–(5): proclamation validity, active state, and voidness of private alienations
made after issue and before withdrawal (including deemed withdrawal upon full recovery or sale). -/
def revRecProclamationValid (beatOfDrumOrCustomary conspicuousPosting : Bool) : Bool :=
  beatOfDrumOrCustomary && conspicuousPosting

def revRecProclamationActive (issued writtenWithdrawal fullAmountRecovered propertySold : Bool) :
    Bool :=
  issued && !writtenWithdrawal && !fullAmountRecovered && !propertySold

def revRecAlienationVoidVsGovtAndPurchaser (proclamationActiveAtAlienation : Bool) : Bool :=
  proclamationActiveAtAlienation

/-- Section 7(a)–(b): checks **ONLY** whether s. 7(b) does NOT bar construing ss. 1–6 to
authorize arrest (s. 7(b) prohibits construing the foregoing sections to authorize arrest for
recovering any municipal tax).
**Crucial scope boundary:** returning `true` does **NOT** affirmatively authorize arrest for
non-municipal sums (affirmative arrest authority must exist under the applicable land-revenue
recovery enactment); and s. 7(a) expressly saves other revenue-recovery enactments rather than
imposing a universal ban under every law. -/
def revRecSec7bDoesNotBarArrest (isMunicipalTax : Bool) : Bool :=
  !isMunicipalTax

/-- Section 10: net sum remittable to the issuing Collector (`recoveredRs - expensesRs`). -/
def revRecNetRemittance (recoveredRs expensesRs : Nat) : Nat :=
  recoveredRs - expensesRs

/-- **Revenue Recovery Act ss. 3(1) territorial nexus, 4 (with Art. 16 1-year clock), 6, 7(b), 10
rules and remittance conservation.** -/
theorem revRec_certificate_protest_and_remittance (r e : Nat) (h : e ≤ r) :
    revRecNetRemittance r e + e = r ∧
    revRecCertificateValid false true true true true = true ∧
    revRecCertificateValid false false true true true = false ∧
    revRecCertificateValid true true true true true = false ∧
    revRecS4ProtestSuitMaintainable true true true true true ⟨true, 1, 0⟩ false = true ∧
    revRecS4ProtestSuitMaintainable true true true true true ⟨true, 2, 0⟩ false = false ∧
    revRecS4ProtestSuitMaintainable true true true true true ⟨true, 1, 30⟩ true = true ∧
    revRecS4ProtestSuitMaintainable true true true true true ⟨false, 0, 1⟩ true = false ∧
    revRecS4ProtestSuitMaintainable true true true true false ⟨true, 0, 30⟩ false = false ∧
    revRecS4ProtestSuitMaintainable true true true false true ⟨true, 0, 30⟩ false = false ∧
    revRecProclamationValid true true = true ∧
    revRecProclamationValid true false = false ∧
    revRecProclamationActive true false false false = true ∧
    revRecProclamationActive true false true false = false ∧
    revRecProclamationActive true false false true = false ∧
    revRecSec7bDoesNotBarArrest true = false ∧
    revRecSec7bDoesNotBarArrest false = true := by
  refine ⟨Statutes.z_sub_add_cancel h, ?_⟩
  decide +kernel

/-! ## 7. Usurious Loans Act, 1918 (Act No. X of 1918) -/

def usurious1918ScopeP2Text : StatutoryText :=
  { act := "Usurious Loans Act, 1918 (X of 1918)"
    citation := "ss. 1(2)-(3), 2(3)"
    pdfFile := usurious1918Pdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan. (3) The Provincial Government may, by notification in the official Gazette, direct that it shall not apply to any area, class of persons, or class of transactions which it may specify in its notification. | (3) “Suit to which this Act applies” means any suit(a) for the recovery of a loan made after the commencement of this Act; or (b) for the enforcement of any security taken or any agreement, whether by way of settlement of account or otherwise, made, after the commencement of this Act, in respect of any loan made either before or after the commencement of this Act; or for the redemption of any security given after the commencement of this Act in respect of any loan made either before or after the commencement of this Act." }

def usurious1918ReopenP3Text : StatutoryText :=
  { act := "Usurious Loans Act, 1918 (X of 1918)"
    citation := "s. 3(1), Provisos (i)-(ii), Explanation"
    pdfFile := usurious1918Pdf
    pdfPage := 3
    verbatim := "3. Re-opening of transactions.___ (1) Notwithstanding anything in the Usury Laws Repeal Act, 1855 (XXVIII of 1855), where, in any suit to which this Act applies, whether heard ex-parte or otherwise, the Court has reason to believe,___ (a) that the interest is excessive; and (b) that the transaction was, as between the parties thereto, substantially unfair, the Court may exercise all or any of the following powers, | Provided that, in the exercise of these powers, the Court shall not(i) re-open any agreement purporting to close previous dealings and to create a new obligation which has been entered into by the parties or any persons from whom they claim at a date more than twelve years from the date of the transaction; (ii) do anything which affects any decree of a Court. Explanation.___ In the case of a suit brought on a series of transactions the expression “the transaction” means, for the purposes of proviso (i), the first of such transactions." }

def usurious1918ShieldP4Text : StatutoryText :=
  { act := "Usurious Loans Act, 1918 (X of 1918)"
    citation := "ss. 3(4), 4"
    pdfFile := usurious1918Pdf
    pdfPage := 4
    verbatim := "(4) Nothing in this section shall affect the rights of any transferee for value who satisfies the Court that the transfer to him was bona fide, and that he had at the time of such transfer no notice of any fact which would have entitled the debtor as against the lender to relief under this section. For the purposes of this sub-section, the word “notice” shall have the same meaning as is ascribed to it in Section 4 of the Transfer of Property Act, 1882 (IV of 1882). | 4. Insolvency proceedings. On any application relating to the admission or amount of a proof of a loan in any insolvency proceedings, the Court may exercise the like powers as may be exercised under section 3 by a Court in a suit to which this Act applies." }

def tpaS3NoticeOverlayText : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "s. 3 (notice definition)"
    pdfFile := tpa1882Pdf
    pdfPage := 10
    verbatim := "“a person is said to have notice” of a fact when he actually knows that fact, or when, but for wilful abstention from an inquiry or search which he ought to have made, or gross negligence, he would have known it." }

def tpaS4ContractsOverlayText : StatutoryText :=
  { act := "Transfer of Property Act, 1882 (IV of 1882)"
    citation := "s. 4"
    pdfFile := tpa1882Pdf
    pdfPage := 11
    verbatim := "4. Enactments relating to contracts to be taken as part of Contract Act.- The chapters and sections of this Act which relate to contracts shall be taken as part of the Contract Act, 1872 (IX of 1872). And sections, 54 paragraphs 2 and 3, 59, 107 and 123 shall be read as supplemental to the Registration Act, 1908 (XVI of 1908)." }

/-- Section 3(1) of the Usurious Loans Act, 1918: **conjunctive** trigger (`excessiveInterest &&
substantiallyUnfair`), giving the Court **discretionary** (`may`) power to exercise **all or any**
of the powers listed in s. 3(1)(i)–(iii) (not necessarily reopening, e.g. revising/setting aside
security only; subject to the 12-year closing-agreement proviso, no-affecting-decree proviso, and
s. 3(4) bona-fide transferee safeguard; repealed in West Pakistan by W.P. Ord. XVIII of 1959
s. 6). -/
def usurious1918MayExerciseSec3Powers (coveredSuitOrInsolvency notExempted
    excessiveInterest substantiallyUnfair : Bool) : Bool :=
  coveredSuitOrInsolvency && notExempted && excessiveInterest && substantiallyUnfair

/-- Section 3(1) Provisos (i)–(ii) & Explanation: a closing/settlement agreement may be reopened
ONLY if it does not affect an existing Court decree AND it was entered into within 12 exact
calendar years from the first transaction (`withinCalendarUnits firstTxnToAgreement 12`). -/
def usurious1918ClosingAgreementReopenable (firstTxnToAgreement : CalendarElapsed)
    (affectsCourtDecree : Bool) : Bool :=
  !affectsCourtDecree && withinCalendarUnits firstTxnToAgreement 12

/-- **Primary-source cross-reference anomaly in 1918 s. 3(4) & 1959 s. 4(4):** both statutes
literally print `"section 4 of the Transfer of Property Act, 1882"` for the meaning of `"notice"`,
whereas TPA 1882 defines `"notice"` (actual, constructive, and imputed) in **section 3** while
section 4 integrates contract and registration enactments. -/
def usuriousPrintedNoticeTpaSection : Nat := 4
def tpaActualNoticeDefinitionSection : Nat := 3

/-- Section 3(4) (and W.P. Usurious Loans Ordinance, 1959 s. 4(4)): a transferee for value is
protected ONLY if the **transferee satisfies the Court** (statutory burden on the transferee!)
that the transfer was bona fide AND that at transfer he had NO notice in the full TPA s. 3 sense
— i.e. no actual knowledge, no wilful abstention from inquiry/search or gross negligence, and no
constructive/imputed notice (registration, possession, or agent's notice). -/
def usurious1918TransfereeProtected (forValue transfereeSatisfiesCourtBonaFide
    noActualNotice noWilfulAbstentionOrGrossNegligence
    noConstructiveOrImputedNotice : Bool) : Bool :=
  forValue && transfereeSatisfiesCourtBonaFide &&
  noActualNotice && noWilfulAbstentionOrGrossNegligence && noConstructiveOrImputedNotice

/-- **Usurious Loans Act, 1918 ss. 3 & 4: conjunctive gate, exact 12-year lookback, decree &
full-notice transferee shields, and TPA s. 3/s. 4 printed cross-reference anomaly.** -/
theorem usurious1918_rules :
    usurious1918MayExerciseSec3Powers true true true true = true ∧
    usurious1918MayExerciseSec3Powers true true true false = false ∧
    usurious1918MayExerciseSec3Powers true true false true = false ∧
    usurious1918ClosingAgreementReopenable ⟨true, 12, 0⟩ false = true ∧
    usurious1918ClosingAgreementReopenable ⟨true, 12, 1⟩ false = false ∧
    usurious1918ClosingAgreementReopenable ⟨true, 5, 0⟩ true = false ∧
    usurious1918TransfereeProtected true true true true true = true ∧
    usurious1918TransfereeProtected true true true false true = false ∧
    usurious1918TransfereeProtected true true true true false = false ∧
    usuriousPrintedNoticeTpaSection ≠ tpaActualNoticeDefinitionSection := by
  decide +kernel

/-! ## 8. West Pakistan Usurious Loans Ordinance, 1959 (W.P. Ord. XVIII of 1959) -/

def wpUsurious1959ScopeP2Text : StatutoryText :=
  { act := "West Pakistan Usurious Loans Ordinance, 1959 (W.P. Ord. XVIII of 1959)"
    citation := "ss. 1(2), 3"
    pdfFile := wpUsurious1959Pdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of the Province of West Pakistan, except the Tribal Areas. | 3. Application of the Ordinance. This Ordinance shall apply to all suits pending on or instituted after its commencement, namely:__ 1 (a) for the recovery of a loan made after the twenty-second day of March, Nineteen Hundred and Eighteen;" }

def wpUsurious1959ReopenP3Text : StatutoryText :=
  { act := "West Pakistan Usurious Loans Ordinance, 1959 (W.P. Ord. XVIII of 1959)"
    citation := "s. 4(1) and Provisos"
    pdfFile := wpUsurious1959Pdf
    pdfPage := 3
    verbatim := "(a) that the interest is excessive; or (b) that the transaction was, as between the parties thereto, substantially unfair, the Court shall exercise all or any of the following powers:__ | Provided that in the exercise of these powers, the Court shall not- (i) re-open any agreement purporting to close previous dealings and to create a new obligation which has been entered into by the parties or any persons from whom they claim at a date more than twelve years from the date of the transaction; (ii) do anything which affects any decree of a Court." }

def wpUsurious1959RatesP4Text : StatutoryText :=
  { act := "West Pakistan Usurious Loans Ordinance, 1959 (W.P. Ord. XVIII of 1959)"
    citation := "s. 4(2)(e) and proviso, s. 4(4), s. 5"
    pdfFile := wpUsurious1959Pdf
    pdfPage := 4
    verbatim := "(e) The Court shall deem interest to be excessive if it exceeds seven and a half per centum per annum simple interest or is more than two per centum over the bank rate, whichever is higher at the time of taking the loan, in the case of secured loans, or twelve and a half per centum per annum simple interest in the case of unsecured loans; Provided that the provisions of this clause shall not apply if the loan has been advanced by any bank which is a ‘scheduled bank’ as defined in the State Bank of Pakistan Act, 1956 (XXXIII of 1956), or any banking company registered under the Companies Act, 1913 (VII of 1913), * * * or any Cooperative Society duly registered under any law for the time being in force, or any credit institution to be notified by Government in this behalf. | (4) Nothing in this section shall affect the rights of any transferee for value who satisfies the Court that the transfer to him was bona fide, and that he had at the time of such transfer no notice of any fact which would have entitled the debtor as against the lender to relief under this section. For the purposes of this sub-section, the word “notice” shall have the same meaning as is ascribed to it in section 4 of the Transfer of Property Act, 1882 (IV of 1882). | 5. Insolvency proceedings. On any application relating to the admission or amount of a proof of a loan in any insolvency proceedings, the Court may exercise the like powers as may be exercised under section 3 by a Court in a suit to which this Ordinance applies." }

def wpUsurious1959RepealP5Text : StatutoryText :=
  { act := "West Pakistan Usurious Loans Ordinance, 1959 (W.P. Ord. XVIII of 1959)"
    citation := "Schedule (s. 6)"
    pdfFile := wpUsurious1959Pdf
    pdfPage := 5
    verbatim := "1918 X The Usurious Loans Act, 1918 The whole." }

def ictPrivateLoans2023P4OverlayText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023 (III of 2023)"
    citation := "ss. 3(1), 7"
    pdfFile := ictPrivateLoans2023Pdf
    pdfPage := 4
    verbatim := "3. Prohibition of Private Money Lending.-(1) No money lender either individually or ingroup of persons shall lend money for any purpose or advance loan to any person for the purpose of receiving interest thereon, nor shall carry on an interest based transaction in the Islamabad Capital Territory. | 7. Liability to pay interest on debt to stand extinguished.- On the commencement of this Act, every obligation of any debtor or borrower to pay interest on debt or such part of interest shall stand extinguished." }

def ictPrivateLoans2023P5OverlayText : StatutoryText :=
  { act := "Islamabad Capital Territory Prohibition of Interest on Private Loans Act, 2023 (III of 2023)"
    citation := "s. 14"
    pdfFile := ictPrivateLoans2023Pdf
    pdfPage := 5
    verbatim := "14. Act to override other laws, etc.- The Provisions of the Act shall have effect notwithstanding anything contained in any other law for this time being in force or in any instrument having effect by virtue of any such law." }

/-- Section 4(1) of the West Pakistan Usurious Loans Ordinance, 1959: **disjunctive** trigger
(`excessiveInterest || substantiallyUnfair`), imposing a **mandatory** (`shall`) duty on the
Court to exercise **all or any** of the powers in s. 4(1)(i)–(iii) (NOT necessarily reopening —
e.g. the Court may revise or set aside security under clause (iii) — and subject to the 12-year
closing-agreement proviso, no-affecting-decree proviso, and s. 4(4) bona-fide transferee shield).
*Modern domestic-law overlay:* in Islamabad Capital Territory, the ICT Prohibition of Interest on
Private Loans Act, 2023 ss. 3, 7, 14 prohibits private money lending on interest, extinguishes
debtor interest obligations, and overrides contrary law; these historic usury thresholds are NOT
positive lending authority! -/
def wpUsurious1959MustExerciseSec4Powers (coveredSuit excessiveInterest
    substantiallyUnfair : Bool) : Bool :=
  coveredSuit && (excessiveInterest || substantiallyUnfair)

/-- Loan security classification under s. 4(2)(e). -/
inductive WpLoanSecurity where
  | secured
  | unsecured
  deriving DecidableEq, Repr

/-- Exempt institutional lenders under the proviso to s. 4(2)(e). -/
inductive WpLenderKind where
  | privateOrOtherLender
  | scheduledBank
  | registeredBankingCompany
  | registeredCooperativeSociety
  | notifiedCreditInstitution
  deriving DecidableEq, Repr

/-- Exact statutory simple-interest **deeming threshold** under s. 4(2)(e) in **basis points**
(`100 bps = 1%` p.a., so `7.5% = 750`, `2% = 200`, `12.5% = 1250`):
* Secured loan: `max 750 (bankRateBps + 200)` (`7.5%` or `bank rate + 2%`, whichever is higher).
* Unsecured loan: `1250` (`12.5%`).
**Important legal distinction:** this is a **statutory deeming threshold**, NOT a safe harbor!
A rate at or below this threshold merely does not trigger the automatic s. 4(2)(e) presumption —
the Court may still find interest excessive (given risk, expenses, premia, or compounding) or the
transaction substantially unfair under s. 4(2)(a)–(d)! -/
def wpUsurious1959DeemingThresholdBps (sec : WpLoanSecurity) (bankRateBps : Nat) : Nat :=
  match sec with
  | .secured   => max 750 (bankRateBps + 200)
  | .unsecured => 1250

/-- Section 4(2)(e) & proviso: whether simple annual interest `rateBps` triggers the **statutory
excessive-interest deeming limb** (`s. 4(2)(e)`). Exempt institutional lenders are carved out of
this automatic deeming clause by the proviso. Returning `false` means ONLY that s. 4(2)(e)'s
automatic deeming does not trigger — NOT that the loan is proved non-usurious under s. 4(2)(a)–(d). -/
def wpUsurious1959DeemedExcessive (lender : WpLenderKind) (sec : WpLoanSecurity)
    (bankRateBps rateBps : Nat) : Bool :=
  match lender with
  | .privateOrOtherLender => decide (wpUsurious1959DeemingThresholdBps sec bankRateBps < rateBps)
  | .scheduledBank | .registeredBankingCompany | .registeredCooperativeSociety
  | .notifiedCreditInstitution => false

/-- **Primary-source printed cross-reference anomaly in s. 5:** s. 5 prints `"under section 3"`
(`Application of the Ordinance`) rather than `"section 4"` (`Re-opening of transactions`) —
matching the section numbering of the repealed 1918 Act, where reopening stood in s. 3. -/
def wpUsurious1959S5CitedSection    : Nat := 3
def wpUsurious1959ReopeningSection  : Nat := 4

/-- **West Pakistan Usurious Loans Ordinance, 1959 s. 4(2)(e) exact deeming thresholds & s. 5
printed cross-reference anomaly.** -/
theorem wpUsurious1959_rate_ceilings_and_s5_anomaly :
    wpUsurious1959DeemedExcessive .privateOrOtherLender .secured 500 750 = false ∧
    wpUsurious1959DeemedExcessive .privateOrOtherLender .secured 500 751 = true ∧
    wpUsurious1959DeemedExcessive .privateOrOtherLender .secured 600 800 = false ∧
    wpUsurious1959DeemedExcessive .privateOrOtherLender .secured 600 801 = true ∧
    wpUsurious1959DeemedExcessive .privateOrOtherLender .unsecured 500 1250 = false ∧
    wpUsurious1959DeemedExcessive .privateOrOtherLender .unsecured 500 1251 = true ∧
    wpUsurious1959DeemedExcessive .scheduledBank .unsecured 500 2500 = false ∧
    wpUsurious1959DeemedExcessive .registeredCooperativeSociety .secured 500 2000 = false ∧
    wpUsurious1959S5CitedSection ≠ wpUsurious1959ReopeningSection := by
  decide +kernel

/-- **High-bank-rate inversion theorem for s. 4(2)(e):**
* Whenever the bank rate is `≤ 5.5%` (`550 bps`), the secured deeming threshold is `7.5%` (`750 bps`);
* Whenever the bank rate is `≥ 5.5%` (`550 bps`), the secured deeming threshold is `bankRate + 2%`;
* **Statutory inversion:** whenever the bank rate strictly exceeds `10.5%` (`1050 bps`), the
  secured loan statutory deeming threshold (`bankRate + 2%`) **strictly exceeds** the `12.5%`
  unsecured loan deeming threshold! -/
theorem wpUsurious1959_secured_crossover (b : Nat) :
    (b ≤ 550 → wpUsurious1959DeemingThresholdBps .secured b = 750) ∧
    (550 ≤ b → wpUsurious1959DeemingThresholdBps .secured b = b + 200) ∧
    (1050 < b → wpUsurious1959DeemingThresholdBps .unsecured b <
                wpUsurious1959DeemingThresholdBps .secured b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    exact z_max_eq_left (Nat.add_le_add_right hle 200)
  · intro hge
    exact z_max_eq_right (Nat.add_le_add_right hge 200)
  · intro hgt
    have h1250 : 1250 < b + 200 := Nat.add_lt_add_right hgt 200
    exact Nat.lt_of_lt_of_le h1250 (Statutes.z_le_max_right 750 (b + 200))

/-! ## 9. West Pakistan Relief of Indebtedness Ordinance, 1960 (W.P. Ord. XV of 1960) -/

def wpReliefScopeP2Text : StatutoryText :=
  { act := "West Pakistan Relief of Indebtedness Ordinance, 1960 (W.P. Ord. XV of 1960)"
    citation := "Title, ss. 1(2), 2(b), 2(c)(i)-(ii)"
    pdfFile := wpRelief1960Pdf
    pdfPage := 2
    verbatim := "THE WEST PAKISTAN RELIEF OF INDEBTEDNESS ORDINANCE, 1960 | WEST PAKISTAN ORDINANCE No. of | 27th April, 1960 | (2) It extends to the whole of the Province of West Pakistan, except the Tribal Areas. | (b) “debt” includes all liabilities of a debtor in cash or in kind, secured or unsecured, payable under a decree or order of a Civil Court or otherwise, whether mature or not, but shall not include debts incurred for the purposes of trade, arrears of wages, land-revenue or anything recoverable as arrears of land-revenue, or taxes or rates payable to Government or any local authority, or any debt which is barred by the law of limitation or a debt due to a co-operative bank, co-operative society or any banking company registered under the Companies Act, 1913(VII of 1913), or any bank which is a “scheduled bank” as defined in the State Bank of Pakistan Act, 1956(XXXIII of 1956); (c) “debtor” means a person who owes a debt; and__ (i) who both earns his livelihood mainly by agriculture and is either a landowner or tenant of agricultural land; or (ii) who earns his livelihood as a village artisan paid in cash or kind for work connected with agriculture; or" }

def wpReliefDamdupatAndExemptP3Text : StatutoryText :=
  { act := "West Pakistan Relief of Indebtedness Ordinance, 1960 (W.P. Ord. XV of 1960)"
    citation := "ss. 2(c)(iii) & Explanation, 3, 4(3), 5, 6, 7"
    pdfFile := wpRelief1960Pdf
    pdfPage := 3
    verbatim := "(iii) whose total assets do not exceed five thousand rupees; Explanation.__ A debtor shall not lose his status as such; | (i) through involuntary unemployment or on account of incapacity, temporary or permanent, by bodily infirmity, or, if he is or has been in the Armed Forces of Pakistan, only on account of his pay and allowances or pension exceeding his income from agricultural sources; (ii) by reason of the fact that he derives income by using his plough cattle for purposes of transport; (iii) only because he does not cultivate with his own hands; | 3. Powers of the Court to limit interest recoverable in certain cases. Notwithstanding anything contained in any agreement or any law for the time being in force, no Court shall pass or execute a decree or give effect to an award in respect of a debt for a larger sum than twice the amount of the sum found by the Court to have been actually advanced less any amount already received by the creditor. | (3) From the date of such deposit, interest shall cease to run on the sum so deposited. | 5. Immunity from arrest. No debtor shall be arrested or imprisoned in execution of a decree for money, whether passed before or after the commencement of this Ordinance. 6. Exemption from the provisions of Order XXI, Rule 2(3) of the Civil Procedure Code. Nothing in Order XXI, Rule 2, sub-rule (3) of the Code of Civil Procedure, 1908(V of 1908), shall apply to an adjustment or payment made by a debtor. 7. Exemption of houses, etc., from attachment or sale. Notwithstanding anything contained in the Code of Civil Procedure, 1908(V of 1908), the houses and other buildings (with the materials and the sites thereof and the land immediately appurtenant thereto and necessary for their enjoyment) belonging to a debtor, shall not be liable to attachment or sale in execution of any decree, if such houses and other buildings are not proved by the decree holder to have been let out on rent or lent to persons other than the debtor’s father, mother, wife, son, daughter, daughter-in-law, brother, sister or other dependent or left vacant for a period of a year or more: Provided that the protection afforded by this section shall not extend to any property specifically charged with the debt sought to be recovered." }

def wpReliefAnimalsAndWaiverP4Text : StatutoryText :=
  { act := "West Pakistan Relief of Indebtedness Ordinance, 1960 (W.P. Ord. XV of 1960)"
    citation := "ss. 8, 9, 10, 12"
    pdfFile := wpRelief1960Pdf
    pdfPage := 4
    verbatim := "kids, calves, animals used for the purpose of transport or draught, carts and open spaces or enclosures required by the debtor in case of need for tying cattle, parking carts or stacking fodder or manure shall not, if they belong to a debtor, be liable to attachment or sale in execution of any decree. | 9. Agreement for waiving exemption void. Notwithstanding any other law for the time being in force any agreement by which a debtor agrees to waive any benefit of any exemption under section 7 or 8 shall be void. | 10. Powers of Court to order payment of amount due on mortgage by instalments. Notwithstanding anything contained in any law for the time being in force or in any contract, a Court may, at the time of passing a decree in any suit relating to a mortgage by which any loan is secured, order that payment of any amount decreed in such suit shall be made in such number of instalments and on such dates and subject to such conditions as, having regard to the circumstances of the debtor and the amount of the decree, it considers fit. | 12. Interest after the commencement of this Ordinance. Government may, by notification in the Official Gazette, direct that in any specified area no debtor shall be charged interest on any debt incurred by him after the date of the notification at a rate higher than that specified in the notification." }

/-- Section 2(b) excluded debt categories (including anything recoverable **as arrears** of
land-revenue and Government or local-authority **rates**, as well as taxes).
*Note printed PDF title anomaly on p. 2:* the printed layout has `"WEST PAKISTAN ORDINANCE No. of
1960"` (omitting the Roman numeral `"XV"`) on one line above `"[27th April, 1960]"`. -/
structure WpReliefDebtFlags where
  forTrade                      : Bool
  arrearsOfWages                : Bool
  landRevOrRecoverableAsArrears : Bool
  govtOrLocalAuthorityTaxOrRate : Bool
  timeBarred                    : Bool
  bankOrCoopLender              : Bool
  deriving DecidableEq, Repr

def wpReliefDebtCovered (f : WpReliefDebtFlags) : Bool :=
  !f.forTrade && !f.arrearsOfWages && !f.landRevOrRecoverableAsArrears &&
  !f.govtOrLocalAuthorityTaxOrRate && !f.timeBarred && !f.bankOrCoopLender

/-- Section 2(c) & Explanation: `"debtor"` qualification — owes a covered `debt` AND EITHER:
* currently meets `(i)` earns livelihood mainly by agriculture + landowner/tenant (not lost by
  using plough cattle for transport or not cultivating with own hands), OR `(ii)` village artisan
  paid in cash or kind **for work connected with agriculture** (`villageArtisanInAgriWork`), OR
  `(iii)` total assets `≤ Rs. 5,000`; OR
* **retains** previously acquired debtor status under the Explanation to s. 2(c) notwithstanding
  involuntary unemployment, temporary or permanent incapacity by bodily infirmity, or Armed Forces
  of Pakistan pay/allowances/pension exceeding agricultural income! -/
def wpReliefIsDebtor
    (owesCoveredDebt agriMainLivelihood landownerOrTenant villageArtisanInAgriWork : Bool)
    (totalAssetsRs : Nat)
    (previouslyQualifiedDebtor involuntaryUnemployedOrIncapacitated
     armedForcesPayOrPensionExceedsAgri : Bool) : Bool :=
  owesCoveredDebt &&
  ((agriMainLivelihood && landownerOrTenant) ||
   villageArtisanInAgriWork ||
   decide (totalAssetsRs ≤ 5000) ||
   (previouslyQualifiedDebtor &&
     (involuntaryUnemployedOrIncapacitated || armedForcesPayOrPensionExceedsAgri)))

/-- Section 3 (cumulative damdupat **decree/award ceiling**, NOT a positive award entitlement):
remaining maximum sum a Court may decree/execute/enforce in respect of a covered debt is
`2 * actualAdvance - alreadyReceived` (truncated at `0` when the creditor has already received
`≥ 2 * actualAdvance`, meaning nothing further is recoverable by decree/award — s. 3 caps Court
decrees/awards, not past voluntary payments already received!). -/
def wpReliefDamdupatRemainingCap (actualAdvance alreadyReceived : Nat) : Nat :=
  2 * actualAdvance - alreadyReceived

/-- Section 3 compliance check: whether `decreeAmount` does not exceed the s. 3 remaining
damdupat decree ceiling `wpReliefDamdupatRemainingCap actualAdvance alreadyReceived`.
When `alreadyReceived ≤ 2 * actualAdvance`, this is equivalent to
`decreeAmount + alreadyReceived ≤ 2 * actualAdvance`; when `alreadyReceived ≥ 2 * actualAdvance`,
only `decreeAmount = 0` (nothing further recoverable) complies and every positive decree fails! -/
def wpReliefDecreeWithinDamdupatCap (actualAdvance alreadyReceived decreeAmount : Nat) : Bool :=
  decide (decreeAmount ≤ wpReliefDamdupatRemainingCap actualAdvance alreadyReceived)

/-- **Section 3 universal damdupat theorem (properly guarding `alreadyReceived ≤ 2 * principal`
vs. overpaid histories):**
1. When prior receipts do not exceed double principal (`r ≤ 2 * p`):
   - `wpReliefDecreeWithinDamdupatCap p r d = true` iff `d + r ≤ 2 * p`;
   - any compliant decree satisfies cumulative interest `(d + r) - p ≤ p`;
   - the ceiling `wpReliefDamdupatRemainingCap p r` is actually attained (`true`) as the exact
     maximum lawful decree;
2. When prior receipts already equal or exceed double principal (`2 * p ≤ r`, including overpaid
   histories such as `p = 100, r = 201`):
   - `wpReliefDamdupatRemainingCap p r = 0` (nothing further recoverable);
   - `decreeAmount = 0` complies (`true`), while every positive decree `0 < d` fails (`false`). -/
theorem wpRelief_damdupat_bounds (p r d : Nat) :
    (r ≤ 2 * p →
      (wpReliefDecreeWithinDamdupatCap p r d = true ↔ d + r ≤ 2 * p) ∧
      (wpReliefDecreeWithinDamdupatCap p r d = true → (d + r) - p ≤ p) ∧
      wpReliefDecreeWithinDamdupatCap p r (wpReliefDamdupatRemainingCap p r) = true) ∧
    (2 * p ≤ r →
      wpReliefDamdupatRemainingCap p r = 0 ∧
      wpReliefDecreeWithinDamdupatCap p r 0 = true ∧
      (0 < d → wpReliefDecreeWithinDamdupatCap p r d = false)) := by
  have h2p : 2 * p = p + p := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
  refine ⟨?_, ?_⟩
  · intro hrle
    have hiff : wpReliefDecreeWithinDamdupatCap p r d = true ↔ d + r ≤ 2 * p := by
      constructor
      · intro h
        have hdle : d ≤ 2 * p - r := of_decide_eq_true h
        have hsum : d + r ≤ (2 * p - r) + r := Nat.add_le_add_right hdle r
        rw [Statutes.z_sub_add_cancel hrle] at hsum
        exact hsum
      · intro hsum
        apply decide_eq_true
        have hsum' : d + r ≤ (2 * p - r) + r := by
          rw [Statutes.z_sub_add_cancel hrle]; exact hsum
        exact Statutes.z_le_of_add_le_add_right hsum'
    refine ⟨hiff, ?_, decide_eq_true (Nat.le_refl (2 * p - r))⟩
    intro h
    have hle : d + r ≤ p + p := by
      rw [← h2p]; exact hiff.mp h
    have hsub : (d + r) - p ≤ (p + p) - p := Nat.sub_le_sub_right hle p
    rw [z_add_sub_cancel p p] at hsub
    exact hsub
  · intro hrge
    have hz : wpReliefDamdupatRemainingCap p r = 0 := z_sub_eq_zero_of_le hrge
    refine ⟨hz, ?_, ?_⟩
    · show decide (0 ≤ wpReliefDamdupatRemainingCap p r) = true
      rw [hz]; rfl
    · intro hd
      show decide (d ≤ wpReliefDamdupatRemainingCap p r) = false
      rw [hz]
      exact decide_eq_false (Nat.not_le_of_gt hd)

/-- Occupant category for s. 7 house/building attachment exemption: only the debtor himself or
persons within s. 7's **enumerated / dependent** list (father, mother, wife, son, daughter,
daughter-in-law, brother, sister, or other dependent) preserve the shield — lending to a non-
dependent outside that list (such as an independent uncle) loses exemption if proved by the
decree-holder! -/
inductive WpReliefHouseOccupant where
  | debtor
  | enumeratedFamilyOrDependent
  | otherNonDependent
  deriving DecidableEq, Repr

/-- Sections 4(3), 5, 7, 8, 9: court-deposit interest cutoff (from `depositDay`). -/
def wpReliefDepositInterestStopped (depositDay evalDay : Nat) : Bool :=
  decide (depositDay ≤ evalDay)

/-- Section 7 & s. 9 anti-waiver bar: a debtor's house/building is exempt from attachment or sale
in execution of a decree unless:
* it is **specifically charged with THIS debt** sought to be recovered (`s. 7` proviso); OR
* the **decree-holder proves** (`s. 7` burden of proof!) that it was let out on rent, OR lent to
  someone outside the enumerated family/dependent list (`.otherNonDependent`), OR left vacant for
  **1 completed calendar year or more** (`atLeastCalendarUnits provedByDecreeHolderVacantSpan 1`).
Any waiver agreement signed by the debtor (`_waiverSigned`) is void under s. 9 and has no effect! -/
def wpReliefHouseExempt (isDebtor specificallyChargedWithThisDebt
    provedByDecreeHolderLetOutOnRent : Bool)
    (provedByDecreeHolderOccupant : WpReliefHouseOccupant)
    (provedByDecreeHolderVacantSpan : CalendarElapsed)
    (_waiverSigned : Bool) : Bool :=
  let lentOutsideEnumerated := match provedByDecreeHolderOccupant with
    | .debtor | .enumeratedFamilyOrDependent => false
    | .otherNonDependent => true
  isDebtor && !specificallyChargedWithThisDebt && !provedByDecreeHolderLetOutOnRent &&
  !lentOutsideEnumerated && !atLeastCalendarUnits provedByDecreeHolderVacantSpan 1

/-- Section 12: notified area rate ceiling applies **ONLY** to a qualifying statutory **debtor**
on a covered **debt** incurred strictly after `notificationDay`! Non-debtors or excluded debts
(e.g. trade loans) in the same notified area are outside s. 12's cap (`true`, i.e. s. 12 does not
bar the rate — without conferring positive lending authority under modern laws such as ICT Act III
of 2023). -/
def wpReliefS12DoesNotBarRate (isStatutoryDebtor isCoveredDebt inNotifiedArea : Bool)
    (notificationDay debtIncurredDay notifiedMaxRateBps chargedRateBps : Nat) : Bool :=
  if isStatutoryDebtor && isCoveredDebt && inNotifiedArea &&
     decide (notificationDay < debtIncurredDay) then
    decide (chargedRateBps ≤ notifiedMaxRateBps)
  else
    true

/-- **West Pakistan Relief of Indebtedness Ordinance, 1960 ss. 2(b)–(c) & Explanation, 3, 4, 7, 9,
12 rules (including arrears/rates exclusions, incapacity/Armed-Forces retention, enumerated-family
& specific-charge house shield, and s. 12 debtor/debt gate).** -/
theorem wpRelief_scope_and_exemptions :
    wpReliefDebtCovered
      { forTrade := false, arrearsOfWages := false, landRevOrRecoverableAsArrears := false,
        govtOrLocalAuthorityTaxOrRate := false, timeBarred := false,
        bankOrCoopLender := false } = true ∧
    wpReliefDebtCovered
      { forTrade := false, arrearsOfWages := false, landRevOrRecoverableAsArrears := true,
        govtOrLocalAuthorityTaxOrRate := false, timeBarred := false,
        bankOrCoopLender := false } = false ∧
    wpReliefDebtCovered
      { forTrade := false, arrearsOfWages := false, landRevOrRecoverableAsArrears := false,
        govtOrLocalAuthorityTaxOrRate := true, timeBarred := false,
        bankOrCoopLender := false } = false ∧
    wpReliefDebtCovered
      { forTrade := false, arrearsOfWages := false, landRevOrRecoverableAsArrears := false,
        govtOrLocalAuthorityTaxOrRate := false, timeBarred := false,
        bankOrCoopLender := true } = false ∧
    wpReliefIsDebtor true false false false 5000 false false false = true ∧
    wpReliefIsDebtor true false false false 5001 false false false = false ∧
    wpReliefIsDebtor true false true false 5001 true true false = true ∧
    wpReliefIsDebtor true false true false 10000 true false true = true ∧
    wpReliefIsDebtor true true true false 50000 false false false = true ∧
    wpReliefIsDebtor true false false true 50000 false false false = true ∧
    wpReliefHouseExempt true false false .debtor ⟨true, 0, 364⟩ true = true ∧
    wpReliefHouseExempt true false false .enumeratedFamilyOrDependent ⟨true, 0, 0⟩ true = true ∧
    wpReliefHouseExempt true false false .otherNonDependent ⟨true, 0, 0⟩ false = false ∧
    wpReliefHouseExempt true false false .debtor ⟨true, 1, 0⟩ false = false ∧
    wpReliefHouseExempt true true false .debtor ⟨true, 0, 0⟩ false = false ∧
    wpReliefHouseExempt true false true .debtor ⟨true, 0, 0⟩ false = false ∧
    wpReliefS12DoesNotBarRate true true true 10 11 600 600 = true ∧
    wpReliefS12DoesNotBarRate true true true 10 11 600 601 = false ∧
    wpReliefS12DoesNotBarRate false true true 10 11 600 900 = true ∧
    wpReliefS12DoesNotBarRate true false true 10 11 600 900 = true ∧
    wpReliefS12DoesNotBarRate true true true 10 10 600 900 = true := by
  decide +kernel

/-! ## 10. Pensions Act, 1871 (Act No. XXIII of 1871) -/

def pensionsExtentP2Text : StatutoryText :=
  { act := "Pensions Act, 1871 (XXIII of 1871)"
    citation := "ss. 1, 3A"
    pdfFile := pensionsPdf
    pdfPage := 2
    verbatim := "1. Short title. This Act may be called the Pensions Act, 1871. Extent of Act. It extends to the whole of Pakistan; | 3A. Definition. The expression \"the appropriate Government’’ means, in relation to Federal pensions, the Federal Government and in relation to other pensions, the Provincial Government." }

def pensionsBarAndCertP3Text : StatutoryText :=
  { act := "Pensions Act, 1871 (XXIII of 1871)"
    citation := "ss. 4, 6, 7, 9"
    pdfFile := pensionsPdf
    pdfPage := 3
    verbatim := "4. Bar of suits relating to pensions. Except as hereinafter provided, no Civil Court shall entertain any suit relating to any pension or grant of money or land-revenue conferred or made by the Federal Government or any Provincial Government or any former Government, | 6. Civil Court empowered to take cognizance of such claims. A Civil Court, otherwise competent to try the same, shall take cognizance of any such claim upon receiving a certificate from such Collector, Deputy Commissioner or other officer authorized in that behalf that the case may be so tried, but shall not make any order or decree in any suit whatever by which the liability of Government to pay any such pension or grant as aforesaid is affected directly or indirectly. | 7. Pensions for lands held under grants in perpetuity. Nothing in sections 4 and 6 applies to- | pensions heretofore granted by Government in the territories subject to the Lieutenant Governor of Bengal, either wholly or in part as an indemnity for loss sustained by the resumption by a Native Government of lands held under sanads purporting to confer a right in perpetuity. Such pensions shall not be liable to resumption on the death of the recipient, but every such pension shall be capable of alienation and descent, and may be sued for and recovered in the same manner as any other property. | 9. Saving of rights of grantees of land-revenue. Nothing in sections 4 and 8 shall affect the right of a grantee of land-revenue, whose claim to such grant is admitted by Government, to recover such revenue from the persons liable to pay the same under any law for the time being in force for the recovery of the rent of land." }

/-- Sections 4, 6, 7, 9: Civil Court cognizance of a pension/grant suit requires FIRST that the
Civil Court is **otherwise competent** to try the suit (`courtOtherwiseCompetent`, s. 6 — subject-
matter, pecuniary, and territorial competence!), AND at least one statutory gateway:
* `hasS6Certificate`: Collector / Deputy Commissioner / authorized officer's certificate under s. 6;
* `isS7BengalPerpetual`: narrow Bengal perpetual-sanad indemnity pension under s. 7 (which is
  expressly capable of alienation and descent, and exempt from both s. 4 and s. 6!); OR
* `isS9AdmittedGrantee && !suitAgainstGovt && recoveryFromPayersUnderRentLaw`: s. 9 saves ONLY
  an admitted land-revenue grantee's right to recover revenue **from the persons liable to pay it
  under rent-recovery law** (NOT a suit against Government on the grant!).
Even when a s. 6 certificate lifts the s. 4 bar, no decree may directly or indirectly affect
Government's liability to pay (save for s. 7 Bengal perpetual-sanad pensions). -/
def pensionsCivilSuitCognizable (courtOtherwiseCompetent hasS6Certificate
    isS7BengalPerpetual isS9AdmittedGrantee
    suitAgainstGovt recoveryFromPayersUnderRentLaw : Bool) : Bool :=
  courtOtherwiseCompetent &&
  (hasS6Certificate || isS7BengalPerpetual ||
   (isS9AdmittedGrantee && !suitAgainstGovt && recoveryFromPayersUnderRentLaw))

def pensionsDecreeAffectingGovtLiabilityLawful (isS7BengalPerpetual : Bool) : Bool :=
  isS7BengalPerpetual

def pensionsImmunityP4Text : StatutoryText :=
  { act := "Pensions Act, 1871 (XXIII of 1871)"
    citation := "ss. 10, 11, 12, 13, 14(2)"
    pdfFile := pensionsPdf
    pdfPage := 4
    verbatim := "10. Commutation of pension. The appropriate Government may, with the consent of the holder, order the whole or any part of his pension or grant of money or land-revenue to be commuted for a lump sum on such terms as may seem fit. | 11. Exemption of pension from attachment. No pension granted or continued by Government on political considerations, or on account of past services or present infirmities or as a compassionate allowance, and no money due or to become due on account of any such pension or allowance, shall be liable to seizure, attachment or sequestration by process of any Court in Pakistan, at the instance of a creditor, for any demand against the pensioner, or in satisfaction of a decree or order of any such Court. | 12. Assignments etc., in anticipation of pension, to be void. All assignments, agreements, orders, sales and securities of every kind made by the person entitled to any pension, pay or allowance mentioned in section 11, in respect of any money not payable at or before the making thereof, on account of any such pension, pay or allowance, or for giving or assigning any future interest therein, are null and void. | 13. Reward to informers. Whoever proves to the satisfaction of the appropriate Government that any pension is fraudulently or unduly received by the person enjoying the benefit thereof shall be entitled to a reward equivalent to the amount of such pension for the period of six months. | (2) injuries into the identity of claimants;" }

/-- Section 10: commutation requires the holder's consent. -/
def pensionsCommutationLawful (holderConsented : Bool) : Bool := holderConsented

/-- Section 11: checks **ONLY** whether Pensions Act s. 11 does NOT itself bar creditor seizure,
attachment, or sequestration. A qualifying s. 11 Government pension (political, past services,
present infirmities, compassionate allowance, or post-separation Burma pension) is immune
(`false`). Returning `true` for a non-s. 11 pension does **NOT** declare it positively attachable
— independent exemptions such as CPC, 1908 s. 60(1)(g) (noted in PDF fn. 2) remain in force! -/
def pensionsSec11DoesNotBarAttachment (isS11QualifyingPension : Bool) : Bool :=
  !isS11QualifyingPension

/-- Section 12: any assignment, agreement, order, sale, or security by the pensioner in respect
of s. 11 pension money **not payable at or before the making thereof** (`assignmentDay <
payableDay`, or assigning any future interest) is **null and void**. Money already payable at or
before `assignmentDay` (`payableDay ≤ assignmentDay`) without a future-interest transfer is not
avoided by s. 12. (Note that s. 7 Bengal perpetual-sanad pensions are expressly alienable.) -/
def pensionsAssignmentVoid (isS11Pension assignsFutureInterest : Bool)
    (assignmentDay moneyPayableDay : Nat) : Bool :=
  isS11Pension && (assignsFutureInterest || decide (assignmentDay < moneyPayableDay))

/-- Section 13: informer proving fraudulent/undue receipt of a pension is entitled to a reward
equal to 6 months' pension (`6 * monthlyPensionRs`). (Note printed anomalies in s. 14: s. 14(2)
prints `"injuries into the identity of claimants"` where `"inquiries"` would be expected, and
text extraction of s. 14's first clause shows `(l)` rather than `(1)`.) -/
def pensionsInformerReward (monthlyPensionRs : Nat) : Nat :=
  6 * monthlyPensionRs

/-- **Pensions Act, 1871 ss. 4, 6, 7, 9, 10, 11, 12, 13 exact rules (requiring competent court,
restricting s. 9 to rent-law recovery from payers, scoping s. 11 non-bar, and temporal boundary).** -/
theorem pensions_act_rules (d m : Nat) :
    pensionsCivilSuitCognizable true false false false false false = false ∧
    pensionsCivilSuitCognizable false true false false false false = false ∧
    pensionsCivilSuitCognizable true true false false false false = true ∧
    pensionsCivilSuitCognizable true false true false false false = true ∧
    pensionsCivilSuitCognizable true false false true true true = false ∧
    pensionsCivilSuitCognizable true false false true false false = false ∧
    pensionsCivilSuitCognizable true false false true false true = true ∧
    pensionsDecreeAffectingGovtLiabilityLawful false = false ∧
    pensionsDecreeAffectingGovtLiabilityLawful true = true ∧
    pensionsCommutationLawful false = false ∧
    pensionsCommutationLawful true = true ∧
    pensionsSec11DoesNotBarAttachment true = false ∧
    pensionsAssignmentVoid true false d d = false ∧
    pensionsAssignmentVoid true false d (d + 1) = true ∧
    pensionsAssignmentVoid true true d d = true ∧
    pensionsInformerReward m = 6 * m := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · show (true && (false || decide (d < d))) = false
    rw [decide_eq_false (Nat.lt_irrefl d)]; rfl
  · show (true && (false || decide (d < d + 1))) = true
    rw [decide_eq_true (Nat.lt_succ_self d)]; rfl

/-! ## 11. Married Women's Property Act, 1874 (Act No. III of 1874) -/

def mwpScopeP2Text : StatutoryText :=
  { act := "Married Women's Property Act, 1874 (III of 1874)"
    citation := "s. 2 (paras 1-3)"
    pdfFile := mwpPdf
    pdfPage := 2
    verbatim := "2. Extent and application. It extends to the whole of Pakistan. But nothing herein contained applies to any married woman who at the time of her marriage professed the Hindu, Muslim, Buddhist, Sikh or Jaina religion, or whose husband, at the time of such marriage, professed any of those religions. And the Provincial Government may from time to time, by order, either retrospectively from the passing of this Act or prospectively, exempt from the operation of all or any of the provisions of this Act the members of any race, sect or tribe, or part of race, sect or tribe, to whom it may consider it impossible or inexpedient to apply such provisions." }

def mwpEarningsAndTrustP3Text : StatutoryText :=
  { act := "Married Women's Property Act, 1874 (III of 1874)"
    citation := "ss. 2 (paras 4-5), 4, 6(1)"
    pdfFile := mwpPdf
    pdfPage := 3
    verbatim := "The Provincial Government may also revoke any such order, but not so that the revocation shall have any retrospective effect. All orders and revocations under this section shall be published in the official Gazette. | Married women’s earnings to be their separate property. The wages and earnings of any married woman acquired or gained by her after the passing of this Act, in any employment, occupation or trade carried on by her and not by her husband, and also any money or other property so acquired by her through the exercise of any literary, artistic or scientific skill, and all savings from and investments of such wages, earnings and property, shall be deemed to be her separate property, and her receipts alone shall be good discharges for such wages, earnings and property. | Insurance by husband for benefit of wife. (1) A policy of insurance effected by any married man on his own life, and expressed on the face of it to be for the benefit of his wife, or of his wife and children, or any of them, shall ensure and be deemed to be a trust for the benefit of his wife, or of his wife and children, or any of them, according to the interest so expressed, and shall not, so long as any object of the trust remains, be subject to the control of the husband, or to his creditors, or form part of his estate." }

def mwpFraudAndS6_2P4Text : StatutoryText :=
  { act := "Married Women's Property Act, 1874 (III of 1874)"
    citation := "ss. 6(1) para 4, 6(2), 7, 8, 9"
    pdfFile := mwpPdf
    pdfPage := 4
    verbatim := "Nothing herein contained shall operate to destroy or impede the right of any creditor to be paid out of the proceeds of any policy of assurance which may have been effected with intent to defraud creditors. (2) Notwithstanding anything contained in section 2, the provisions of sub-section (1) shall apply in the case of any policy of insurance such as is referred to therein which is effected by any Hindu, Muslim, Sikh or Jain, in any Province after the first day of April, 1923: Provided that nothing herein contained shall affect any right or liability which has accrued or been incurred under any decree of a competent Court passed before the first day of April, 1923. | Married woman may take legal proceedings. A married woman may maintain a suit in her own name for the recovery of property of any description which by force of the said Succession Act, 1925 (XXXIX of 1925) or of this Act, is her separate property; | 8. Wife’s liability for postnuptial debts. If a married woman (whether married before or after the first day of January, 1866) possesses separate property, and if any person enters into a contract with her with reference to such property, or on the faith that her obligation arising out of such contract will be satisfied out of her separate property, such person shall be entitled to sue her, and, to the extent of her separate property, to recover against her | (a) entitle such person to recover anything by attachment and sale or otherwise out of any property which has been transferred to a woman or for her benefit on condition that she shall have no power during her marriage to transfer or charge the same or her beneficial interest therein, or (b) affect the liability of a husband for debts contracted by his wife’s agency expressed or implied. | Husband not liable for wife’s antenuptial debts. A husband married after the thirty-first day of December, 1865, shall not by reason only of such marriage be liable to the debts of his wife contracted before marriage," }

def mwpS10P5Text : StatutoryText :=
  { act := "Married Women's Property Act, 1874 (III of 1874)"
    citation := "ss. 9 proviso, 10"
    pdfFile := mwpPdf
    pdfPage := 5
    verbatim := "Proviso. Provided that nothing contained in this section shall * * * invalidate any contract into which a husband may, before the passing of this Act, have entered in consideration of his wife’s antenuptial debts. | 10. Extent of husband's liability for wife's breach of trust or devastation. Where a woman is a trustee, executrix or administratrix’ either before or after marriage, her husband shall not, unless he acts or intermeddles in the trust or administration, be liable for any breach of trust committed by her," }

/-- Religious community classification under ss. 2 and 6(2) of the Married Women's Property Act,
1874. -/
inductive MwpReligion where
  | hindu
  | muslim
  | buddhist
  | sikh
  | jaina
  | otherReligion
  deriving DecidableEq, Repr

/-- Whether a religion is among the 5 communities excluded from general application by s. 2. -/
def mwpS2ExcludedReligion (r : MwpReligion) : Bool :=
  match r with
  | .hindu | .muslim | .buddhist | .sikh | .jaina => true
  | .otherReligion => false

/-- Section 2: general applicability of a provision of the Act — excludes marriages where either
spouse professed Hindu, Muslim, Buddhist, Sikh, or Jaina religion **at the time of marriage**,
and excludes members of a race, sect, or tribe validly exempted from **that provision** (s. 2
permits Gazette-published full OR partial exemptions from `"all or any of the provisions"`). -/
def mwpProvisionAppliesUnderS2 (wifeRelAtMarriage husbandRelAtMarriage : MwpReligion)
    (exemptedFromThisProvisionByPublishedOrder : Bool) : Bool :=
  !mwpS2ExcludedReligion wifeRelAtMarriage &&
  !mwpS2ExcludedReligion husbandRelAtMarriage &&
  !exemptedFromThisProvisionByPublishedOrder

/-- Section 2 paras 3–5: exemption orders may be retrospective or prospective, revocation orders
MUST be **prospective only** (`!retrospective`), AND ALL s. 2 orders and revocations MUST be
**published in the official Gazette** (`publishedInGazette`)! -/
def mwpS2ExemptionOrderValid (publishedInGazette : Bool) : Bool :=
  publishedInGazette

def mwpS2RevocationOrderValid (retrospective publishedInGazette : Bool) : Bool :=
  !retrospective && publishedInGazette

/-- Section 6(1)–(2): whether s. 6(1)'s statutory life-insurance trust applies to a husband's
policy!
* Applies if s. 6(1) applies generally under s. 2 (`mwpProvisionAppliesUnderS2`, using religions
  **at the time of marriage** and any Gazette-published s. 6 exemption); OR
* Under s. 6(2) (`"Notwithstanding anything contained in section 2"`), applies where the husband
  is **Hindu, Muslim, Sikh, or Jain when effecting the policy** (`husbandRelAtPolicy`, which may
  differ from `husbandRelAtMarriage` upon conversion!) AND the policy is effected **in a Province**
  (`policyEffectedInAProvince`) **after 1 April 1923** (`effectedAfter1Apr1923`).
* Notice the **genuine statutory gap**: s. 2 excludes **5** religions including `Buddhist`, while
  s. 6(2) re-includes only **4** (`Hindu, Muslim, Sikh, Jain`), leaving `Buddhist` out of s. 6(2)!
* *Proviso to s. 6(2):* does NOT affect any right or liability accrued/incurred under a decree
  passed before 1 April 1923 (modeled separately in `mwpS6CreditorShieldHolds` so a pre-1923
  decree right is preserved without necessarily invalidating the entire policy against unrelated
  parties!). -/
def mwpS6Applies (wifeRelAtMarriage husbandRelAtMarriage : MwpReligion)
    (exemptedFromS6ByPublishedOrder : Bool)
    (husbandRelAtPolicy : MwpReligion)
    (policyEffectedInAProvince effectedAfter1Apr1923 : Bool) : Bool :=
  if mwpProvisionAppliesUnderS2 wifeRelAtMarriage husbandRelAtMarriage
      exemptedFromS6ByPublishedOrder then
    true
  else
    match husbandRelAtPolicy with
    | .hindu | .muslim | .sikh | .jaina =>
        policyEffectedInAProvince && effectedAfter1Apr1923
    | .buddhist | .otherReligion => false

/-- Section 6(1) para 4 & s. 6(2) proviso: creditor shield on a policy to which s. 6 applies
holds against a given creditor claim iff expressed for wife/children, an object of the trust
remains, NOT effected with intent to defraud creditors, AND the creditor is NOT enforcing a right
or liability accrued/incurred under a pre-1-April-1923 decree (s. 6(2) proviso). -/
def mwpS6CreditorShieldHolds (s6Applies expressedForWifeOrChildren objectOfTrustRemains
    intentToDefraudCreditors enforcingPre1Apr1923DecreeRight : Bool) : Bool :=
  s6Applies && expressedForWifeOrChildren && objectOfTrustRemains &&
  !intentToDefraudCreditors && !enforcingPre1Apr1923DecreeRight

/-- Section 8: statutory right of recovery on a married woman's postnuptial contract arises ONLY
if the contract was entered into **with reference to her separate property, or on the faith that
her obligation will be satisfied out of her separate property**
(`contractWithRefOrOnFaithOfSeparateProp`); recovery is then capped at her unrestrained separate
property (`min claimRs unrestrainedSeparatePropRs`; property with a restraint on anticipation
during marriage is excluded by Proviso (a), and husband's agency liability is saved by
Proviso (b)). -/
def mwpS8MaxRecovery (contractWithRefOrOnFaithOfSeparateProp : Bool)
    (claimRs unrestrainedSeparatePropRs : Nat) : Nat :=
  if contractWithRefOrOnFaithOfSeparateProp then
    min claimRs unrestrainedSeparatePropRs
  else
    0

/-- Section 9 & Proviso: a husband married after 31 December 1865 is immune **by reason only of
such marriage** from his wife's antenuptial debts. This statutory immunity does NOT invalidate a
**pre-Act** contract entered into by the husband in consideration of antenuptial debts (Proviso),
nor does `"by reason only of such marriage"` bar liability arising on an independent post-marriage
guarantee or contract! -/
def mwpS9HusbandImmuneByMarriageAlone (marriedAfter1865
    preActContractInConsiderationOfAntenuptialDebts
    independentPostMarriageGuarantee : Bool) : Bool :=
  marriedAfter1865 &&
  !preActContractInConsiderationOfAntenuptialDebts &&
  !independentPostMarriageGuarantee

/-- Section 10: acting or intermeddling in the trust or administration removes the husband's s. 10
statutory immunity (`"shall not, unless he acts or intermeddles ... be liable for any breach of
trust committed by her"`). This is a **necessary** condition for husband liability for the
**wife's** breach/devastation — NOT sufficient by itself where the wife committed no breach and
no loss occurred! -/
def mwpS10HusbandLacksStatutoryImmunity (actsOrIntermeddles : Bool) : Bool :=
  actsOrIntermeddles

/-- **Married Women's Property Act, 1874 ss. 2, 6(1)–(2), 8, 9, 10: Gazette-published orders,
marriage-vs.-policy religion & in-Province requirements, Buddhist s. 6(2) gap, s. 8 reference-to-
separate-property gate, s. 9 marriage-only immunity, and s. 10 non-immunity.** -/
theorem mwp_rules_and_buddhist_gap (b : Bool) (c s : Nat) :
    mwpProvisionAppliesUnderS2 .otherReligion .otherReligion false = true ∧
    mwpProvisionAppliesUnderS2 .muslim .otherReligion false = false ∧
    mwpProvisionAppliesUnderS2 .otherReligion .hindu false = false ∧
    mwpS2ExemptionOrderValid true = true ∧
    mwpS2ExemptionOrderValid false = false ∧
    mwpS2RevocationOrderValid false true = true ∧
    mwpS2RevocationOrderValid false false = false ∧
    mwpS2RevocationOrderValid true true = false ∧
    mwpS6Applies .muslim .muslim false .muslim true true = true ∧
    mwpS6Applies .muslim .muslim false .muslim false true = false ∧
    mwpS6Applies .muslim .muslim false .muslim true false = false ∧
    mwpS6Applies .otherReligion .hindu false .otherReligion true true = false ∧
    mwpS6Applies .buddhist .buddhist false .hindu true true = true ∧
    mwpS6Applies .buddhist .buddhist false .buddhist true true = false ∧
    mwpS6CreditorShieldHolds true true true false false = true ∧
    mwpS6CreditorShieldHolds true true true true false = false ∧
    mwpS6CreditorShieldHolds true true true false true = false ∧
    mwpS6CreditorShieldHolds true true false false false = false ∧
    mwpS8MaxRecovery false 100 500 = 0 ∧
    mwpS8MaxRecovery true 100 500 = 100 ∧
    mwpS8MaxRecovery b c s ≤ s ∧
    mwpS9HusbandImmuneByMarriageAlone true false false = true ∧
    mwpS9HusbandImmuneByMarriageAlone true true false = false ∧
    mwpS9HusbandImmuneByMarriageAlone true false true = false ∧
    mwpS9HusbandImmuneByMarriageAlone false false false = false ∧
    mwpS10HusbandLacksStatutoryImmunity false = false ∧
    mwpS10HusbandLacksStatutoryImmunity true = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases b
  · exact Nat.zero_le s
  · exact Statutes.z_min_le_right c s

/-! ## 12. Federal Government Lands and Buildings (Recovery of Possession) Ordinance, 1965 (LIV of 1965) -/

def fglScopeP2Text : StatutoryText :=
  { act := "Federal Government Lands and Buildings (Recovery of Possession) Ordinance, 1965 (LIV of 1965)"
    citation := "ss. 1(2), 2(a)-(b)"
    pdfFile := fglPdf
    pdfPage := 2
    verbatim := "(2) It extends to the whole of Pakistan. | (a) “building” means a building, or part thereof, which vests in, or is in the possession or under the management and control of, the Federal Government, and includes the land appurtenant thereto; (b) “land” means land which vests in, or is in the possession or under the management and control of, the Federal Government, and is used or held for purposes other than agriculture;" }

def fglEvictionP3Text : StatutoryText :=
  { act := "Federal Government Lands and Buildings (Recovery of Possession) Ordinance, 1965 (LIV of 1965)"
    citation := "ss. 3, 4(1)"
    pdfFile := fglPdf
    pdfPage := 3
    verbatim := "3. Eviction of outgoing lessees on licensees from land or building. If, on the expiry, whether before or after the commencement of this Ordinance, of the period of any lease or license in respect of any land or building of which the Federal Government is the lessor or licensor or on the determination of such lease or license on the ground of breach of any covenant imposing an obligation on the lessee or licensee to give up possession of the demised land or building required for any public purpose, the lessee or licensee refused or failed, or refuses or fails, to vacate that land or building and put the Federal Government into possession of the same, any officer authorized by the Federal Government in this behalf may, | Provided that such officer shall not enter upon the demised land or building unless the Federal Government has given an opportunity of being heard to the lessee or licensee Provided further that such officer shall, before demolishing and removing any structures under this section, issue a notice to the lessee or licensee calling upon him to remove such structures within the period specified in the notice. | where the licensee of a building is a person in the service of Pakistan, the license in respect of such building shall, in addition to the grounds mentioned in section 62 of the Easements Act, 1882, stand revoked on the discharge, removal dismissal, resignation, retirement or death of such servant or on his transfer from the station in which he is employed to any other station, after the expiration of the period for which he or his dependents may retain possession of the building under the rules for the time being applicable to the license." }

def fglEvictionAndCostP4Text : StatutoryText :=
  { act := "Federal Government Lands and Buildings (Recovery of Possession) Ordinance, 1965 (LIV of 1965)"
    citation := "ss. 4(2) & proviso, 5(1)-(2), 7(3), 8"
    pdfFile := fglPdf
    pdfPage := 4
    verbatim := "failing which any officer authorized by the Federal Government in this behalf may enter anti recover possession of the same by evicting the licensee: Provided that the licensee shall be given an opportunity of being heard and a notice of not less than fourteen days for vacating such building. | 5. Eviction of unauthorized occupants.___ (1) If the Federal Government is satisfied after making such enquiry as it thinks fit that a person is an unauthorized occupant of any land or building, it may, after giving such person an opportunity of being heard, by order in writing, direct such person to vacate the land or building within the period specified in the order. (2) If any person refuses or fails to vacate any land or building as directed by an order under sub-section (1), any officer authorized in this behalf by the Federal Government may, notwithstanding anything contained in any other law for the time being in force, enter upon such land or building and recover possession of the same by evicting such person and may also demolish and remove the structures, if any, erected or built by that person. | (3) If the proceeds of the sale under sub-section (2) are not sufficient to cover the cost, the balance shall be recoverable as arrears of land revenue and, if such proceeds exceed the cost, the excess shall be paid to the lessee, licensee or unauthorized occupant. | 8. Recovery of arrears of rent. If any rent payable in respect of any land or building has been in arrears on the day of recovery of possession of such land or building, the amount due on account of such arrears, with interest, if any, accrued thereon shall be recoverable as arrears of land revenue." }

def fglBarAndIndemnityP5Text : StatutoryText :=
  { act := "Federal Government Lands and Buildings (Recovery of Possession) Ordinance, 1965 (LIV of 1965)"
    citation := "ss. 10, 11"
    pdfFile := fglPdf
    pdfPage := 5
    verbatim := "10. Jurisdiction of Civil Court barred. No Civil Court shall pass an order in any suit or proceeding granting a temporary or interim injunction restraining the Federal Government or any officer authorized by it from taking possession of any land or building under this Ordinance. 11. Indemnity.___(1) No suit or legal proceeding shall lie against the Federal Government in respect of anything which is, in good faith, done or intended to be done under this Ordinance. (2) No suit, prosecution or other legal proceeding shall lie against any person in respect of anything which is, in good faith, done or intended to be done under this Ordinance." }

/-- Section 2(b): `"land"` covers land that vests in, OR is in the **possession** of (even if
neither vested nor managed/controlled!), OR is under the management and control of, the Federal
Government, AND is **used or held for purposes other than agriculture** (so vacant land held for
agriculture is NOT covered merely because not currently cultivated!). -/
def fglIsCoveredLand (vestsInFedGovt inFedGovtPossession underFedGovtManagementControl
    usedOrHeldForNonAgriculturalPurpose : Bool) : Bool :=
  (vestsInFedGovt || inFedGovtPossession || underFedGovtManagementControl) &&
  usedOrHeldForNonAgriculturalPurpose

/-- Section 2(a): `"building"` covers any building (or part thereof, including the land
appurtenant thereto) which vests in, or is in the possession or under the management and control
of, the Federal Government. -/
def fglIsCoveredBuilding (vestsInFedGovt inFedGovtPossession
    underFedGovtManagementControl : Bool) : Bool :=
  vestsInFedGovt || inFedGovtPossession || underFedGovtManagementControl

/-- Qualifying grounds for s. 3 summary entry against an outgoing lessee or licensee: ONLY expiry
of the lease/license period OR determination for breach of a covenant to give up possession for a
**public purpose** (NOT ordinary non-payment or other unrelated breach!). -/
inductive FglS3DeterminationGround where
  | leaseOrLicensePeriodExpired
  | breachOfPublicPurposeSurrenderCovenant
  | otherBreachSuchAsNonPayment
  deriving DecidableEq, Repr

/-- Section 3: outgoing lessee/licensee summary entry requires a qualifying ground (expiry or
breach of public-purpose surrender covenant), refusal/failure to vacate, opportunity of being
heard (Proviso 1, inserted by Ord. X of 1984), AND an **officer authorized by the Federal
Government**. Demolition additionally requires prior removal notice, expiry of its specified
period, and failure to remove structures. -/
def fglS3EntryLawful (ground : FglS3DeterminationGround)
    (refusedOrFailedToVacate hearingOpportunityGiven officerAuthorizedByFedGovt : Bool) : Bool :=
  let qualifyingGround := match ground with
    | .leaseOrLicensePeriodExpired | .breachOfPublicPurposeSurrenderCovenant => true
    | .otherBreachSuchAsNonPayment => false
  qualifyingGround && refusedOrFailedToVacate && hearingOpportunityGiven &&
  officerAuthorizedByFedGovt

def fglS3DemolitionLawful (entryLawful removalNoticeGiven failedToRemoveStructures : Bool)
    (noticeDay specifiedPeriodDays demoDay : Nat) : Bool :=
  entryLawful && removalNoticeGiven && failedToRemoveStructures &&
  strictlyAfterExpiry noticeDay demoDay specifiedPeriodDays

/-- Section 4(1)–(2) & Proviso: eviction of a building licensee requires:
1. Revocation of the license — EITHER on a **section 62 Easements Act, 1882** ground (expressly
   preserved by s. 4(1)!) OR (for a person in the service of Pakistan) a service trigger
   (discharge, removal, dismissal, resignation, retirement, death, or station transfer) plus
   expiry of the rule retention period;
2. Opportunity of being heard (`hearingGiven`);
3. Vacation notice of **not less than 14 days** (`14 ≤ specifiedNoticeDays`) AND actual expiry of
   that **specified** vacation notice period (`strictlyAfterExpiry noticeDay evictionDay
   specifiedNoticeDays` — e.g. if 30 days' notice was given, day 15 is too early!);
4. Continued failure to vacate after expiry (`failedToVacateAfterSpecifiedNoticeExpiry`); and
5. Action by an **officer authorized by the Federal Government** (`officerAuthorizedByFedGovt`). -/
def fglS4EvictionLawful (easementsActS62Ground serviceTriggerOccurred ruleRetentionExpired
    hearingGiven failedToVacateAfterSpecifiedNoticeExpiry officerAuthorizedByFedGovt : Bool)
    (noticeDay specifiedNoticeDays evictionDay : Nat) : Bool :=
  (easementsActS62Ground || (serviceTriggerOccurred && ruleRetentionExpired)) &&
  hearingGiven &&
  decide (14 ≤ specifiedNoticeDays) &&
  strictlyAfterExpiry noticeDay evictionDay specifiedNoticeDays &&
  failedToVacateAfterSpecifiedNoticeExpiry &&
  officerAuthorizedByFedGovt

/-- Section 5(1)–(2): eviction of an unauthorized occupant requires ALL of:
1. Enquiry by the Federal Government (`enquiryDone`) AND Government **satisfied** that the person
   is an unauthorized occupant (`govtSatisfiedUnauthorizedOccupant`, s. 5(1));
2. Opportunity of being heard (`hearingGiven`) and written order directing vacation within a
   specified period (`writtenOrderIssued`);
3. Expiry of the **actual specified period** in the written order (`strictlyAfterExpiry orderDay
   evictionDay specifiedPeriodDays`);
4. Continued refusal or failure to vacate (`refusedOrFailedToVacate`, s. 5(2)); and
5. Action by an **officer authorized by the Federal Government** (`officerAuthorizedByFedGovt`). -/
def fglS5EvictionLawful (enquiryDone govtSatisfiedUnauthorizedOccupant hearingGiven
    writtenOrderIssued refusedOrFailedToVacate officerAuthorizedByFedGovt : Bool)
    (orderDay specifiedPeriodDays evictionDay : Nat) : Bool :=
  enquiryDone && govtSatisfiedUnauthorizedOccupant && hearingGiven && writtenOrderIssued &&
  strictlyAfterExpiry orderDay evictionDay specifiedPeriodDays &&
  refusedOrFailedToVacate && officerAuthorizedByFedGovt

/-- Section 7(3): demolition-auction shortfall recoverable as arrears of land revenue, and
excess payable back to the lessee/licensee/unauthorized occupant. -/
def fglDemolitionShortfall (costRs auctionProceedsRs : Nat) : Nat :=
  costRs - auctionProceedsRs

def fglDemolitionExcess (costRs auctionProceedsRs : Nat) : Nat :=
  auctionProceedsRs - costRs

/-- **Section 7(3) exact demolition-auction conservation law:** for EVERY demolition cost `c`
and auction proceeds `p`, `shortfall + p = c + excess`, and at least one of `shortfall` or
`excess` is `0`! -/
theorem fgl_demolition_auction_conservation (c p : Nat) :
    fglDemolitionShortfall c p + p = c + fglDemolitionExcess c p ∧
    (fglDemolitionShortfall c p = 0 ∨ fglDemolitionExcess c p = 0) := by
  dsimp only [fglDemolitionShortfall, fglDemolitionExcess]
  by_cases h : p ≤ c
  · have hz : p - c = 0 := z_sub_eq_zero_of_le h
    rw [hz, Nat.add_zero, Statutes.z_sub_add_cancel h]
    exact ⟨rfl, Or.inr rfl⟩
  · have hcp : c ≤ p := Nat.le_of_lt (Nat.lt_of_not_ge h)
    have hz : c - p = 0 := z_sub_eq_zero_of_le hcp
    rw [hz, Nat.zero_add, Nat.add_comm c (p - c), Statutes.z_sub_add_cancel hcp]
    exact ⟨rfl, Or.inl rfl⟩

/-- Kind of Civil Court relief sought against the Federal Government under s. 10. -/
inductive FglCivilReliefKind where
  | temporaryOrInterimPossessionInjunction
  | finalDeclaratoryOrTitleDecree
  deriving DecidableEq, Repr

/-- Section 10: despite the broad marginal heading `"Jurisdiction of Civil Court barred"`, the
operative text bars ONLY a temporary or interim injunction restraining the Federal Government or
its authorized officer from taking possession — NOT final title/declaratory adjudication (and
cannot oust constitutional writ jurisdiction). -/
def fglS10ReliefBarred (relief : FglCivilReliefKind) : Bool :=
  match relief with
  | .temporaryOrInterimPossessionInjunction => true
  | .finalDeclaratoryOrTitleDecree          => false

/-- **Federal Government Lands Ordinance, 1965 ss. 2(a)–(b), 3, 4 (`≥ 14` days & full notice
expiry), 5 (satisfaction + refusal + authorized officer), 10 rules.** -/
theorem fgl_eviction_and_narrow_s10_bar (n : Nat) :
    fglIsCoveredLand false true false true = true ∧
    fglIsCoveredLand true false false false = false ∧
    fglIsCoveredBuilding false true false = true ∧
    fglS3EntryLawful .leaseOrLicensePeriodExpired true true true = true ∧
    fglS3EntryLawful .breachOfPublicPurposeSurrenderCovenant true true true = true ∧
    fglS3EntryLawful .otherBreachSuchAsNonPayment true true true = false ∧
    fglS3EntryLawful .leaseOrLicensePeriodExpired true true false = false ∧
    fglS4EvictionLawful false true true true true true n 14 (n + 15) = true ∧
    fglS4EvictionLawful false true true true true true n 14 (n + 14) = false ∧
    fglS4EvictionLawful false true true true true true n 30 (n + 15) = false ∧
    fglS4EvictionLawful false true true true true true n 13 (n + 20) = false ∧
    fglS4EvictionLawful true false false true true true n 14 (n + 15) = true ∧
    fglS4EvictionLawful false true true true false true n 14 (n + 20) = false ∧
    fglS5EvictionLawful true true true true true true n 7 (n + 8) = true ∧
    fglS5EvictionLawful true true true true true true n 7 (n + 7) = false ∧
    fglS5EvictionLawful true false true true true true n 7 (n + 10) = false ∧
    fglS5EvictionLawful true true true true false true n 7 (n + 10) = false ∧
    fglS5EvictionLawful true true true true true false n 7 (n + 10) = false ∧
    fglS10ReliefBarred .temporaryOrInterimPossessionInjunction = true ∧
    fglS10ReliefBarred .finalDeclaratoryOrTitleDecree = false := by
  have h15 : n + 14 < n + 15 := Nat.lt_succ_self (n + 14)
  have h14n : ¬ (n + 14 < n + 14) := Nat.lt_irrefl (n + 14)
  have h30n : ¬ (n + 30 < n + 15) :=
    Nat.not_lt_of_ge (Nat.add_le_add_left (by decide : 15 ≤ 30) n)
  have h8 : n + 7 < n + 8 := Nat.lt_succ_self (n + 7)
  have h7n : ¬ (n + 7 < n + 7) := Nat.lt_irrefl (n + 7)
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl⟩
  · show (true && true && true && decide (n + 14 < n + 15) && true && true) = true
    rw [decide_eq_true h15]; rfl
  · show (true && true && true && decide (n + 14 < n + 14) && true && true) = false
    rw [decide_eq_false h14n]; rfl
  · show (true && true && true && decide (n + 30 < n + 15) && true && true) = false
    rw [decide_eq_false h30n]; rfl
  · show (true && true && true && decide (n + 14 < n + 15) && true && true) = true
    rw [decide_eq_true h15]; rfl
  · show (true && true && true && decide (n + 14 < n + 20) && false && true) = false
    rw [z_and_false_right]; rfl
  · show (true && true && true && true && decide (n + 7 < n + 8) && true && true) = true
    rw [decide_eq_true h8]; rfl
  · show (true && true && true && true && decide (n + 7 < n + 7) && true && true) = false
    rw [decide_eq_false h7n]; rfl
  · show (true && true && true && true && decide (n + 7 < n + 10) && false && true) = false
    rw [z_and_false_right]; rfl
  · show (true && true && true && true && decide (n + 7 < n + 10) && true && false) = false
    exact z_and_false_right _

/-! ## 13. Cross-Statute Comparative Theorems -/

/-- **Cross-statute theorem 1 (Usurious Loans 1918 s. 3(1) vs. W.P. Usurious Loans 1959 s. 4(1)
trigger-formula broadening):**
On a loan and suit falling within **both** enactments' territorial and temporal scope (noting
1959 s. 3 has its own post-22-March-1918 / West Pakistan scope, s. 6 repealed the 1918 Act in
West Pakistan, and s. 5 prints the `"section 3"` insolvency anomaly), the **disjunctive** trigger
formula of 1959 s. 4(1) (`excessive || unfair`, mandating `"all or any"` listed powers) strictly
broadens the **conjunctive** trigger formula of 1918 s. 3(1) (`excessive && unfair`, discretionary
`"all or any"` listed powers) — subject in both Acts to the 12-year closing-agreement, court-
decree, and bona-fide transferee safeguards! -/
theorem cross_usurious_1918_vs_1959_strict_broadening (excessive unfair : Bool) :
    (usurious1918MayExerciseSec3Powers true true excessive unfair = true →
      wpUsurious1959MustExerciseSec4Powers true excessive unfair = true) ∧
    (usurious1918MayExerciseSec3Powers true true true false = false ∧
      wpUsurious1959MustExerciseSec4Powers true true false = true) ∧
    (usurious1918MayExerciseSec3Powers true true false true = false ∧
      wpUsurious1959MustExerciseSec4Powers true false true = true) := by
  refine ⟨?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  cases excessive <;> cases unfair <;> intro h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · rfl

/-- **Cross-statute theorem 2 (Damdupat ceiling comparison: Dekkhan Act 1879 s. 13(g) vs. W.P.
Relief of Indebtedness Ordinance 1960 s. 3):**
Compares the isolated statutory ceilings of the two Acts (noting 1960 s. 3 is a **decree ceiling**,
NOT a positive award entitlement, and where both statutes apply, 1960 s. 3 operates
`"notwithstanding anything contained in any agreement or any law for the time being in force"`):
1. When no prior payments have been received (`alreadyReceived = 0`) and unpaid principal equals
   the sum advanced (`p`), both ceilings equal `2 * p` whenever unpaid interest `i ≥ p`.
2. When prior payments have already been received (e.g. `actualAdvance = 1000`, `1500` already
   paid against interest leaving `principalBal = 1000`, `interestBal = 800`), Dekkhan s. 13(g)'s
   balance-based formula yields `1800`, whereas W.P. 1960 s. 3's cumulative ceiling caps any
   remaining decree at **`500`** (`2 * 1000 - 1500`), strictly lower! -/
theorem cross_damdupat_dekkhan_vs_wp1960 (p i : Nat) (hge : p ≤ i) :
    dekkhanDamdupatDue p i = wpReliefDamdupatRemainingCap p 0 ∧
    dekkhanDamdupatDue 1000 800 = 1800 ∧
    wpReliefDamdupatRemainingCap 1000 1500 = 500 ∧
    wpReliefDamdupatRemainingCap 1000 1500 < dekkhanDamdupatDue 1000 800 := by
  refine ⟨?_, rfl, rfl, by decide +kernel⟩
  have h2p : 2 * p = p + p := by rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_one]
  have h1 : dekkhanDamdupatDue p i = p + min p i := (dekkhanDamdupatDue_bounds p i).1
  rw [h1, z_min_eq_left hge, ← h2p]
  show 2 * p = 2 * p - 0
  rw [Nat.sub_zero]

/-- **Cross-statute theorem 3 (W.P. Usurious Loans 1959 s. 4(2)(e) deeming threshold vs. W.P.
Relief of Indebtedness 1960 s. 3 damdupat ceiling):**
A secured loan at `7.5%` (`750 bps`) simple interest when the bank rate is `5%` (`500 bps`) does
**NOT trigger the automatic deeming limb** of W.P. Usurious Loans Ordinance, 1959 s. 4(2)(e)
(though it remains reviewable under s. 4(2)(a)–(d) — s. 4(2)(e) is NOT a safe harbor!); yet if
allowed to run 20 years on principal `Rs. 1,000` (accruing `Rs. 1,500` interest, total
`Rs. 2,500`), W.P. Relief of Indebtedness Ordinance, 1960 s. 3 independently **bars** a `Rs. 2,500`
decree and imposes a statutory ceiling of `Rs. 2,000` (NOT a positive entitlement to Rs. 2,000!).
*Modern overlay:* in Islamabad Capital Territory, the ICT Prohibition of Interest on Private Loans
Act, 2023 ss. 3, 7, 14 extinguishes private-loan interest obligations entirely and overrides
contrary law. -/
theorem cross_usurious_1959_vs_wp1960_damdupat :
    wpUsurious1959DeemedExcessive .privateOrOtherLender .secured 500 750 = false ∧
    wpReliefDecreeWithinDamdupatCap 1000 0 2500 = false ∧
    wpReliefDecreeWithinDamdupatCap 1000 0 2000 = true ∧
    wpReliefDamdupatRemainingCap 1000 0 = 2000 := by
  decide +kernel

/-- **Cross-statute theorem 4 (Court-deposit interest cutoff: Dekkhan s. 18 vs. W.P. 1960
s. 4(3)):** whenever the defendant receives notice strictly after the deposit date
(`depositDay < noticeReceiptDay`), W.P. Relief of Indebtedness Ordinance, 1960 s. 4(3) stops
interest strictly earlier (already on `depositDay`) than Dekkhan Agriculturists' Relief Act, 1879
s. 18 (which lets interest run until `noticeReceiptDay`). -/
theorem cross_deposit_interest_stop_dekkhan_vs_wp1960 (depositDay noticeReceiptDay : Nat)
    (hlt : depositDay < noticeReceiptDay) :
    wpReliefDepositInterestStopped depositDay depositDay = true ∧
    dekkhanDepositInterestStopped noticeReceiptDay depositDay = false :=
  ⟨decide_eq_true (Nat.le_refl depositDay), decide_eq_false (Nat.not_le_of_gt hlt)⟩

/-- **Cross-statute theorem 5 (Land-management and lease term hierarchy):**
Across the agrarian management statutes: Sindh Incumbered Estates pre-sanction lease (`2` yrs,
s. 10) `<` Dekkhan Collector surplus-property management (`7` yrs, ss. 22 & 29) `<` Dekkhan
s. 30 secured-debt letting and Sindh Incumbered Estates post-sanction lease (`20` yrs, s. 23). -/
theorem cross_land_management_term_hierarchy :
    sindhIncPreSanctionLeaseLawful true ⟨true, 2, 0⟩ = true ∧
    sindhIncPreSanctionLeaseLawful true ⟨true, 2, 1⟩ = false ∧
    dekkhanS22CollectorPossessionWithinLimits false ⟨true, 7, 0⟩ = true ∧
    dekkhanS22CollectorPossessionWithinLimits false ⟨true, 7, 1⟩ = false ∧
    dekkhanS30LettingLawful 500 500 ⟨true, 20, 0⟩ = true ∧
    sindhIncPostSanctionLeaseLawful true true ⟨true, 20, 0⟩ = true ∧
    (2 < 7 ∧ 7 < 20) := by
  decide +kernel

/-- **Cross-statute theorem 6 (Civil-court jurisdiction-bar spectrum across 4 statutes):**
Contrasts (i) Pensions Act 1871 ss. 4 & 6 (bar lifted in an otherwise-competent Court by
Collector's certificate, still barred from affecting Government liability), (ii) Sindh Revenue
Jurisdiction Act 1876 ss. 4 & 11 (enumerated revenue bar + mandatory administrative-appeal
exhaustion), (iii) Waste Lands (Claims) Act 1863 ss. 7–8 (odd-numbered `≥ 3` Special Court,
excluding a conflicted presiding officer under the s. 7 proviso, with exclusivity running from
issue of proclamation under s. 8), and (iv) Federal Government Lands Ordinance 1965 s. 10 (narrow
bar covering temporary/interim possession injunctions only). -/
theorem cross_civil_court_jurisdiction_spectrum :
    pensionsCivilSuitCognizable true true false false false false = true ∧
    pensionsDecreeAffectingGovtLiabilityLawful false = false ∧
    sindhRevS11Entertainable true false = false ∧
    wasteLandsSpecialCourtValid 3 false true = true ∧
    wasteLandsSpecialCourtValid 3 true false = true ∧
    wasteLandsSpecialCourtValid 2 false true = false ∧
    wasteLandsOtherCourtExcluded true false 10 15 = false ∧
    fglS10ReliefBarred .temporaryOrInterimPossessionInjunction = true ∧
    fglS10ReliefBarred .finalDeclaratoryOrTitleDecree = false := by
  decide +kernel

/-- **Cross-statute theorem 7 (Creditor-attachment bar spectrum across 4 statutes):**
Contrasts Pensions Act s. 11 (qualifying pension immunity; non-bar preserves CPC s. 60),
Dekkhan Act s. 22 (immoveable property bar unless specifically mortgaged; non-bar preserves CPC
ss. 60–61), W.P. Relief of Indebtedness Ordinance ss. 7 & 9 (debtor house shield overriding waiver
agreements, displaced by specific charge for this debt or proved `≥ 1` yr vacancy / non-dependent
lending), and Married Women's Property Act s. 6(1)–(2) (statutory life-insurance trust shield
displaced by intent to defraud creditors or pre-1923 decree right). -/
theorem cross_attachment_immunity_spectrum :
    pensionsSec11DoesNotBarAttachment true = false ∧
    dekkhanSec22And73ADoesNotBarAttachment true false .immoveableProperty false false false = false ∧
    dekkhanSec22And73ADoesNotBarAttachment true false .immoveableProperty true true false = true ∧
    wpReliefHouseExempt true false false .debtor ⟨true, 0, 0⟩ true = true ∧
    wpReliefHouseExempt true true false .debtor ⟨true, 0, 0⟩ false = false ∧
    mwpS6CreditorShieldHolds true true true false false = true ∧
    mwpS6CreditorShieldHolds true true true true false = false := by
  decide +kernel

end Statutes.AgrarianRevenueAndPropertyRelief
