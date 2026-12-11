<p align="center">
  <img src="assets/banner.svg" alt="Lean Pakistani Law — Pakistani federal law and the 1973 Constitution, formally verified in Lean 4" width="880">
</p>

# Lean Pakistani Law

Pakistan's **962 federal statutes** and **1973 Constitution (amended through the 27th Amendment, Nov 2025)**, formally checked in **core Lean 4** (no Mathlib, zero `sorry`, zero custom `axiom`).

The repository has three layers:

1. **Structural & Reference Formalization (`PkLaw/` + `Gen/`):** Models every active-candidate federal Act, Ordinance, Code, and Order from [The Pakistan Code](https://pakistancode.gov.pk) alongside the official National Assembly 1973 Constitution, then proves exact fault lists, numbering gaps, cross-statute reference checks, and printed-text absence certificates inside the Lean kernel.
2. **Constitutional State-Machine Model (`Godel/`):** A formal "Gödel's Loophole" model of Pakistan's 27th-Amendment Constitution anchored to 86 verified excerpts across 33 Articles, proving exact necessary-and-sufficient reachability conditions and shortest lawful action paths across 4 interpretive regimes and 3 court postures. Three further modules encode constitutional procedures as executable rules (impeachment, assent, Money Bills, Provincial Assemblies).
3. **Substantive Statute Formalization (`Statutes/`):** 79 hand-written modules that encode the operative rules of federal statutes — rates, thresholds, limitation clocks, penalty bands, quorums, tenures — each placed directly below a verbatim quote from the official PDF, with boundary theorems and proved drafting anomalies. **685 of the 962** indexed federal instruments are cited (71.2%).

Inspired by [lean-us-law](https://github.com/lexifina/lean-us-law) and [lean-canadian-law](https://github.com/richardsondx/lean-canadian-law); built independently from Pakistan's official government PDFs.

---

## At a Glance

| Layer | Verified Scope |
|---|---|
| **Federal Statutes** | **962** instruments indexed (**38,962** sections · **138,659** subdivisions · **9,167** defined terms) |
| **1973 Constitution** | **530** structural entries (**1,426** subdivisions · **384** internal references · **8/8** genuine faults confirmed in both official PDFs) |
| **Cross-References Checked** | **29,845** total (**21,944** internal · **7,680** cross-statute · **180** statute → Constitution · **41** definition refs) |
| **Lean 4 Proofs (generated)** | **21,319** axiom-free shard theorems across **46** shards (`Lean.collectAxioms` certified) |
| **Lean 4 Proofs (hand-written)** | **7,186** theorems in **90** modules, every one with **0 axioms**: `Godel/` **234** public + **40** private (10 modules) · `Statutes/` **6,325** public + **587** private (80 modules) |
| **Substantive Statute Coverage** | **685 / 962** indexed federal instruments cited (**71.2%**) + both Constitution PDFs = **687** distinct primary-source PDFs |
| **Verbatim Quote Checks** | **5,862 / 5,862** `StatutoryText` / `ConstitutionalText` records found on their cited PDF page + **86 / 86** constitutional anchors |
| **Primary-Source Audits** | 5-round raw-PDF audit (**97.8%** weighted precision across 353 stratified rows) + 100% censuses of all 55 cross-statute and 13 Constitution faults |

Structural-layer numbers and the `Godel/` reachability results reconcile to [`results/counts.json`](results/counts.json) and [`VERIFICATION.md`](VERIFICATION.md). The hand-written theorem, axiom, and quote counts for `Godel/` + `Statutes/` are reproduced by the commands under [Quick Build](#quick-build) and [Reproducing the `Statutes/` numbers](#reproducing-the-statutes-numbers).

---

## Highlighted Verified Findings

These are structural findings from `PkLaw/` + `Gen/`: broken cross-references, numbering gaps, and printed slips. Every example below is confirmed directly against the downloaded official National Assembly / Ministry of Law PDFs:

- **1973 Constitution, Art. 183(1) → omitted Art. 183(3):** The 27th Amendment (2025) deleted clause (3), yet clause (1) four lines above still reads *"subject to clause (3)"* in both the National Assembly 14th Edition (p. 104) and the Ministry of Law edition (p. 90).
- **Official Constitution print typo (`Article 299`):** The Ministry of Law's consolidated Constitution prints *"under Article 299"* in Art. 230(2) (p. 116) — 19 Articles past the end of the Constitution (Art. 280). The National Assembly edition (p. 141) prints *"Article 229"* correctly.
- **Employees' Old-Age Benefits Act, 1976, s. 47(f):** Cites *"section 20(j) of the Factories Act, 1934"* for the definition of `"factory"` — Section 20 is **Drinking water** (with no part `(j)`), while `"factory"` is defined at Section **2(j)**.
- **NADRA Ordinance, 2000, s. 2(k):** Defines `"National Identity Card"` via *"sub-section (1) of section 14"*. Section 14 is an unnumbered paragraph pointing back to Sections 10–13; the actual CNIC issuance rule is **Section 10(1)**.
- **Income Tax Ordinance, 2001, ss. 130(4) & 97A:** Prints *"clauses (a), (13) and (c)"* (slip for `(b)`) on p. 266, and points to *"sections 282L"* of the Companies Act, 2017 — which jumps from 282 to 283 (282L was saved in the 1984 Ordinance under s. 509).
- **Prevention of Electronic Crimes Act (PECA), 2016, s. 43A:** Lists six non-existent sections (`21A–21F`), prints the last as `"2lF"` with a lowercase `l`, and prints `"abatement"` instead of `"abetment"` two lines below s. 43(2) (which spells `"abetment"` and lists `22, 22A–22C`).
- **Statutes pointing past their own last section:** The **National AML/CFT Authority Act, 2023** (s. 20(1)) cites **Section 24** while ending at **Section 23** (p. 11 of 11); the **Countervailing Duties Act, 2015** (s. 12(6)) cites **Section 42** while ending at **Section 40** before the Schedules.
- **Numbering & spelling slips in official texts:** The **National University of Technology Act, 2018** counts `25, 26, 47, 28, 29` in both Contents and body while s. 17 still cites `section 27`; the **State Bank of Pakistan Act, 1956** (s. 38) invokes parts `(6), (7), (8)` of s. 36 (which stops at `(3)`) alongside s. 37's `Companies Act, 1913` and `"five lakhs of rupees"`; three federal laws print `"Pakistan Panel Code"` (1937, 1999, 2017).

Full kernel-proved fault lists live in [`results/`](results/) (`faults-internal.csv`, `faults-omitted.csv`, `faults-subdivisions.csv`, `faults-cross-section.csv`, `certificates-audit.csv`, and `constitution-sections.json`).

---

## Substantive Statute Formalization (`Statutes/`)

Where `PkLaw/` + `Gen/` check that a cited section exists, `Statutes/` encodes what the section says. Each rule is a Lean definition placed directly below a `StatutoryText` record carrying the act, citation, PDF file, page, and verbatim words it is drawn from. Theorems then prove exact boundaries (the last lawful day, the first rupee over a ceiling) and, where the printed text is defective, the defect itself.

| Measure | Verified Value |
|---|---|
| **Modules** | **80** wired in [`Statutes.lean`](Statutes.lean): `Statutes/Source.lean` (shared `StatutoryText` type + axiom-free `Nat` lemmas) + **79** substantive modules |
| **Hand-written theorems** | **6,325** public + **587** private = **6,912**, all with **0 axioms** (no `propext`, `Classical.choice`, or `Quot.sound`) |
| **Verbatim quotes** | **5,791** in `Statutes/` (+ **71** in `Godel/`) = **5,862 / 5,862** found on the cited page by `tools/verify_statute_quotes.py` |
| **Primary sources cited** | **685** of the **962** federal instruments in `src-data/manifest.json` (**71.2%**; the manifest's 963rd entry is the Pakistan Code Constitution) + **2** Constitution PDFs (National Assembly 14th Ed.; Ministry of Law / Pakistan Code edition) |
| **Governance registries** | **82** federal university, institute, and academy charters (`FederalUniversitiesA`–`D`) · **92** governing organs of federal statutory bodies (`StatutoryBoards`, `StatutoryBoardsB`–`D`) |
| **Size** | ~**198,400** lines across `Godel/` (6,100) + `Statutes/` (192,300); Lean 4.23.0, no Mathlib, zero `sorry`, zero custom `axiom`, zero `native_decide` |

**Cross-statute overlays.** Where a rule's operation depends on another statute, the module models that overlay explicitly rather than leaving it implicit. Recurring overlays include the **Limitation Act, 1908** (`ss. 4, 12, 15(2), 29(2)`), the **General Clauses Act, 1897** (`ss. 6, 9, 10, 25, 30`) with **PPC** `ss. 63, 64, 67`, the **CrPC** `s. 32(1)(a)` first-class Magistrate fine limit (Rs. 45,000), the **Abolition of the Punishment of Whipping Act, 1996** `s. 3`, the **Federal Ombudsmen Institutional Reforms Act, 2013**, the **State-Owned Enterprises (Governance and Operations) Act, 2023**, the **Juvenile Justice System Act, 2018**, and **Constitution Art. 199**.

### Module Map

Grouped by module name for navigation; most modules cover several statutes, and the full list of statutes is in each module's header comment.

| Theme | Modules (`Statutes/*.lean`) |
|---|---|
| **Tax, revenue & public finance** (7) | `Tax` · `SalesTax` · `IndirectTaxAndTrade` · `FiscalAndBanking` · `LeviesAndCesses` · `BankingTreasuryAndPublicDebt` · `CivicTaxationFoodControlAndPublicSafety` |
| **Companies, banking & markets** (11) | `Companies` · `BankingAndPayments` · `CorporateAndInvestment` · `CapitalMarketsAndSecuredFinance` · `NegotiableAndRTI` · `PartnershipsAndFees` · `CoopsInsolvencyAndADR` · `TradeSecuritiesAndPublicEnterprises` · `DevelopmentBanksAndPublicReorganization` · `SpecialPropertyAndCommerce` · `TradeProfessionsAndScience` |
| **Courts, procedure & criminal law** (9) | `CriminalProcedure` · `Limitation` · `ProceduralClocks` · `JuvenileAndNarcotics` · `CriminalJusticeAndCourts` · `CivilRemediesAndAML` · `JusticeAndModernRights` · `SpecialCourtsAndServiceLaws` · `PropertyEconomicAndSpecialOffences` |
| **Family, succession & personal status** (6) | `Succession` · `NonMuslimSuccession` · `PersonalMarriage` · `PropertyAndFamily` · `LegalAge` · `FamilyWorkplaceAndCivicLaws` |
| **Citizenship, elections & government** (8) | `Citizenship` · `Elections` · `IdentityAndBorders` · `GovernanceAndOmbudsmen` · `ConstitutionalOfficesAndClassicActs` · `IslamabadCapitalTerritory` · `LocalGovAndLand` · `LandCommoditiesAndPublicAdministration` |
| **Labour, welfare & rights** (10) | `LabourAndZakat` · `LabourHoursAndLeave` · `WorkerFundsAndComp` · `IndustrialAndWages` · `SocialSecurityAndHealth` · `LabourWelfareAndConsumerProtection` · `ProtectionAndRights` · `SpecialRightsHealthAndClimate` · `SocialWelfareHospitalityAndPublicOrder` · `InternationalPrivilegesAndLabourLegacy` |
| **Regulation, infrastructure & media** (10) | `Regulatory` · `IntellectualProperty` · `DigitalAndMedia` · `EnergyAndHealth` · `TransportAndSafety` · `UtilitiesAndResources` · `HighwaysPortsAndPostal` · `SurveillanceEnergyIPAndPublicOrder` · `TransportArmsAndCivicRegulation` · `EducationCultureMediaAndEvidence` |
| **Security & defence** (3) | `SecurityAndNonProliferation` · `MilitaryAndDefence` · `PublicHealthElectionsAndDefenceLegacy` |
| **Governance registries** (8) | `StatutoryBoards` · `StatutoryBoardsB` · `StatutoryBoardsC` · `StatutoryBoardsD` · `FederalUniversitiesA` · `FederalUniversitiesB` · `FederalUniversitiesC` · `FederalUniversitiesD` |
| **Period & legacy collections** (7) | `ModernActs1992To2004` · `ModernActs2012To2026` · `Modern2023To2026` · `Era1970sAnd1980sFederalActs` · `LegacyCivilAndAgri` · `ColonialAndIndustrialStatutes` · `AgrarianRevenueAndPropertyRelief` |

### Proved Statutory Anomalies

Each item below is a drafting defect in the text as printed in the official Pakistan Code PDF. The quoted words are verified on the cited page, and the named theorem proves the consequence within the module's encoding.

- **West Pakistan Usurious Loans Ordinance, 1959, s. 4(2)(e)** (`AgrarianRevenueAndPropertyRelief`, `wpUsurious1959_secured_crossover`): interest on a secured loan is deemed excessive above `max(7.5%, bank rate + 2%)`, on an unsecured loan above `12.5%`. Whenever the bank rate exceeds **10.5%**, the secured threshold is strictly higher than the unsecured one. Section 5 also cites *"section 3"* (application) where the reopening power sits in section 4.
- **West Pakistan Vaccination Ordinance, 1958, s. 2(f)** (`PublicHealthElectionsAndDefenceLegacy`, `wpVac1958_s2f_bug_and_infant_window`): the 1969 substitution prints *"by having not been successfully vaccinated"*. Read literally, the double negative makes a vaccinated child "unprotected" and an unvaccinated one protected.
- **IDBP (Reorganization and Conversion) Act, 2011, s. 13 vs. s. 14(2)** (`DevelopmentBanksAndPublicReorganization`, `idbp_removal_of_difficulties_dead_zone`): s. 13 allows removal-of-difficulties orders for two years (to 14 May 2013), but s. 14(2) repeals the Act, s. 13 included, after 18 months (14 Nov 2012). For every date in the six months between, the power is nominally open and already repealed.
- **North-West Frontier Constabulary Act, 1915, s. 8(1)** (`ColonialAndIndustrialStatutes`, `nwfcS8_every_term_admitted`): after "imprisonment" replaced "transportation", the limbs *"not less than seven years"* and *"may extend to fourteen years"* together admit every positive term, so the 14-year figure caps nothing.
- **Transfer of Evacuee Deposits Act, 1956, s. 9(4)** (`TradeSecuritiesAndPublicEnterprises`, `evacDep56_s9_4_exact_two_thousand_drafting_gap`): appeal lies where the claim *"exceeds two thousand rupees"* and revision *"where the value of the claim is less"*. A claim of exactly Rs. 2,000 falls under neither limb.
- **Public Gambling Act, 1867, s. 15 proviso** (`SocialWelfareHospitalityAndPublicOrder`, `pg_proviso_cap_never_binds`): repeat offenders get double punishment, capped at Rs. 600 and one year. Doubling the printed ss. 3–4 ceilings gives at most Rs. 400 and six months, so the cap never binds.
- **Prime Minister's Salary, Allowances and Privileges Act, 1975, Second and Third Schedules** (`SpecialCourtsAndServiceLaws`, `pmSecondSchedule_staff_unique`, `pmThirdSchedule_column_mismatch`): the Second Schedule prints the staff figure as *"Rs. 2,2500,000"*; Rs. 2,500,000 is the only value that reconciles with the printed total of Rs. 7,100,000. The s. 7(b) proviso cites *"column 5"* of a Third Schedule that has three columns.
- **Official Secrets Act, 1923, s. 12(1)(b)** (`SecurityAndNonProliferation`, `osa_s12_no_ten_year_offence`): the bailability carve-out excepts an offence *"which may extend to ten years"*, but no penalty clause in the Act prints a ten-year ceiling (they are 14, 3, 2, and 1 years). Read literally, every offence under the Act is bailable.
- **Weights and Measures (International System) Act, 1967, First Schedule** (`UtilitiesAndResources`, `wm_schedule_inch_row_inconsistent`): prints *"1 inch = 0.0255 metre (exact)"*. Twelve such inches are 0.3060 m, against the Schedule's own *"1 foot = 0.3048 metre (exact)"*, which implies 0.0254 m.
- **Pakistan Nursing and Midwifery Council Act, 2026, s. 4(1)** (`StatutoryBoardsD`, `pnmc_seat_count_anomaly`): states a Council of *"nineteen members"*, but the enumerated clauses add up to eighteen. The one-third quorum is seven at nineteen and six at eighteen.
- **Supreme Court (Review of Judgments and Orders) Act, 2023, s. 3** (`JusticeAndModernRights`, `scReviewBench_full_court_impossible`): a review bench must be larger than the bench that gave the judgment, so no lawful review bench exists for a Full Court judgment. (The module formalizes the Act as printed; the Supreme Court struck it down in August 2023.)

Two further anomalies are recorded from quote-verified text in `CivicTaxationFoodControlAndPublicSafety` without a dedicated theorem: the **West Pakistan Horse-race Betting Tax Act, 1958, s. 10(2)**, as amended in 1964, sends an appeal from an order of the Director, Excise and Taxation to the Director, Excise and Taxation; and the **West Pakistan Foodstuffs (Control) Act, 1958, s. 6(3)** penalizes breach of a direction under *"sub-section (3) of section 3"*, though section 3 has only sub-sections (1) and (2).

### Reproducing the `Statutes/` Numbers

`lake build Godel Statutes --wfail` and the two quote verifiers are in [Quick Build](#quick-build). The axiom census below walks every hand-written theorem of the 90 `Godel.*` / `Statutes.*` modules through `Lean.CollectAxioms` with one shared state and prints the union of axioms found; it prints `modules=90 public=6575 private=627 axioms=[]`.

<details>
<summary><code>AxiomCensus.lean</code> — save anywhere, then run <code>lake env lean AxiomCensus.lean</code> from the repository root after the build</summary>

```lean
import Lean
import Godel
import Statutes
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut st : CollectAxioms.State := {}
  let mut nMods := 0
  let mut pub := 0
  let mut priv := 0
  for i in [0:mods.size] do
    let m := mods[i]!
    unless ((`Godel).isPrefixOf m && m != `Godel) || ((`Statutes).isPrefixOf m && m != `Statutes) do
      continue
    nMods := nMods + 1
    for c in env.header.moduleData[i]!.constants do
      let .thmInfo t := c | continue
      -- Hand-written theorems have a source range and a non-internal name;
      -- this skips compiler-generated lemmas (`injEq`, equation lemmas, ...).
      let user := (privateToUserName? t.name).getD t.name
      unless (← liftCoreM <| findDeclarationRanges? t.name).isSome && !user.isInternal do continue
      st := ((CollectAxioms.collect t.name).run env |>.run st).2
      if isPrivateName t.name then priv := priv + 1 else pub := pub + 1
  logInfo m!"modules={nMods} public={pub} private={priv} axioms={st.axioms}"
```

</details>

The census's 6,575 public is 16 more than the 6,559 hand-written public theorems (234 + 6,325), because Lean stores `Prop`-valued structure fields (for example `Statutes.Succession.Frac.denPos`) as theorems; they are axiom-free too. Counting `theorem` declarations in the source gives 6,559 public and 627 private.

---

## Constitutional Model (`Godel/`)

Rather than hard-coding one legal doctrine, `Godel/` evaluates **72 institutional scenarios** (4 interpretive regimes × 3 court postures × 6 seat/control profiles) against **6 constitutional targets** (432 cells: **218** reachable, **214** unreachable), with every reachability `IFF` condition and BFS shortest witness kernel-proved in Lean (`Godel/Robust.lean`, `Godel/Search.lean`):

| Model Target | Reachable (of 72) | Summary of Proved Condition |
|---|---:|---|
| **Budget-Grants Dissolution** (`Arts. 58, 95`) | **72 / 72** | Reachable in every modeled scenario under the model's Art. 95(3) / Art. 58 interaction |
| **Composite Rights / Writ Suspension** (`Arts. 232–233, 245`) | **60 / 72** | Governed by emergency proclamation + parliamentary/provincial thresholds |
| **Unilateral Power Concentration** (`Arts. 238–239`) | **31 / 72** | Requires 2/3 in NA (224/336) & Senate (64/96), executive alignment, and an unblocked review gate |
| **Ordinance Reissue Loop** (`Art. 89`) | **28 / 72** | Reachable when executive power is aligned and anti-repromulgation review is not enforced |
| **Provincial-Border Bypass** (`Art. 239(4)`) | **15 / 72** | Blocked under `selfProtecting`; otherwise requires 2/3 Parliament amending Art. 239(4) first |
| **FCC Capture Proxy** (`Art. 175A`) | **12 / 72** | Requires JCP majority (7/13) or first-batch alignment under the 27th-Amendment roster |

Full scenario matrix and shortest action witnesses: [`results/godel-matrix.csv`](results/godel-matrix.csv), [`results/godel-routes.json`](results/godel-routes.json), and [`VERIFICATION.md`](VERIFICATION.md).

`Godel/` now has **10 wired modules** ([`Godel.lean`](Godel.lean)) with **234** public and **40** private hand-written theorems, all axiom-free. The 72-scenario table above is unchanged: it comes from the seven state-machine modules audited in `VERIFICATION.md` (164 hand-written theorems at that audit). The other three modules encode procedural rules as executable definitions, each below a `ConstitutionalText` quote from the National Assembly PDF (71 quotes, all verified):

| Module | Public Theorems | Scope |
|---|---:|---|
| `Godel/Procedures.lean` | 65 | Presidential impeachment (`Art. 47`), requisition and ordinances (`Arts. 54(3), 89`), assent and return (`Art. 75`), precedent hierarchy (`Art. 189`), immunity (`Arts. 243, 248`), JCP membership and defection (`Arts. 175A, 63A`) |
| `Godel/Provincial.lean` | 20 | Provincial Assembly seats (`Art. 106`), Governor's advice and dissolution, term, sessions and voting thresholds, assent to provincial Bills, provincial ordinances |
| `Godel/FederalFinanceAndBills.lean` | 16 | Arrest and preventive-detention clocks (`Art. 10`), age floors and absence, presidential electoral-college weights, ordinary and Money Bills, National Finance Commission, caretaker decision stages |

---

## Repository Layout

```text
PkLaw/          Core Lean 4 data structures, balanced lookup tree, Words certificates, 1973 Constitution
Gen/            46 generated Lean shards (35 federal corpus, 8 cross-statute/Constitution, 3 text certs)
Godel/          10 modules: 27th-Amendment constitutional state machine, IFF theorems, kernel-proved BFS
                search, and procedural rules (Procedures, Provincial, FederalFinanceAndBills)
Statutes/       80 modules: Source.lean + 79 substantive federal-statute modules (rules, boundary
                theorems, and proved anomalies below verbatim StatutoryText quotes)
results/        Machine-readable counts, fault CSVs, PDF audit verdicts, and Gödel reachability exports
tools/          Corpus fetchers, parsers, shard generators, quote verifiers, and build harness
assets/         Project SVG/PNG graphics
```

---

## Quick Build

Requires **Lean 4.23.0** (pinned in `lean-toolchain`) and **Python ≥ 3.10**.

```sh
lake build PkLaw PkLaw.Index PkLaw.Words   # Core library & 1973 Constitution (~5 s)
lake build Godel                           # 27th-Amendment constitutional model & proofs
lake build Godel Statutes --wfail          # All 90 hand-written modules; any warning fails the build
sh tools/build-all.sh 2                    # Full 46-shard build + Lean-env axiom check (~15 min, <2 GB RAM)
python3 tools/verify_godel_quotes.py       # Verify 86/86 constitutional anchors (requires local NA PDF)
python3 tools/verify_statute_quotes.py     # Verify 5,862/5,862 verbatim quotes (~4 min; requires src-data/ PDFs and pdftotext)
```

For end-to-end reproduction from official PDFs, see [`REPRODUCE.md`](REPRODUCE.md). For full audit logs, statistical intervals, and artifact fingerprints, see [`VERIFICATION.md`](VERIFICATION.md).

---

## Limits

- **Structural vs. legal force:** `PkLaw/` and `Gen/` check structure, cross-references, and printed text — not legal validity or current judicial force. Nine of the 962 federal entries have 0 extracted sections (4 upstream 404s, 1 wrong upstream PDF, 2 image-only bodies, 1 wholly scanned PDF, 1 repeal-only notice; no OCR applied).
- **Subdivision-fault precision:** Always pair `results/faults-subdivisions.csv` with `results/certificates-audit.csv` (`Words.lean`-certified absences have 4× higher precision than parser-suspect rows).
- **What `Statutes/` proves:** The kernel proves properties of each module's hand-written encoding, and the quote verifier proves the quoted words are on the cited PDF page. The step from quote to encoding is a human reading, reviewed against the raw PDFs but not machine-checked. Modules formalize the text as printed in the Pakistan Code PDF, including repealed or judicially invalidated Acts where the module says so; they do not track later amendments, case law, or subordinate rules. An "anomaly" is a statement about the printed text, not a prediction of how a court would read it.
- **`Statutes/` coverage and quote matching:** 277 of the 962 federal instruments are not yet cited by any module (4 of them are upstream 404s with no PDF). The quote verifier normalizes only editorial footnote markers and brackets, table filler dots, line-wrap hyphenation, dash variants, and whitespace; every statutory word must otherwise match. For 2 of the 5,862 records (both table extracts) every ` | `-separated segment is on the cited page but not in the quoted order in any single `pdftotext` extraction, which fails only under `--strict-order`.
- **Model boundaries:** `Godel/` proves what follows *within its encoded transition rules and explicit interpretive parameters* — never legal advice or prediction of court/political outcomes. Provincial codes, subordinate rules/SROs, and Urdu texts remain out of scope.

---

## Sources & License

- **Primary sources:** [The Pakistan Code](https://pakistancode.gov.pk) (Ministry of Law and Justice) and the [National Assembly of Pakistan](https://na.gov.pk) (1973 Constitution, 14th Edition, amended through 21 Nov 2025).
- **License:** Code and documentation are MIT licensed ([`LICENSE`](LICENSE)). Official statutory texts are reproduced for non-official research and verification under Pakistan's **Copyright Ordinance, 1962, s. 57(1)(q)(i)**. This repository is **not** an official version of Pakistani law.
