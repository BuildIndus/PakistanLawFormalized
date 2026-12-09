<p align="center">
  <img src="assets/banner.svg" alt="Lean Pakistani Law — Pakistani federal law, formally checked in Lean 4" width="880">
</p>

# Lean Pakistani Law

Pakistani federal law, formalized as structural data in **Lean 4** (core Lean only, no Mathlib), so the Lean kernel can check what the statute book says about itself and prove where its cross-references fail.

Every active-candidate consolidated federal Act, Ordinance, Code, and President's Order from **The Pakistan Code** (Ministry of Law and Justice), plus the **Constitution of the Islamic Republic of Pakistan (1973, amended through the 27th Amendment, 2025)**, is converted from official government PDFs into structural Lean values: sections/articles with body or schedule context, omitted/repealed flags, subdivisions, defined terms, and cross-references. Lean then proves the exact fault list for every instrument using kernel reduction (`decide` / `decide +kernel`, zero `sorry`, zero `native_decide`, zero extra axioms).

Method lineage: Lexifina's [lean-us-law](https://github.com/lexifina/lean-us-law) and [richardsondx/lean-canadian-law](https://github.com/richardsondx/lean-canadian-law). This repository is independent work built directly from Pakistan's official government sources, adapted to Pakistan's PDF-only legislative distribution, pre-1947/post-1947 statutory history, omitted-section placeholders, and 27th-Amendment Constitution.

---

## What was formalized

All counts below come directly from generated files (`results/counts.json`, `results/constitution-sections.json`, `src-data/fetch-summary.json`).

### Federal statute book (`pakistancode.gov.pk`)

- **Federal instruments indexed:** **962** (656 Acts, 290 Ordinances, 9 Orders, 4 Codes, 1 Rules compilation, 2 undated/other compilations; excludes the 1973 Constitution, formalized separately below; 963 total active-candidate entries discovered across 445 official listing pages)
  - Native-text PDFs extracted cleanly: **956** (954 with recovered sections; 2 with native Gazette covers/headers over image-only operative pages)
  - `scanned_or_empty` bucket (<150 extracted alphanumeric characters, no OCR applied): **2** — **1** native-text 1-page repeal notice (*Central Excises and Salt Act, 1944*, whose entire text reads `THIS LAW HAS BEEN REPEALED`) and **1** image-only scan (*Transfer of Railways (Amendment) Ordinance, 2025*)
  - Upstream `pakistancode.gov.pk` HTTP 404 PDFs (retained in the federal index as titled entries with 0 sections so incoming citations still resolve): **4** (*Government Management of Private Estates Act, 1892*; *Marriage Functions (Ostentatious Displays) Ordinance, 1999*; *Motor Vehicles (Drivers) Ordinance, 1942*; *Suits Valuation Act, 1887*)
  - Ministry-annotated repealed federal titles archived separately for external fault classification (`src-data/repealed-index.json`): **86**
  - Official Urdu statutory PDFs archived (`src-data/urdu-manifest.json`): **51**
- **Sections:** **39,354** (**38,456** active, **898** explicitly omitted/repealed)
- **Subdivisions:** **117,913** (subsections, clauses, subclauses, provisos, explanations, definitions)
- **Defined terms:** **9,157**
- **Cross-references checked in Lean:** **19,644**
  - Internal section references: **12,294**
  - External statute references: **7,309** (4,756 resolved to active federal statutes; 2,553 unresolved)
  - Explicit textual definition references: **41**
- **Built-in `CONTENTS` table structural checksum:** **937** of 962 statutes carry an extracted official Ministry of Law `CONTENTS` table (`results/contents-audit.csv` lists all 962 statutes, including 25 without extracted `CONTENTS`); **816/937 (87.1%)** achieve exact label-set equality between `CONTENTS` and parsed body sections, and **886/937 (94.6%)** achieve 100% recall of listed `CONTENTS` labels (70 additional statutes recover every listed label plus extra parsed body labels), with **99.59%** mean per-statute recall and **99.07%** label-weighted recall (**28,308 / 28,575**).

### Constitution of the Islamic Republic of Pakistan (1973, through 27th Amendment)

- **Source:** Official National Assembly consolidation (*As amended upto the 21st November, 2025 / Twenty-Seventh Amendment*, 252 pp.), independently cross-checked against the Ministry of Law Pakistan Code Constitution PDF (176 pp., also through the 27th Amendment).
- **Sections formalized (`PkLaw/Constitution.lean`):** **521** total
  - **329** body Articles (**312** active, **17** omitted: `71, 96, 96A, 134, 135, 152A, 184, 186, 186A, 191A, 203CC, 203I, 212A, 212B, 247, 270AAA, 270C`), including **25** Fundamental Rights Articles (`8`–`28` including `9A`, `10A`, `19A`, `25A`) and the 27th-Amendment Federal Constitutional Court Articles (`175A`–`175L`)
  - **7** Schedules (First–Fifth active with 184 schedule items/entries/oaths; Sixth and Seventh omitted) + the Objectives Resolution (`annex`)
  - **41** defined terms from Article 260
  - **175** internal constitutional cross-references checked in Lean

---

## How the checking works

Three clearly separated layers — kernel proofs, executable checks, and empirical primary-source audits are never blurred.

1. **PDF extraction and structural parsing (`tools/parse_corpus.py`, `tools/constitution.py`)**
   - Pakistan does not publish an official federal XML repository like Canada's `laws-lois-xml` or USLM. Instead, `pakistancode.gov.pk` publishes digitally typeset Microsoft Word / Gazette PDFs.
   - Text is extracted with Poppler (`pdftotext -layout`) and PyMuPDF (`fitz`) layout geometry to strip running page headers/footers and page-bottom amendment footnotes by font size, rule geometry, and baseline position, separate `CONTENTS` tables as an independent structural checksum (never synthesizing missing body sections from ToC), detect `body` vs `schN` contexts, distinguish `omitted: true` provisions (including FBR blank-bracket deletions corroborated by page-bottom omission footnotes and ToC), and extract conservative, occurrence-level internal, external, and definition references.
2. **Kernel-proved Lean 4 checks (`PkLaw/Basic.lean`, `PkLaw/Constitution.lean`, `PkLaw/Index.lean`, `Gen/pk-acts-*.lean`)**
   - For each of the 962 federal statutes across **22** shards (**4,054** theorem declarations in total: **3,848** main per-instrument theorems + **74** instrument-specific chunk theorems + **132** generic private `filterMap` split lemmas, 6 per shard), Lean proves four exact fault lists using position-witness lookups (`lookupAt`, which avoids linear string searches by doing one string comparison at the supplied index while traversing the linked `List` in O(position)), `set_option Elab.async false`, cost-bounded proof chunking with custom `propext`-free split lemmas, and `decide +kernel`:
     - `internalFaults`: internal section references pointing to no section in the statute
     - `omittedRefFaults`: internal references resolving to a section explicitly marked `omitted = true`
     - `externalFaults`: external references not resolving to the 962-statute federal index
     - `defRefFaults`: local definition references whose term is not in the statute's `defs`
   - For the 1973 Constitution (`PkLaw/Constitution.lean`), Lean proves unique `(ctx, label)` keys across all 521 sections via a proved hash-BST certificate (`KeyCheck.nodup_of_build`, plain `decide`), plus exact `internalFaults` and `omittedRefFaults`.
   - Zero `sorry`, zero `native_decide`, zero axioms (`#print axioms` sampled across Constitution, Estacode, and Income Tax Ordinance main theorems reports none).
3. **Executable checks and primary-source PDF precision audits (`tools/classify_external.py`, `tools/generate.py`, `results/precision-*`)**
   - **External fault classification (`tools/classify_external.py`):** deterministic 9-class taxonomy reconciling row-for-row against `results/faults-external.csv` and `src-data/parse-cache.json`, using the 86 Ministry-annotated repealed titles plus verified statutory repeal tables.
   - **Cross-statute section check (`results/faults-cross-section.csv`):** for every resolved external reference that also names a specific section (1,019 citations), checks whether that section exists and is active in the target statute.
   - **Duplicate designations (`results/duplicates.csv`):** repeated `(ctx, label)` pairs within an instrument.
   - **Primary-source PDF precision audits (Rounds 1 and 2):** independent cross-model auditors (Anthropic Claude and OpenAI) audited stratified samples directly against the raw official PDFs. Round 1 (200 rows) scored **68.5%** equal-allocation / **87.72%** population-weighted (`results/precision-*-run1.*`), pinpointing 10 systematic parser defects. After Parser Fix Cycle 1 (checked during development via an unpublished regression replay against the archived Round-1 baseline), Round 2 independently audited a **newly drawn sample of 182 rows** (33 rows overlap identically with Round 1 on all 8 citation data fields, and 38 match on source/site/target) — including a **100% census of all 22 kernel-proved internal faults**.

---

## Results

### 1. Kernel-proved fault totals

| Check | Federal Statutes (962) | 1973 Constitution (27th Amdt) | Output file |
|---|---:|---:|---|
| Internal references to missing sections (`internalFaults`) | **22** | **0** | `results/faults-internal.csv` |
| Internal references to omitted sections (`omittedRefFaults`) | **49** | **1** | `results/faults-omitted.csv`, `results/constitution-sections.json` |
| External references outside active federal index (`externalFaults`) | **2,553** | — | `results/faults-external.csv` |
| Local definition reference faults (`defRefFaults`) | **0** | — | `results/faults-defRefs.csv` |

### 2. Primary-source verified statutory defects (highlights)

Every example below was verified directly against the downloaded official Ministry of Law / National Assembly PDFs:

- **100% census of all 22 kernel-proved internal faults (`results/precision-verdicts.json`):** **9** are genuine dangling internal references (8 in operative text + 1 stale marginal heading), **1** is an official section-number misprint, and **12** are parser/OCR/omitted-chapter artifacts (documented transparently below). Confirmed genuine defects include:
  - **Prevention of Electronic Crimes Act, 2016 (`ACT-XL-2016`), s. 43A** (PDF p. 35, inserted by Act XXXVII of 2023): cites offences under sections `21A, 21B, 21C, 21D, 21E` (and prints `"2lF"` with a lowercase `l`), yet PECA's offences chapter jumps directly from **s. 21** to **s. 22** (p. 22), followed by **ss. 22A–22C** (p. 23); sections `21A`–`21E` appear nowhere in the Act.
  - **National Anti-Money Laundering and Counter Financing of Terrorism Authority Act, 2023 (`ACT-LIII-2023`), s. 20(1)** (p. 10): cites *"section 24"*, but the Act ends at **s. 23** (p. 11 of 11).
  - **Countervailing Duties Act, 2015 (`ACT-XIII-2015`), s. 12(6)** (p. 17): opens *"Without prejudice to the provisions of section 42"*, while the Act's numbered body ends at **s. 40** (p. 35; schedules continue through p. 40).
  - **Microfinance Institutions Ordinance, 2001 (`ORD-LV-2001`), s. 13A(1)(a)** (p. 10): cites *"sub-section (2) of section 13"*, even though s. 13A was substituted *for* s. 13 by the Finance Act, 2006, leaving no s. 13.
  - **National University of Technology Act, 2018 (`ACT-VI-2018`), s. 17(n)** (p. 15): cites *"section 27 and 28"*, while the official PDF prints **"47. Statutes"** (p. 22) between s. 26 and s. 28 (s. 28 begins on p. 23).
  - **Police Act, 1861 (`ACT-V-1861`), s. 34A heading** (p. 16): marginal heading cites *"section 33"* where only **s. 33A** exists (the operative sentence below correctly says s. 33A).
- **Constitution of Pakistan (1973, through 27th Amendment):**
  - **Article 267B → omitted Article 152A** (`omittedRefFaults = [("body:267B", "152A")]`, NA p. 192 / Pakistan Code p. 134): a genuine deliberate saving reference to Article 152A (omitted by the 17th Amendment). No operative Article references any of the Articles newly omitted by the 27th Amendment (`184, 186, 186A, 191A`).
  - **Official Pakistan Code Constitution PDF typo:** cross-checking the National Assembly PDF against the Ministry of Law Pakistan Code Constitution PDF surfaced a real print error at **Article 230(2)** (Pakistan Code p. 116), which prints *"When, under **Article 299**…"* (the Constitution ends at Article 280), whereas the National Assembly PDF (p. 163) correctly reads *"Article **229**"*.
- **References to explicitly omitted sections (`49` kernel-proved; Round-2 audit: 38/40 = 95.0% TP):**
  - **State Bank of Pakistan Act, 1956 (`ACT-XXXIII-1956`), s. 17(4D)** (p. 20) still refers to omitted **ss. 17A–17E** (individually starred/omitted on p. 22).
  - **Income Tax Ordinance, 2001 (`ORD-XLIX-2001`), s. 214E** (pp. 461–462) cites omitted **s. 214D** (legacy audit transitional clause) and **s. 169(1)(b)** (p. 379) cites omitted **s. 152A** (omitted 2021, p. 345).
  - **Railways Act, 1890 (`ACT-IX-1890`), s. 143(1)** (p. 40) cites **s. 34**, inside the repealed ss. 26–40 range (p. 15).
  - **Banking Companies Ordinance, 1962 (`ORD-LVII-1962`), s. 70(6)** (p. 86) quotes **s. 47** inside enacted substitution/modification text (and ss. 70(3)–(4) also cite s. 47 on pp. 85–86; s. 47 is marked omitted on p. 72).
- **Cross-statute section faults (executable check: `25` faults across `1,019` checked cross-statute section citations — 16 missing, 9 omitted; `results/faults-cross-section.csv`):**
  - **Offence of Zina (Enforcement of Hudood) Ordinance, 1979 (`ORD-VII-1979`), s. 5A** (p. 4) cites *"fornication under **section 468B** of the Pakistan Penal Code"* — **PPC s. 468B does not exist** (s. 468 is Forgery; Fornication is **s. 496B**, PPC p. 171).
  - **Code of Criminal Procedure, 1898 (`ACT-V-1898`), ss. 156 & 199** (pp. 80, 100) still cite **PPC ss. 497 & 498** (both repealed in 1979, PPC p. 171; `faults-cross-section.csv` captures the s. 498 hits); **CrPC s. 238 Illustration (b)** (p. 112) and **Qanun-e-Shahadat Order, 1984 (`PO-X-1984`), Art. 121 Illustration (c)** (p. 54) still cite **PPC s. 325** (omitted, PPC p. 112).

### 3. External fault classification (`2,553` rows, 100% reconciled; executable check)

Most unresolved external references are **not** drafting errors — they cite the Constitution, provincial statutes, subordinate instruments, or repealed federal Acts outside the active consolidation (`results/external-classification-summary.json`):

| Class | Rows | Share | Meaning |
|---|---:|---:|---|
| `notInIndex` | 1,284 | 50.3% | Dated named enactments absent from active Pakistan Code (lapsed Ordinances, amending Acts, consolidation gaps) |
| `repealedOrReplacedFederal` | 478 | 18.7% | Verified repealed/replaced federal statutes still cited in active laws (see top hits below) |
| `provincialOrRegionalStatute` | 315 | 12.3% | Punjab, Sindh, KP/NWFP, Balochistan, West/East Pakistan, AJK, GB statutes |
| `constitutionRef` | 298 | 11.7% | References to the Constitution (formalized separately in `PkLaw/Constitution.lean`) |
| `subordinateOrGazette` | 134 | 5.2% | Rules, Regulations, SROs, Gazette notifications |
| `financeOrAppropriationAct` | 25 | 1.0% | Annual sessional Finance / Appropriation Acts |
| `unclassified` | 14 | 0.5% | Honest remainder — includes official PDF typos like *"Pakistan Panel Code, 1860"* and *"Code of Criminal Procedure, 1998"* |
| `internationalOrForeign` | 5 | 0.2% | UK/Imperial Acts and international conventions |
| `federalActByName` | 0 | 0.0% | Active federal titles missed during index resolution |

Most frequently cited **repealed/replaced federal statutes** (canonical-title aggregation of the 478 `repealedOrReplacedFederal` rows in `results/external-classified.csv`, an executable classification summary rather than an exhaustive primary-source census): *Companies Ordinance, 1984* (**193**; replaced by *Companies Act, 2017*), *Companies Act, 1913* (**82**), *Evidence Act, 1872* (**38**; replaced by *Qanun-e-Shahadat, 1984*), *Securities and Exchange Ordinance, 1969* (**32**), *Income Tax Ordinance, 1979* (**29**), *Insurance Act, 1938* (**12**), *Merchant Shipping Act, 1923* (**11**), *Patents and Designs Act, 1911* (**11**), *Banking Tribunals Ordinance, 1984* (**10**), and *Trade Marks Act, 1940* (**10**).

### 4. Empirical citation precision (Round 1 → Round 2)

Because citations are extracted from PDF text rather than XML tags, precision was measured directly against the raw official PDFs by independent cross-model auditors (`results/precision-summary.json`, `results/precision-verdicts.json`):

| Stratum | Round-2 Population | Sampled | Round-1 Precision | Round-2 Precision | Reviewer Family |
|---|---:|---:|---:|---:|---|
| `internal_ok` | 12,223 | 40 | 95.0% (38/40) | **100.0%** (40/40; **95.0%** strict) | Anthropic Claude |
| `external_resolved` | 4,756 | 40 | 87.5% (35/40) | **95.0%** (38/40) | OpenAI |
| `omitted_ref` | 49 | 40 | 87.5% (35/40) | **95.0%** (38/40) | OpenAI |
| `external_unresolved` | 2,553 | 40 | 70.0% (28/40) | **80.0%** (32/40) | Anthropic Claude |
| `internal_fault` | 22 | **22 (100% census)** | 2.5% (1/40) | **40.9%** (9/22; **36.4%** strict) | Anthropic Claude |
| **Equal-allocation sample** | 19,603 | **182** | 68.5% (137/200) | **86.3%** (157/182; **84.6%** strict) | Cross-family |
| **Population-weighted estimate** | **19,603** | **182** | 87.7% | **96.1%** (**93.0%** strict) | Cross-family |

*Strict reading note:* reclassifying two borderline `internal_ok` rows (`PK-REF-0011` sub-clause site granularity; `PK-REF-0032` from an Act whose official PDF misspelled `CONTENTS` as `"CONTETNS"`) and one marginal-heading `internal_fault` row (`PK-REF-0055` Police Act s. 34A caption) yields **93.0%** population-weighted / **84.6%** unweighted. Both readings are reported openly.

---

## Results files

- `results/counts.json`: machine-readable corpus, kernel-fault, and executable-check totals
- `results/build-log.txt`: full Lean 4.23.0 verification log (`lake build PkLaw PkLaw.Index` + 22 PASS lines, 0 FAIL)
- `results/constitution-sections.json`: full 1973 Constitution (27th Amendment) structural dump, Article 260 definitions, internal references, and Pakistan Code cross-check
- `results/faults-internal.csv`: all 22 kernel-proved internal fault rows
- `results/faults-omitted.csv`: all 49 kernel-proved omitted-section reference rows
- `results/faults-external.csv`: all 2,553 kernel-proved unresolved external reference rows
- `results/faults-defRefs.csv`: local definition reference faults (0 rows)
- `results/faults-cross-section.csv`: 25 executable cross-statute section faults (16 missing, 9 omitted)
- `results/external-classified.csv` & `results/external-classification-summary.json`: 9-class breakdown of all 2,553 external faults + 190-row audit sample (`results/external-sample.csv`)
- `results/duplicates.csv`: 1,018 duplicate `(ctx, label)` pairs (executable check)
- `results/contents-audit.csv`: per-statute `CONTENTS` vs body structural checksum (all 962 statutes: 937 with extracted `CONTENTS`, 25 without)
- `results/extraction-audit.csv`: per-statute PDF extraction status (962 statutes)
- `results/precision-sample.csv`, `results/precision-verdicts.json`, `results/precision-summary.json`: Round-2 182-row primary-source PDF audit (Round-1 baseline preserved in `results/precision-*-run1.*`)

---

## Build

Requires **Lean 4.23.0** (pinned in `lean-toolchain`). Core Lean only, no Mathlib.

```sh
lake build PkLaw PkLaw.Index   # Basic, Rules, Index, Constitution (~8 s)
sh tools/build-all.sh 2        # library + all 22 shards (~3.5 min, ~1.6 GB peak RAM)
```

See [REPRODUCE.md](REPRODUCE.md) for full end-to-end reproduction from `pakistancode.gov.pk` and `na.gov.pk`, and [VERIFICATION.md](VERIFICATION.md) for the independent verification report.

---

## Limits, stated plainly

- **PDF ingestion, not official XML:** Unlike Canada's LIMS XML, Pakistani federal statutes are distributed only as PDFs. Lean proves that the reported fault lists are exact *for the parsed structural AST*; PDF extraction fidelity and citation precision are measured empirically (`CONTENTS` checksum + Round-1/Round-2 PDF audits), never claimed as kernel proofs.
- **Residual false positives in rare fault strata:** Every single one of the 22 `internal_fault` rows was audited by hand (9 genuine dangling refs, 1 official section-number misprint, 12 parser/OCR/omitted-chapter artifacts — e.g. Federal Excise Act printing `"(45A)."` and a scanned Gazette page in Finance Ordinance 2001). Fault lists should be read alongside `results/precision-verdicts.json`.
- **One image-only scan, one repeal-only notice, two image-only operative bodies, and four upstream HTTP 404s:** No OCR was applied; all eight zero-section entries are listed explicitly in `results/extraction-audit.csv`.
- **Federal statutes only (subordinate legislation and provinces out of scope):** Post-18th Amendment Pakistan vests major substantive domains in Punjab, Sindh, Khyber Pakhtunkhwa, and Balochistan, and subordinate Rules/SROs are scattered across FBR, SECP, SBP, PTA, and the Gazette of Pakistan. Provincial codes (e.g. KP Code, Balochistan Code) and subordinate rules are future extensions.
- **Urdu parity not yet checked:** All 51 official Urdu statutory PDFs from `pakistancode.gov.pk` are archived by `tools/fetch_pakistancode.py`, but structural EN/UR alignment is not yet implemented.
- **Rules layer schema ready, not yet populated:** `PkLaw/Rules.lean` defines typed statutory rules and override edges (`subjectTo`, `notwithstanding`, `saving`, `proviso`, `exception`, `deeming`), ready for a future hand-encoded rules pilot (e.g. Fundamental Rights or Income Tax Ordinance).
- **Legal force caveat:** Inclusion in `pakistancode.gov.pk`'s active listing without a repeal annotation does not guarantee a statute remains in legal force (for example, *Delimitation of Constituencies Act, 1974* still appears in the active listing despite express repeal by *Elections Act, 2017*, s. 241(b)).

---

## Sources, Branding, and License

- **Federal statutes:** The Pakistan Code, Ministry of Law and Justice, Government of Pakistan (`pakistancode.gov.pk`). Note: as of fetch time, `pakistancode.gov.pk`'s TLS certificate chain required `--insecure` in `tools/fetch_pakistancode.py`.
- **Constitution (1973, through 27th Amendment):** National Assembly of Pakistan (`na.gov.pk`, edition explicitly consolidated up to 21 November 2025), cross-checked against The Pakistan Code Constitution PDF.
- **Branding (`assets/`):** Custom vector SVG and rendered PNG assets (`banner`, `flag`, `crescent-star`, `favicon`) constructed from the official Constituent Assembly flag geometry in Pakistan dark green (`#01411C`) and white (`#FFFFFF`).
- **License:** Code and documentation are MIT licensed ([LICENSE](LICENSE)). Statutory texts are official Pakistani enactments reproduced for non-official research and verification under Pakistan's **Copyright Ordinance, 1962, section 57(1)(q)(i)** (matter published in an official Gazette, unless prohibited by the Government). This repository is **not** an official version of Pakistani law.
