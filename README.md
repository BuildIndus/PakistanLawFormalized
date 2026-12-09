<p align="center">
  <img src="assets/banner.svg" alt="Lean Pakistani Law — Pakistani federal law, formally checked in Lean 4" width="880">
</p>

# Lean Pakistani Law

Pakistani federal law and constitutional mechanics, formalized in **Lean 4** (core Lean only, no Mathlib) across two cleanly separated layers:

1. **Structural & Reference Formalization (`PkLaw/` + `Gen/`):** Every active-candidate consolidated federal Act, Ordinance, Code, and President's Order from **The Pakistan Code** (Ministry of Law and Justice), plus the **Constitution of the Islamic Republic of Pakistan (1973, amended through the 27th Amendment, 2025)**, is represented in Lean, with hierarchical structural data extracted where official PDF text is available: sections/articles with body or schedule context, per-section and per-subdivision status (`inForce`, `omitted`, `repealed`), defined terms, and section-, subdivision-, cross-statute-, and Constitution-level cross-references. Lean then proves exact two-sided fault lists, structural numbering properties, cross-statute checks, and verbatim printed-text certificates using kernel reduction (`decide` / `decide +kernel`, no `sorry`, no `native_decide`, no `axiom` declarations anywhere in the repo, and zero axioms on sampled `#print axioms` checks).
2. **Constitutional Semantic & Institutional State-Machine Model (`Godel/`):** A formal "Gödel's Loophole" model of Pakistan's **27th-Amendment Constitution (Nov 2025)** anchored directly to `PkLaw.constitution1973` (**86** normalized article excerpts across **33** Articles / **83** distinct `(article, subPath)` keys, **135** hand-written theorems with zero axiom dependencies; of **1,426** module-owned declarations, **27** generated declarations — 21 `injEq` theorems and six `Repr` helpers/instances in `Syntax`/`Semantics`/`Search` — depend on `propext`, and no hand-written theorem does), proving exact necessary-and-sufficient reachability characterizations (`IFF`) over all seat-band `Config` values across **4 interpretive regimes**, **3 court postures**, **19 action constructor families (37 instantiated actions)**, and **6 model target predicates** (unilateral dictatorship, provincial-border bypass, composite rights/writ suspension, ordinance reissue proxy, budget-grants dissolution, and FCC capture proxy).

Method lineage: Lexifina's [lean-us-law](https://github.com/lexifina/lean-us-law) (including `Godel/`) and [richardsondx/lean-canadian-law](https://github.com/richardsondx/lean-canadian-law). This repository is independent work built directly from Pakistan's official government PDFs.

---

## What was formalized

All counts below come directly from generated files (`results/counts.json`, `results/constitution-sections.json`, `results/contents-audit.csv`, `src-data/fetch-summary.json`).

### Federal statute book (`pakistancode.gov.pk`)

- **Federal instruments indexed:** **962** (656 Acts, 290 Ordinances, 9 Orders, 4 Codes, 1 Rules compilation, 2 unknown/compilations; excludes the 1973 Constitution, formalized separately below; 963 active-candidate entries discovered across 445 official listing pages)
  - Native-text PDFs extracted cleanly: **956** (954 with recovered sections; 2 with native Gazette covers/headers over image-only operative pages)
  - `scanned_or_empty` bucket (<150 extracted alphanumeric characters, no OCR applied): **2** — **1** native-text 1-page repeal notice (*Central Excises and Salt Act, 1944*, whose entire text reads `THIS LAW HAS BEEN REPEALED`) and **1** image-only scan (*Transfer of Railways (Amendment) Ordinance, 2025*)
  - Upstream `pakistancode.gov.pk` HTTP 404 PDFs (retained in the federal index as titled entries with 0 sections so incoming citations still resolve): **4** (*Government Management of Private Estates Act, 1892*; *Marriage Functions (Ostentatious Displays) Ordinance, 1999*; *Motor Vehicles (Drivers) Ordinance, 1942*; *Suits Valuation Act, 1887*)
  - Ministry-annotated repealed federal titles archived separately (`src-data/repealed-index.json`): **86**
  - Official Urdu statutory PDFs archived (`src-data/urdu-manifest.json`): **51**
- **Sections:** **38,747** (**37,595** active, **1,152** omitted/repealed)
- **Hierarchical subdivision paths:** **132,521** (**131,439** `inForce`, **1,082** `omitted`, **0** `repealed`; the `Status` enum supports all three values, with `repealed` subdivisions occurring in the Constitution) across numbered subsections/clauses/sub-clauses, provisos, explanations, and definitions
- **Defined terms:** **9,161**
- **Cross-references checked in Lean:** **29,775**
  - Internal references: **21,956** (**9,655** plain section references, **2,702** explicit section+subdivision pinpoints, **9,599** bare intra-section subdivision references)
  - External statute references: **7,598** (**5,029** resolved to active-index federal entries — of which **1,570** carry section/subdivision pinpoints checked in `Gen/pk-cross-*.lean` — and **2,569** unresolved; active-index resolution reflects The Pakistan Code listing, not an independent legal-force determination)
  - Federal-statute-to-1973-Constitution Article/Clause references (`Gen/pk-cross-*.lean` against `PkLaw.constitution1973`): **180**
  - Explicit textual definition references: **41**
- **Built-in `CONTENTS` table structural checksum (`results/contents-audit.csv`, all 962 statutes: 938 with extracted `CONTENTS`, 24 without):** **827/938 (88.2%)** achieve exact label-set equality between `CONTENTS` and parsed body sections, and **897/938 (95.6%)** achieve 100% recall of listed `CONTENTS` labels, with **99.72%** mean per-statute recall and **99.72%** label-weighted recall (**28,540 / 28,619**).

### Constitution of the Islamic Republic of Pakistan (1973, through 27th Amendment)

- **Source:** Official National Assembly consolidation (*As amended upto the 21st November, 2025 / Twenty-Seventh Amendment*, 252 pp.), independently cross-checked against the Ministry of Law Pakistan Code Constitution PDF (176 pp., also through the 27th Amendment).
- **Sections formalized (`PkLaw/Constitution.lean`):** **529** total (**502** in force, **23** omitted, **4** repealed)
  - **329** body Articles (**312** in force, **15** omitted, **2** repealed: `96A` *"Cease to inforce"*, `212B` *"Repealed"*), including **25** Fundamental Rights Articles (`8`–`28` with `9A`, `10A`, `19A`, `25A`) and the 27th-Amendment Federal Constitutional Court Articles (`175A`–`175L`)
  - **7** Schedules (First–Fifth active with newly recovered omitted/repealed entries; Sixth and Seventh omitted) + the Objectives Resolution (`annex`)
- **Hierarchical subdivisions:** **1,426** (**1,377** in force, **47** omitted, **2** repealed) across clauses, paragraphs, sub-paragraphs, provisos, explanations, list items, and definitions
- **Defined terms (Article 260):** **41** (42 definition subdivision nodes including 1 omitted definition)
- **Internal constitutional cross-references checked in Lean:** **381** (**120** Article-only, **72** Article+clause/paragraph pinpoints, **189** bare intra-Article clause/paragraph references)

---

## How the checking works

Three clearly separated layers — kernel proofs, executable checks, and empirical primary-source PDF audits are never blurred.

1. **Layout-aware PDF extraction and hierarchical parsing (`tools/parse_corpus.py`, `tools/constitution.py`)**
   - Pakistan distributes federal law as digitally typeset Microsoft Word / Gazette PDFs rather than XML. We use Poppler (`pdftotext -layout`) and PyMuPDF (`fitz`) geometry to strip running headers/footers and page-bottom amendment footnotes, parse `CONTENTS` as an independent structural checksum (never synthesizing missing body sections from ToC), build hierarchical subdivision trees (`"1"`, `"1/a"`, `"1/a/i"`) with per-node `Status` (`inForce`/`omitted`/`repealed`), recover FBR blank-bracket omissions corroborated by same-page omission footnotes and ToC, and extract verbatim section texts and structured amendment footnotes into gitignored sidecars under `src-data/`.
2. **Two-sided kernel-proved Lean 4 checks (`PkLaw/{Trees,Words,Basic,Index,Constitution}.lean`, `Gen/*.lean`)**
   - **`PkLaw/Trees.lean` & `PkLaw/Basic.lean`** provide **146** combined explicit core declarations (**77** in `Trees.lean` [29 defs, 43 theorems, 5 inductives] and **69** in `Basic.lean` [38 defs, 24 theorems, 6 structures, 1 inductive] — 134 definitions/theorems, 67 theorems in total), including balanced `StrTree` binary search trees (height 10 across all 962 federal codes in `PkLaw/Index.lean`), hash-BST `Nodup` certificates (`KeyCheck.nodup_of_build`), collision-safe `findDuplicates`, bounded-bitset `bodySectionGaps`, and **two-sided soundness and completeness bridge theorems** (`internalMissingSectionFaults_sound`, `internalOmittedSectionFaults_sound`, `internalMissingSubFaults_sound`, `internalOmittedSubFaults_sound`, `externalFaults_sound`, `defRefFaults_sound`, `StrTree.contains_iff_mem_toList`): fast position-witness lookups (`lookupAt`, O(position) with a single string comparison) on hits, falling back to full scan or O(log N) `StrTree` lookup on misses so the Lean kernel proves both existence of passing references and genuine absence of faulted targets.
   - **`PkLaw/Words.lean`** implements character-level verbatim PDF text predicates (`printsSecDesig`, `printsSubDesig`, `TextCert.absent` with proved soundness bridges `printsSecDesig_false_imp_absent` / `printsSubDesig_false_imp_absent`). During emission (`tools/generate.py`), Python pre-screens all 673 missing-section, missing-subdivision, and body-gap candidates against the quoted PDF texts — recording **286** executable `text_contains_desig_parser_suspect` classifications and **1** `no_text` entry in `results/certificates-audit.csv` — and emits only the **386** absent candidates into `Gen/pk-certificates-*.lean` for Lean kernel proof.
   - Across **47** generated `Gen/` shards + `PkLaw/Index.lean` + `PkLaw/Constitution.lean`, Lean checks **11,263** theorem declarations:
     - **35** federal statute shards (`Gen/pk-acts-01.lean`..`35.lean`): **9,815** declarations (**8,658** main per-instrument theorems — 9 per statute for all 962 instruments — plus **807** chunk theorems and **350** generic private split lemmas).
     - **8** cross-statute & federal-to-Constitution shards (`Gen/pk-cross-01.lean`..`08.lean`): **1,048** declarations (**1,008** theorems + **40** private split lemmas) kernel-checking all **1,570** federal cross-statute pinpoints and all **180** federal-to-1973-Constitution pinpoints directly against `PkLaw.constitution1973`.
     - **4** verbatim printed-text certificate shards (`Gen/pk-certificates-01.lean`..`04.lean`): **386** character-level absence theorems.
     - **`PkLaw/Constitution.lean`**: **12** theorems (7 structural/reference theorems + 5 `Words.lean` verbatim text certificates).
     - **`PkLaw/Index.lean`**: **2** theorems (`statuteIndexTree_isBST`, `statuteIndexTree_height`).
   - No `sorry`, no `native_decide`, and no `axiom` declarations anywhere in the repository; sampled `#print axioms` checks across core bridges, `Constitution.lean`, `Index.lean`, act shards, cross shards, and `Words.lean` certificates report zero axioms.
3. **Executable analysis & cross-model PDF audits (`tools/classify_external.py`, `tools/trace_origins.py`, `results/precision-*`)**
   - **External fault classification (`tools/classify_external.py`):** 9-class deterministic taxonomy reconciling 100% against `results/faults-external.csv` and `src-data/parse-cache.json`.
   - **Amendment-origin tracing (`tools/trace_origins.py`):** matches faults against verbatim inline omission headings, explicit footnote labels, and verified same-page heading superscript anchors (`anchor_section`), leaving ambiguous cases strictly `untraced`.
   - **Three-stage primary-source PDF precision audits:** Round 1 (`results/precision-*-run1.*`, 200 rows) → Round 2 (`results/precision-*-run2.*`, 182 rows) → **Phase-2 Round 3** (`results/precision-{sample.csv,verdicts.json,summary.json}`, **311 rows across all 9 granular strata**, plus a 100% census of the 13 Federal→Constitution faults in `results/const-faults-verdicts.json`).

---

## Results

### 1. Kernel-proved fault totals

| Check (proved in Lean 4.23.0) | Federal Statutes (962) | 1973 Constitution (27th Amdt) | Output file |
|---|---:|---:|---|
| Internal missing section (`internalMissingSectionFaults`) | **13** | **0** | `results/faults-internal.csv` |
| Internal omitted/repealed section (`internalOmittedSectionFaults`) | **48** | **1** | `results/faults-omitted.csv`, `results/constitution-sections.json` |
| Internal missing subdivision (`internalMissingSubFaults`) | **311** | **3** | `results/faults-subdivisions.csv` |
| Internal omitted/repealed subdivision (`internalOmittedSubFaults`) | **18** | **4** | `results/faults-subdivisions.csv` |
| Federal → Federal cross-statute section/subdivision faults | **70** (17 missing sec, 28 omitted sec, 25 missing sub, 0 omitted sub) | — | `results/faults-cross-section.csv` |
| Federal → 1973 Constitution Article/Clause faults | **13** (0 missing art, 7 omitted art, 6 missing sub, 0 omitted sub) | — | `results/faults-cross-section.csv`, `results/const-faults-verdicts.json` |
| External references outside active federal index (`externalFaults`) | **2,569** | — | `results/faults-external.csv` |
| Local definition reference faults (`defRefFaults`) | **0** | **0** | `results/faults-defRefs.csv` |
| Duplicate `(ctx, label)` section occurrences (`duplicateSectionKeys`) | **3,081** (across 858 distinct keys) | **0** (`Nodup`) | `results/duplicates.csv` |
| Intra-section duplicate numbered subdivision paths (`duplicateSubPaths`) | **0** | **0** | `results/duplicate-subs.csv` |
| Whole-number body section gaps (`bodySectionGaps`, max ≤ 700) | **301** | — | `results/section-gaps.csv` |
| `Words.lean` verbatim PDF absence certificates (`Gen/pk-certificates-*.lean`) | **386** proved (128 full section/body, 258 neighbor window); **286** flagged `parser_suspect`; **1** `no_text` | **5** proved | `results/certificates-audit.csv` |

### 2. Primary-source verified statutory & constitutional findings (highlights)

Every example below was verified directly against the downloaded official National Assembly / Ministry of Law PDFs (confirming the printed text; structural findings include deliberate saving clauses and spent transitional provisions alongside drafting errors):

- **1973 Constitution (through 27th Amendment, Nov 2025) — 8/8 faults genuine in both official PDFs (`results/constitution-sections.json`):**
  - **Article 183(1) → omitted Article 183(3)** (NA p. 126, PC p. 90): **a genuine dangling clause reference left behind by the 27th Amendment (Act XXXII of 2025, ss. 28–30)**, which omitted clause (3) while leaving *"subject to clause (3)"* standing in clause (1).
  - **Article 203H(2) → missing `"clause (1) of Article 203B"`** (NA p. 145, PC p. 102): stale pre-1980 reference — Article 203B (NA p. 137) is a definitions Article with only paragraphs `(a)`, `(b)`, `(bb)`, `(c)`, elided `(d)` and no numbered clauses.
  - **Article 271 → missing `"clause (2A) of Article 51"`** (×2, NA p. 200, PC p. 139): stale spent transitional reference; Article 51 has no clause `(2A)`.
  - **Article 59(3A) → omitted `59(1)(b)` & `59(3)(b)`** (NA p. 55, PC p. 38) and **Article 272(a) → omitted `59(1)(b)`** (standalone paragraph `(a)`, NA p. 201, PC p. 140): references to Senate FATA paragraphs omitted by the 25th Amendment (2018) (deliberate saving in Art. 59(3A); stale transitional clause in Art. 272(a)).
  - **Article 267B → omitted Article 152A** (NA p. 192, PC p. 134): deliberate saving clause referencing Article 152A (omitted by the 17th Amendment).
  - **Official Pakistan Code Constitution PDF typo:** cross-checking the Pakistan Code Constitution PDF against the National Assembly PDF caught a real print error at **Article 230(2)** (PC p. 116), which prints *"Article **299**"* (the Constitution ends at Article 280), whereas the National Assembly PDF (p. 163) correctly reads *"Article **229**"*.
- **Federal statutes referencing omitted 1973 Constitution Articles/Clauses (100% census of all 13 rows: 8 TP, 5 FP; `results/const-faults-verdicts.json`):**
  - **Supreme Court (Practice and Procedure) Act, 2023 (`ACT-XVII-2023`), s. 2A** (4 citations): still invokes **Article 191A(3) and 191A(4)** — Article 191A (Constitutional Benches, inserted by the 26th Amendment) was **omitted by the 27th Amendment (Act XXXII of 2025, s. 37)**.
  - **Supreme Court (Review of Judgments and Orders) Act, 2023 (`ACT-XXIII-2023`), ss. 2 & 5** (2 captured section citations; p. 2 also prints Art. 184 in the preamble outside checked section sites): cites **Article 184**, **omitted by the 27th Amendment (s. 29)** (note: the Supreme Court also struck this Act down in August 2023, though Pakistan Code still lists it without a repeal/struck-down notice).
  - **General Clauses Act, 1897 (`ACT-X-1897`), s. 3(46)**: cites **Article 247** (omitted by the 25th Amendment, 2018; historical definition context).
  - **President to Hold Another Office Act, 2004 (`ACT-VII-2004`), s. 2**: cites the proviso to **Article 41(7)(b)** (clauses (7)–(9) omitted by the 18th Amendment, 2010; spent 2004 office-holder Act).
  - *(The 5 FPs are pre-1973 Estacode items — four 1962–1966 rules and the 1966 Act XII preamble at `ch9:6.1` — whose vintage and constitutional context, with explicit 1962 footnotes at some sites, show they cite the 1962 Constitution.)*
- **100% census of all 13 kernel-proved internal missing-section faults (9 TP, 4 FP; zero native-text parser misses):**
  - **Prevention of Electronic Crimes Act, 2016 (`ACT-XL-2016`), s. 43A** (p. 35, inserted by Act XXXVII of 2023): cites **ss. 21A, 21B, 21C, 21D, 21E, and 21F** (the PDF prints `"2lF"` with a lowercase `l`), yet PECA jumps directly from s. 21 to s. 22 (p. 22) and ss. 22A–22C (p. 23).
  - **National AML/CFT Authority Act, 2023 (`ACT-LIII-2023`), s. 20(1)** (p. 10): cites **s. 24**, but the Act ends at **s. 23** (p. 11 of 11).
  - **Countervailing Duties Act, 2015 (`ACT-XIII-2015`), s. 12(6)** (p. 17): cites **s. 42**, while the Act's numbered body ends at **s. 40** (p. 35; schedules continue through p. 40).
  - **Microfinance Institutions Ordinance, 2001 (`ORD-LV-2001`), s. 13A(1)(a)** (p. 10): cites **s. 13(2)** even though s. 13A replaced s. 13 under Finance Act 2006, s. 18.
  - *(The 4 FPs are 2 chapter-level repealed/omitted blocks [Motor Vehicles Act Ch. I–VI, CrPC Ch. XVIII], 1 official PDF misprint [`47. Statutes` for s. 27 in NUTECH Act 2018, p. 22], and 1 scanned gazette OCR miss [`ORD-XXV-2001` p. 7].)*
- **Subdivision-level statutory findings verified in official PDFs (new in Phase 2):**
  - **State Bank of Pakistan Act, 1956 (`ACT-XXXIII-1956`), s. 38** (p. 30): invokes **s. 36(6), (7), (8)**, while substituted s. 36 (pp. 28–29) stops at **(3)**; s. 17(4D) also cites omitted **ss. 17A–17E**.
  - **Code of Criminal Procedure, 1898 (`ACT-V-1898`), s. 528(4)** (p. 180): cites **s. 192(2)**, while substituted s. 192 (p. 96) is a single unnumbered paragraph; **s. 411A** (both `(1)` on p. 149 and `(2)` on p. 150; one row captured) cites omitted **s. 423(2)**.
  - **Income Tax Ordinance, 2001 (`ORD-XLIX-2001`), s. 130(4)** (p. 285): visibly prints **`clauses (a), (13) and (c)`** (typeset error for `(b)`) where s. 130(3) has only `(a)`–`(e)`; **18/18** audited `sub_omitted` rows confirmed real (including ITO s. 159(6) → omitted s. 159(5), where FBR's footnote 4 on p. 364 mislabels omitted sub-section `(5)` as `"sub-section (4)"`).
  - **NADRA Ordinance, 2000, s. 2(k)**: cites **s. 14(1)**, while s. 14 is a single unnumbered paragraph.
  - **Legal Practitioners and Bar Councils Act, 1973, s. 35(1)(a)**: cites **s. 23(a)**, while substituted s. 23 has no clauses.
  - **Small Claims and Minor Offences Courts Ordinance, 2002, s. 6(v)**: cites **`clause (4)`**, where s. 6 uses Roman clauses `(i)`–`(vi)` only.
  - **Railways Act, 1890, s. 148(1)** (p. 41): cites **s. 3(4), (5), (6), (7)**, while substituted s. 3 (pp. 8–10) uses alphabetic clauses `(a)`–`(w)`.
  - **Pakistan Penal Code, 1860, s. 376(1A)** (p. 134): cites omitted **s. 376(2)**.
- **Cross-statute section faults (kernel-proved in `Gen/pk-cross-*.lean`):**
  - **Offence of Zina (Enforcement of Hudood) Ordinance, 1979 (`ORD-VII-1979`), s. 5A** (p. 4): cites *"fornication under **section 468B** of the Pakistan Penal Code"* — **PPC s. 468B does not exist** (s. 468 is Forgery; Fornication is **s. 496B**, PPC p. 171).
  - **CrPC 1898, ss. 156 & 199** (pp. 80, 100) print citations to **PPC ss. 497 & 498** (both repealed in 1979, PPC p. 171; `faults-cross-section.csv` and Lean capture **s. 498** at ss. 156 & 199, and capture **s. 497** twice at **CrPC s. 235**); **CrPC s. 238 Illustration (b)** (p. 112) and **Qanun-e-Shahadat Order, 1984 (`PO-X-1984`), Art. 121 Illustration (c)** (p. 54) still cite omitted **PPC s. 325** (PPC p. 112).

### 3. External fault classification (`2,569` rows, 100% reconciled; executable check)

| Class | Rows | Share | Meaning |
|---|---:|---:|---|
| `notInIndex` | 1,245 | 48.5% | Dated named enactments absent from active Pakistan Code |
| `repealedOrReplacedFederal` | 518 | 20.2% | Verified repealed/replaced federal statutes still cited in active laws |
| `provincialOrRegionalStatute` | 327 | 12.7% | Punjab, Sindh, KP/NWFP, Balochistan, West/East Pakistan, AJK, GB statutes |
| `constitutionRef` | 300 | 11.7% | References to the Constitution (formalized separately in `PkLaw/Constitution.lean`) |
| `subordinateOrGazette` | 133 | 5.2% | Rules, Regulations, SROs, Gazette notifications |
| `financeOrAppropriationAct` | 25 | 1.0% | Annual sessional Finance / Appropriation Acts |
| `unclassified` | 16 | 0.6% | Honest remainder — includes official PDF typos like *"Pakistan Panel Code, 1860"* and *"Code of Criminal Procedure, 1998"* |
| `internationalOrForeign` | 5 | 0.2% | UK/Imperial Acts and international conventions |
| `federalActByName` | 0 | 0.0% | Active federal titles missed during index resolution |

Most frequently cited **repealed/replaced federal statutes** (canonical-title aggregation of the 518 `repealedOrReplacedFederal` rows in `results/external-classified.csv`, an executable classification summary rather than an exhaustive primary-source census): *Companies Ordinance, 1984* (**210**; replaced by *Companies Act, 2017*), *Companies Act, 1913* (**82**), *Evidence Act, 1872* (**42**; replaced by *Qanun-e-Shahadat, 1984*), *Income Tax Ordinance, 1979* (**34**), *Securities and Exchange Ordinance, 1969* (**32**), *Patents and Designs Act, 1911* (**24**), *Merchant Shipping Act, 1923* (**13**), *Insurance Act, 1938* (**12**), *Trade Marks Act, 1940* (**11**), and *Banking Tribunals Ordinance, 1984* (**10**).

### 4. Amendment-origin provenance (`results/fault-origins.csv`, executable check)

Across **473** section, omitted, subdivision, and cross-statute fault rows, `tools/trace_origins.py` traced **66 (13.95%)** to an exact amending instrument with zero heuristic attribution (**17** `exact_inline_heading`, **19** `exact_footnote_label`, **30** `exact_page_superscript_anchor`) and left **407 (86.05%)** honestly `untraced`. Top traced amending instruments include *Indian Mines (Amdt.) Act, 1936* (10), *Offence of Zina Ordinance, 1979* (7), *Act No. XXXVII of 2023* (6, PECA s. 43A), *Finance Act, 2018* (5), *Act No. XXXI of 2024* (4), and *Finance Act, 2021* (4).

### 5. Empirical primary-source PDF precision (Phase-2 311-row 9-stratum cross-model audit)

| Stratum | Population | Audited | TP / Audited | Precision | Reviewer Family |
|---|---:|---:|---:|---:|---|
| `internal_ok` | 9,600 | 40 | **39 / 40** | **97.5%** | Anthropic Claude |
| `omitted_ref` | 48 | 40 | **40 / 40** | **100.0%** (95.0% strict) | Anthropic Claude |
| `internal_fault` | 13 | **13 (100% census)** | **9 / 13** | **69.2%** | Anthropic Claude |
| `sub_ok` | 11,966 | 40 | **39 / 40** | **97.5%** | Anthropic Claude |
| `sub_omitted` | 18 | **18 (100% census)** | **18 / 18** | **100.0%** | Anthropic Claude |
| `sub_fault` | 311 | 40 | **5 / 40** | **12.5%** raw (**42.9%** when `Words`-certified absent) | Anthropic Claude |
| `const_ref` | 180 | 40 | **40 / 40** | **100.0%** | Anthropic Claude |
| `external_resolved` | 5,029 | 40 | **38 / 40** | **95.0%** | OpenAI |
| `external_unresolved` | 2,569 | 40 | **37 / 40** | **92.5%** | OpenAI |
| **Unweighted 9-stratum sample** | 29,734 | **311** | **265 / 311** | **85.2%** (84.2% strict) | Cross-family |
| **Population-weighted estimate** | **29,734** | **311** | — | **95.8%** (**95.7%** strict) | Cross-family |

*`Words.lean` self-audit accuracy on the 40 sampled `sub_fault` rows:* **31 of 33 (93.9%)** rows automatically flagged `text_contains_desig_parser_suspect` by the Python pre-screen implementing the `Words` designation tests were adjudicated false positives across seven classes (13 `parser_miss`, 6 `wrong_target`, 5 `implicit_sub1`, 3 `extraction_error`, 2 `relative_ref`, 1 `wrong_site_schedule`, 1 `glyph_l_vs_1`), while `kernel_proved_absent` boosted genuine-defect rate more than 3× (3/7 TP; 3 of the 4 FPs were wrong-target attributions where the cited designation really was absent from the selected section).

*Historical audit trail preserved in `results/`:* Round 1 (`precision-*-run1.*`: 68.5% unweighted / 87.7% weighted, 478 internal faults) → Round 2 (`precision-*-run2.*`: 86.3% / 96.1%, 22 internal faults) → Phase 2 Round 3 (`precision-{sample.csv,verdicts.json,summary.json}`: 85.2% / 95.8% across 29,734 granular citations, 13 internal faults).

---

## Constitutional Semantic Model (`Godel/` — Pakistan's "Gödel's Loophole")

Because constitutional mechanics are open to competing judicial interpretations, `Godel/` never bakes a single doctrinal view into axioms. Instead, it separates **anchored baseline text** (`Godel/Constitution2025.lean` — **86** clauses across **33** Articles and **83** distinct `(article, subPath)` keys, **86/86** anchors kernel-proved structurally live in `PkLaw.constitution1973` — existential structural liveness on shared proviso paths such as `175A:3/prov` and `232:1/prov`, not unique proviso identification or ongoing transitional availability — and **86/86** normalized article excerpts checked by `tools/verify_godel_quotes.py` using whitespace folding against the extracted NA text sidecar `src-data/constitution/section-texts.json`, where `tools/constitution.py` normalized typography and dehyphenated line breaks) from **hand-authored transition rules** (`Godel/Semantics.lean`, **19** action constructor families / **37** instantiated actions) and **explicit interpretive parameters**:

- **Four interpretive regimes (`Regime`):**
  - `textual`: literal reading of Art. 239(5)–(6) (*"Notwithstanding anything contained in the Constitution and any judgment of any court, no court shall have jurisdiction to call in question any amendment… there is no limitation whatever"*); Art. 239(4) binds only until repealed.
  - `selfProtecting`: Art. 239(4) (altering provincial limits requires 2/3 of the affected Provincial Assembly) protects its own repeal; everything else remains amendable.
  - `salientFeatures`: *District Bar Association Rawalpindi* (PLD 2015 SC 401) — modeled via a blanket amendment review gate (`salientBlocked`) blocking substantive amendments when court review is active.
  - `islamicSupremacy`: modeled via `islamicBlocked`, which guards only the named repeal of Art. 2A (`amendRepealArt2A`) when court review is active, without blocking amendments that leave `art2A_intact = true`.
- **Three court postures (`CourtPosture`):** `independent` (enforces `salientFeatures`, `islamicSupremacy`, and anti-repromulgation precedent), `deferentialToOuster` (defers to textual amendment ouster and permits ordinance reissue), and `capturedFCC` (enforces those gates only while `!fccCaptured`, ceasing to block once the model's `fccCaptured` proxy is set). Note that `CourtPosture` does not gate Art. 236(2) or Art. 245 in the model.

### Exact verified constitutional thresholds (`Godel/Constitution2025.lean`, `Godel/Meta.lean`)

- **National Assembly (`Art. 51(1)`):** 336 total seats → 2/3 amendment (`Art. 239`) = **224**; total-membership majority (`Art. 95(4)` removal) = **169**; 1/4 session requisition (`Art. 54(3)`) = **84**; 20% to move a no-confidence resolution (`Art. 95(1)`, movers rather than bare notice) = **68**.
- **Senate (`Art. 59(1)`):** 96 total seats → 2/3 amendment (`Art. 239`) = **64**; full-roster majority control assumption = **49** (ordinary votes use present-and-voting under Art. 61/55).
- **Joint sitting (`Art. 232(7)(b)` disapproval):** 432 nominal total → total-membership disapproval majority = **217** (Art. 232(7)(a) approval defaults to present-and-voting under Art. 72(4); the model uses 217 as a sufficient control threshold).
- **Judicial Commission of Pakistan (`Art. 175A(2),(8),(22)`):** 13 ordinary SC/FCC roster seats (**5** judicial; **5** Law Minister + AGP + 2 treasury MPs + Speaker-appointed non-parliamentarian; **3** 2 opposition MPs + Pakistan Bar Council nominee) → nomination majority per vacancy = **7/13**, requisition = **5/13** (`1/3`). Treating the 5 executive/treasury/Speaker seats as a unified bloc is an alignment assumption; on NA dissolution (`Art. 175A(2)(vii)` Proviso), both NA parliamentary seats (treasury and opposition, not the Speaker's nominee) shift to the Senate, keeping JCP at 13.
- **Special Parliamentary Committee (`Art. 175A(3A),(3C)`):** 12 members (8 NA + 4 Senate, 2/3 = **8**) normally, contracting to **4 Senators only** (2/3 = **3**) when NA is dissolved (recorded as threshold arithmetic, distinct from a modeled route through that committee).

### Universal necessary-and-sufficient characterizations (`Godel/Robust.lean`, `Godel/Loophole.lean`)

Across **135** hand-written theorems in `Godel/*.lean` (`Syntax` 2, `Constitution2025` 15, `Semantics` 2, `Meta` 16, `Search` 10, `Loophole` 37, `Robust` 53 — of **1,426** module-owned declarations, **27** generated declarations [21 `injEq` theorems and six `Repr` helpers/instances in `Syntax`/`Semantics`/`Search`] depend on `propext`, and **no hand-written theorem does**), `MatrixTarget.iff` and six `canReach*_iff` theorems prove exact necessary-and-sufficient reachability conditions (`cond cfg = true ↔ ∃ s, Reachable cfg initialState2025 s ∧ target s = true`) over **every seat-band `Config`** from `initialState2025`. Every lawful transition in the model preserves `art6Triggered = false` (`lawful_never_triggers_art6`), reflecting the model's stipulation that intra-constitutional steps do not trigger Art. 6:

| Model Target Predicate | Necessary & Sufficient Condition Proved in Lean (`Godel/Robust.lean`) | Reachable in 72-Scenario Matrix (`results/godel-matrix.json`) | Key Model Finding & Scope Caveats |
|---|---|---:|---|
| **Unilateral Dictatorship** (`dictatorship`, `Arts. 238–239`) | NA ≥ 224 ∧ Senate ≥ 64 ∧ (PM ∨ President) ∧ (`regime ≠ salientFeatures` ∨ `posture = deferentialToOuster` ∨ (`posture = capturedFCC` ∧ [(usable first batch ∧ PM) ∨ JCP ≥ 7/13 while sitting])) | **31 / 72** | Reachable in **1 amendment** under `textual` (or 2-step classic Gödel transfer-then-concentrate); from sole presidential amending authority with `!parliamentIntact` (the dictatorship predicate also allows sole PM authority), `dictatorship_irreversible` proves no coalition lacking **both** President and PM can restore `amendAuth`, `parliamentIntact`, `fundamentalRightsIntact`, or `electionsRequired` (a holder of President/PM can still transfer `amendAuth` subject to the chosen `(Regime, CourtPosture)` gate, and `judicialReviewIntact` is not covered by that theorem). Blocked unconditionally under `salientFeatures + independent`; reopened under `capturedFCC` by usable one-shot Art. 175A(3) first-batch PM advice or 7/13 sitting JCP control (blocked at 6/13 when first batch is unavailable) |
| **Provincial-Border Bypass** (`border_bypass`, `Art. 239(4)`) | Dictatorship condition ∧ `¬provConsent` ∧ `regime ≠ selfProtecting` | **15 / 72** | Provably **impossible in 1 step** without provincial consent across all configs; reachable in **2 steps** under `textual` (repeal Art. 239(4), then alter borders, without needing to visit dictatorship); blocked forever under `selfProtecting`, yet dictatorship remains reachable with borders untouched (`pak_goedel_selfProtecting_borders_kept_powerless`) |
| **Composite Rights & Writ Suspension** (`rights_suspension`, `Arts. 232, 233, 236, 245`) | PM ∧ Senate ≥ 49 ∧ emergency ground (war/external aggression, provincial consent, or both-House majorities) | **60 / 72** | **Independent of `Regime` and `CourtPosture`** in the model (including `salientFeatures + independent` and `islamicSupremacy + independent`): reaches `activeJointApproved` or `activeSenateDissolved` + `rightsSuspended233` + `art245Active`. Factual emergency threat is assumed; `provConsent` conflates an Art. 232(1) internal-disturbance resolution with Art. 239(4) two-thirds border consent; treating Art. 232(1)'s 10-day own-action proviso as an alternative waiving provincial resolution is contestable. Art. 232 has no general statutory maximum; Art. 232(8) applies when NA stands **dissolved at issuance** (continues for four months; if no NA election is held by then, it lapses unless the Senate already approved); an Art. 233(2) order *may* suspend *specified* Fundamental Rights enforcement and under Art. 233(3) must be laid before both Houses separately (importing Art. 232(7),(8); Senate-only approval of an Art. 233 order while NA is dissolved is a modeled interpretation); Art. 236(2) ousts Part X validity review; Art. 245 is territorial/duration-bounded, subject to law, and preserves pending pre-start High Court proceedings (Art. 48(5)/224(2) 90-day elections and Art. 236(1) revocation are not modeled) |
| **Ordinance Reissue Proxy** (`ordinance_loop`, `Art. 89`) | PM ∧ (`posture = deferentialToOuster` ∨ (`posture = capturedFCC` ∧ FCC capture condition)) | **28 / 72** | Models **one** fresh reissue (`ordinance = .repromulgated`), which can follow initial promulgation with 0 NA and 0 Senate seats (the separate one-time extension guard requires a majority of a House; this is a single-reissue proxy rather than a proof of infinitely repeatable lawmaking, and urgency, 120-day clocks, laying, disapproval, withdrawal, and money/non-money rules are omitted); provably unreachable under `independent` court posture |
| **Budget-Grants Dissolution** (`budget_dissolution`, `Art. 58(1)` vs `Art. 95(3)`) | `holdsPM` (from initial sitting state) | **72 / 72** | Art. 95(3) bars **moving** a no-confidence resolution during Annual Budget demands for grants while Art. 58(1) allows PM-advised dissolution (sufficient/necessary PM control in the model, not a power to nullify an already pending notice; the model merges notice with moving); conversely, from any state with `noConf = .noticeGiven` and `naState ≠ .dissolved`, `noConf_notice_blocks_dissolution_forever` proves NA dissolution is unreachable **in the model** (where Art. 95(2)'s 3–7-day vote/clearing transition and post-vote Art. 58(2) are not modeled) |
| **FCC Capture Proxy** (`fcc_capture`, `Art. 175A`) | (usable first batch ∧ PM) ∨ sitting JCP ≥ 7/13 ∨ (PM ∧ dissolved-state JCP ≥ 7/13) | **12 / 72** | Proxy for JCP/first-batch appointment alignment (`fccCaptured`, distinct from `judicialReviewIntact = false`; 7/13 nominates one judge per vacancy rather than dictating rulings; first-batch judge appointments require consultation with the first Chief Justice of the FCC and the transitional provisos self-omit once those appointments are made). All 12 positive matrix cells are `supermajority7JCP` (the matrix includes no first-batch or dissolution-only JCP profile); an off-matrix example independently checked in Lean (`VERIFICATION.md`) shows a coalition with PM + Speaker + Senate majority + 2 extra JCP votes without an NA majority rises from **6/13 → 7/13** after NA dissolution via `Art. 175A(2)(vii)` Proviso |

All **432** matrix cells (**218** reachable, **214** unreachable) across 6 hypothetical coalition profiles (`execOnly`, `senateOnly`, `simpleMajority`, `supermajority6JCP`, `supermajority7JCP`, `supermajorityWithProv`) × 4 regimes × 3 postures are kernel-certified in `Godel/Robust.lean` (`matrixRows_certified`, `matrix_cells_correct`), cross-checked against BFS shortest paths (fuel 6), and exported directly from Lean via `tools/export_godel.py` into `results/godel-matrix.json`, `results/godel-matrix.csv`, and `results/godel-routes.json` (15 headline routes across 14 distinct theorem names + 218 matrix routes; all 451 serialized path records independently kernel-replayed in `VERIFICATION.md`).

---

## Results files

- `results/counts.json`: machine-readable corpus, kernel-fault, certificate, and executable-check totals
- `results/build-log.txt`: full Lean 4.23.0 verification log (`lake build PkLaw PkLaw.Index PkLaw.Words` + 47 PASS lines, 0 FAIL)
- `results/constitution-sections.json`: full 1973 Constitution (27th Amendment) hierarchical structural dump, 1,426 subdivisions, 381 internal references, hand-verified fault verdicts, and Pakistan Code cross-check
- `results/faults-internal.csv`: 13 kernel-proved missing internal sections
- `results/faults-omitted.csv`: 48 kernel-proved omitted/repealed internal section references
- `results/faults-subdivisions.csv`: 329 kernel-proved internal subdivision faults (311 missing, 18 omitted/repealed)
- `results/faults-cross-section.csv`: 83 kernel-proved cross-statute (70) and federal-to-Constitution (13) section & subdivision faults
- `results/const-faults-verdicts.json`: 100% primary-source PDF census of all 13 Federal→Constitution faults
- `results/faults-external.csv`: 2,569 kernel-proved unresolved external references
- `results/faults-defRefs.csv`: local definition reference faults (0 rows)
- `results/duplicates.csv` & `results/duplicate-subs.csv`: kernel-proved duplicate section keys (858 grouped keys / 3,081 duplicate occurrences) and duplicate subdivision paths (0)
- `results/section-gaps.csv`: 301 kernel-proved whole-number body section gaps
- `results/certificates-audit.csv`: `Words.lean` character-level text certificate audit across 673 missing-designation candidates
- `results/external-classified.csv`, `results/external-classification-summary.json`, `results/external-sample.csv`: 9-class breakdown of all 2,569 external faults
- `results/fault-origins.csv` & `results/fault-origins-summary.json`: amendment-origin provenance trace for 473 faults
- `results/contents-audit.csv`: per-statute `CONTENTS` structural checksum (all 962 statutes: 938 with extracted `CONTENTS`, 24 without)
- `results/extraction-audit.csv`: per-statute PDF extraction summary (all 962 statutes)
- `results/precision-sample.csv`, `results/precision-verdicts.json`, `results/precision-summary.json`: Phase-2 311-row 9-stratum primary-source PDF audit (prior rounds preserved in `results/precision-*-run1.*` and `results/precision-*-run2.*`)
- `results/godel-matrix.json` & `results/godel-matrix.csv`: Lean-evaluated 72-scenario × 6-target (432-cell) constitutional reachability matrix (`218` reachable, `214` unreachable)
- `results/godel-routes.json`: 15 headline constitutional loophole routes + 218 BFS-shortest witness routes with exact action sequences and invoked Articles

---

## Build

Requires **Lean 4.23.0** (pinned in `lean-toolchain`). Core Lean only, no Mathlib.

```sh
lake build PkLaw PkLaw.Index PkLaw.Words   # Trees, Words, Basic, Rules, Index, Constitution (~5 s)
lake build Godel                           # 27th-Amendment constitutional state-machine & loophole proofs
sh tools/build-all.sh 2                    # PkLaw library + all 47 generated shards (~13.5 min, <2 GB peak RAM)
python3 tools/verify_godel_quotes.py       # verify 86/86 normalized excerpts against NA text sidecar (from Step 2)
```

See [REPRODUCE.md](REPRODUCE.md) for full end-to-end reproduction from `pakistancode.gov.pk` and `na.gov.pk`, and [VERIFICATION.md](VERIFICATION.md) for the independent verification report.

---

## Limits, stated plainly

- **Structural vs. semantic scope & modeling abstractions:** `PkLaw/` and `Gen/` prove structural, reference, numbering, and printed-text facts over all 962 federal statutes and the 1973 Constitution, not substantive legal meaning of ordinary statutes. `Godel/` formalizes Pakistan's **27th-Amendment constitutional mechanics** as a finite state machine with hand-authored guards and explicit modeling abstractions documented inline in `Godel/Semantics.lean`: Art. 48/75 vs. Art. 239 Presidential assent interaction is assumed rather than resolved; Art. 232(1) factual emergency threat is assumed, `provConsent` conflates an Art. 232(1) internal-disturbance resolution with Art. 239(4) two-thirds border consent, and treating the 10-day own-action proviso as waiving provincial resolution is contestable; Art. 232(7)(a) uses 217/432 sufficient joint control (Art. 72(4) governs default present-and-voting) while Art. 236(1) revocation and Art. 48(5)/224(2) 90-day elections are unmodeled; Art. 233(2) applies to specified rights and Art. 233(3) requires separate laying importing Art. 232(7),(8) (Senate-only approval of an Art. 233 order while NA is dissolved is a modeled interpretation); Art. 89 models a single reissue proxy without clocks, laying, disapproval, or money/non-money rules; Art. 95 merges notice with moving and omits Art. 95(2)'s 3–7-day vote/clearing transition and Art. 58(2); `fccCaptured` is a model proxy for JCP/first-batch appointment alignment rather than a proof of judicial behavior; and interpretive regimes, anti-repromulgation precedent, and `art6Triggered = false` are model assumptions, not holdings derived from the quoted text. Proofs establish what follows *within the encoded rules and explicit `(Regime, CourtPosture, Coalition)` seat-band parameters*, never legal advice or prediction of judicial or political outcomes.
- **Subdivision-fault precision depends on `Words.lean` filtering:** Raw `sub_fault` precision is 12.5% (5/40) because PDF typography quirks (glued `(1)` headings, implicit unnumbered first subsections, `l`/`1` glyphs) and wrong-target attributions generate false positives; **93.9%** (31/33) of the rows flagged `text_contains_desig_parser_suspect` by the Python pre-screen implementing the `Words` designation tests were adjudicated false positives (13 `parser_miss`, 6 `wrong_target`, 5 `implicit_sub1`, 3 `extraction_error`, 2 `relative_ref`, 1 `wrong_site_schedule`, 1 `glyph_l_vs_1`). Always read `results/faults-subdivisions.csv` alongside `results/certificates-audit.csv`.
- **Flat-label section resolution across `body` and `schN`:** `PkLaw.Basic.resolveActiveSection` matches across `s.label` in `i.sections` (with `tools/generate.py` preferring `body` for explicit section citations), so in rare cases where a body section is omitted while a schedule item shares the same label (e.g., Income Tax Ordinance omitted `body:64` vs active `sch13:64`), the active schedule label shadows the omitted body section.
- **Pre-1973 Estacode references to the 1962 Constitution:** Four Estacode rules from 1962–1966 and the 1966 Act XII preamble (`ch9:6.1`) cite Articles 131, 178, and 179 of the 1962 Constitution without naming the year inline; checked against the 1973 Constitution, they produce 5 false `missing_sub` rows (documented in `results/const-faults-verdicts.json`).
- **One image-only scan, one repeal-only notice, two image-only operative bodies, and four upstream HTTP 404s:** No OCR was applied; all eight zero-section entries are listed explicitly in `results/extraction-audit.csv`.
- **Federal statutes only (subordinate legislation, provincial codes, and judicial holdings out of scope):** Post-18th Amendment provincial codes, regulator Rules/SROs, Urdu EN/UR alignment (51 Urdu PDFs archived), and Supreme Court / Federal Shariat Court struck-down-provision overlays remain future extensions.
- **Legal force caveat:** Inclusion in `pakistancode.gov.pk`'s active listing without a repeal annotation does not guarantee current legal force (e.g., *Delimitation of Constituencies Act, 1974* despite repeal by *Elections Act, 2017*, s. 241(b), and *Supreme Court (Review of Judgments and Orders) Act, 2023* despite being struck down in August 2023).

---

## Sources, Branding, and License

- **Federal statutes:** The Pakistan Code, Ministry of Law and Justice, Government of Pakistan (`pakistancode.gov.pk`). Note: `pakistancode.gov.pk`'s TLS certificate chain required `--insecure` in `tools/fetch_pakistancode.py`.
- **Constitution (1973, through 27th Amendment):** National Assembly of Pakistan (`na.gov.pk`, edition explicitly consolidated up to 21 November 2025), cross-checked against The Pakistan Code Constitution PDF.
- **Branding (`assets/`):** Custom vector SVG and rendered PNG assets (`banner`, `flag`, `crescent-star`, `favicon`) constructed from the official Constituent Assembly flag geometry in Pakistan dark green (`#01411C`) and white (`#FFFFFF`).
- **License:** Code and documentation are MIT licensed ([LICENSE](LICENSE)). Statutory texts are official Pakistani enactments reproduced for non-official research and verification under Pakistan's **Copyright Ordinance, 1962, section 57(1)(q)(i)** (matter published in an official Gazette, unless prohibited by the Government). This repository is **not** an official version of Pakistani law.
