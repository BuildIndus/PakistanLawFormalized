# Independent pre-release verification

**Date:** 2026-12-09 UTC · **Verifier:** Tilda / OpenAI ChatGPT (exact backend model identifier not exposed) · **Toolchain:** Lean 4.23.0 (`50aaf682e9b74ab92880292a25c68baa1cc81c87`), Lake `5.0.0-src+50aaf68`.

**Current overall verdict: PASS — the eight documentation and reproduction findings were corrected and re-verified.** The initial FAIL record and both document snapshots are preserved below. PASS applies to the checked release artifacts and stated verification scope; it is not an exhaustive validation of PDF extraction, statutory interpretation, citation adjudication, or every theorem's axiom dependencies.

## Re-verification of amended documentation

On 2026-12-09 UTC, the same verifier re-ran the independent recount and PDF inventory scripts; their output was byte-identical to the original audit output. The release library build (`lake build PkLaw PkLaw.Index`) again exited 0, and `python3 tools/classify_external.py --self-test` again passed 96/96. The targeted documentation check follows:

| Initial finding | Re-check | Evidence |
|---|---|---|
| PDF coverage | **PASS** | README distinguishes the single image-only scan `ORD-X-2025`, the one-page native-text repeal notice `ACT-I-1944`, two text-header/image-body cases, and four recorded 404s. The parser threshold counts fewer than 150 alphanumeric characters. REPRODUCE now distinguishes ~407 MB of English PDFs from ~795 MB total (795,375,929 PDF bytes across the three folders). |
| `CONTENTS` metrics | **PASS** | README distinguishes 816/937 exact label-set matches (87.1%) from 886/937 full listed-label recall (94.6%); all 962 CSV rows are disclosed, including 25 with no extracted labels. |
| Theorem count | **PASS** | README now reports 4,054 declarations: 3,848 main + 74 instrument-specific chunk + 132 generic private helpers, six generic helpers per shard. |
| Lookup complexity and axiom evidence | **PASS** | README correctly describes traversal proportional to the supplied position on a linked `List` and identifies the three groups sampled with `#print axioms`: Constitution, Estacode and Income Tax. |
| Precision provenance and overlap | **PASS** | README describes a newly drawn sample, with independently reconfirmed overlaps of 33 exact rows and 38 source/site/target matches. The `63/63` and `137/137` claims were removed; the development replay is identified as unpublished and is not independently verified here. |
| Primary-source pages and scope | **PASS** | PECA pp. 22–23, Countervailing Duties pp. 35–40, NUTECH pp. 22–23, and Banking Companies pp. 72 and 85–86 now match the inspected PDFs and context. README distinguishes both CrPC citations from the s. 498 hits actually captured by the executable CSV. |
| Repealed citation ranking | **PASS** | README matches the canonical ranking of the 478 classification rows: `193, 82, 38, 32, 29, 12, 11, 11, 10, 10`. It labels the ranking as an executable classification result, not a primary-source census. |
| Reproduction of the annotated sample | **PASS** | REPRODUCE writes the blank sample to `src-data/precision-sample-unannotated.csv` and requires verifying `input_sample_sha256` or matching citation fields before using positional IDs. The independently reconstructed blank sample matched the archived digest `3a573613d5b61c92119c40408f1359c838e0e5768123c8033aef0b750ce7ce56`; all 182 annotated IDs and verdicts reconcile. |

**Amended documentation SHA-256:** `README.md` `344b1757a5baf218c46db8280306cf360c2f3745f0383ab9410769be7353293a`; `REPRODUCE.md` `f4e9826b5a86f723c20def8017c60dd4837de9b712247d9a5eab792d916b8a59`.

## Initial audit record

**Initial verdict: FAIL — fix the README’s theorem totals, lookup complexity, `CONTENTS` interpretation, PDF coverage and page wording, repealed-title counts, and precision-audit provenance; make the reproduction instructions preserve the annotated sample.** The checked-in fault lists, corpus arithmetic, toolchain build, and sampled zero-axiom checks passed. The failures below describe the initial documentation snapshot, not defects in those kernel checks.

### Verification checklist

| Check | Result | Evidence |
|---|---|---|
| Federal corpus and eight structural/executable CSVs | **PASS** | Recomputed from the 962 raw cache entries and reconciled by full row contents and multiplicity, not just line counts. All values in `counts.json` matched (blank act type normalized to `unknown`). |
| Archived official PDF inventory | **PASS** | 963 English manifest entries and unique PDF URLs, 959 archived English PDFs, 51 Urdu PDFs, two Constitution PDFs. All archived files matched manifest paths, sizes, SHA-256 digests and the `%PDF-` signature. The four recorded 404s matched the fetch summary. |
| Coverage description | **FAIL** | The Central Excises and Salt Act file is a native-text, one-page **repeal notice**, not an image-only scan. The other `scanned_or_empty` entry is a real image-only scan. The other two zero-section, native-text cases have text-bearing Gazette covers/headers and image-based operative pages. |
| `CONTENTS` description | **FAIL** | 816/937 is exact label-set equality; 886/937 is full recall of listed labels, including 70 cases with extra parsed body labels. The CSV contains 962 data rows, including 25 files without extracted `CONTENTS` labels. |
| External classification and sampling artifacts | **PASS** | 2,553 classifications match all 2,553 unresolved fault rows; class and rule totals match the summary. All 190 classification sample rows are from that population with the stated allocation, unique IDs, and no verdicts. The classifications were not independently adjudicated in full. |
| Repealed citation ranking in README | **FAIL** | The list mixes canonical-title counts with exact citation spellings. Canonical counts are 82 rather than 81 for Companies Act, 1913; 32 rather than 30 for Securities and Exchange Ordinance, 1969; and 29 rather than 20 for Income Tax Ordinance, 1979. Banking Tribunals Ordinance, 1984 ties Trade Marks Act, 1940 at 10. |
| Precision samples and summary arithmetic | **PASS** | Both rounds’ CSV annotations matched their JSON verdicts. Round 2 independently recreated the exact seeded sample of 182 rows (including every one of the 22 internal faults), matching row order and unannotated, annotated and cache hashes. Both rounds’ precision arithmetic and Round 2’s strict alternative matched. |
| Precision claims in README | **FAIL** | Round 2 was newly drawn, not disjoint from Round 1: 33 rows match exactly on all eight citation data fields, and 38 match on source, site and target. No replay or adjudication artifact was available to verify the separate claim that all 63 baseline false positives were fixed and all 137 true positives retained. |
| Constitution structure and reference checks | **PASS** | All 521 ordered Lean `(ctx, label, omitted)` triples matched the structural JSON; zero duplicate keys. Independently checked the 175 position witnesses: no missing targets and exactly `body:267B → 152A` omitted. |
| All 22 shards and index | **PASS** | Lean index parts contain 400 + 400 + 162 codes in cache order. Across 22 shards, each of 962 instruments occurs once and has all four main theorems. All 3,848 ordered theorem fault lists, including concatenated lists, match independent recomputation: **0 mismatches**. |
| Shard theorem totals and lookup complexity in README | **FAIL** | There are 74 instrument-specific chunk helpers **plus** six generic private helper declarations per shard (132), making 206 helpers and **4,054 declarations** in all. `lookupAt` recurses along a linked `List` and is linear in the traversed position, not O(1). |
| Unsafe tokens, local build and direct checks | **PASS** | Comment/string-aware scan of 27 Lean files found no `sorry`, `admit`, `native_decide` or `axiom` tokens. Public library/index build exited 0; direct Constitution and six direct shard checks exited 0. |
| Actual `#print axioms` and archived build log | **PASS** | All 11 sampled main theorems printed `does not depend on any axioms`. The recorded log contains one library PASS and 22 unique shard PASS lines covering the exact shard set, with 0 FAIL lines. |
| Primary-source headline findings | **PASS** | All named missing, misprinted, or omitted targets checked against the archived official PDFs; the source and target evidence is listed below. The check confirms the printed texts, not that a saving or amendment reference is a legal error. |
| Primary-source page and context wording | **FAIL** | PECA ss. 22A–22C start on PDF p. 23, not p. 22. Countervailing Duties ends its numbered **body** at s. 40 on p. 35; schedules extend through p. 40. NUTECH prints `47. Statutes` on p. 22 and starts s. 28 on p. 23. The Banking Companies s. 70(6) example quotes words to replace or remove, rather than newly applying s. 47. |
| Branding assets and classifier self-test | **PASS** | All four SVGs parsed as XML. Re-rendered banner is exactly 1280×640 and byte-identical to the release PNG artifact. Classifier self-test passed 96/96, exit 0. |
| Provenance, license and layers | **PASS** | README distinguishes kernel proofs of the structural data from executable rules and empirical PDF checks. It disclaims official status and explains source and legal-force limitations. `LICENSE` limits MIT licensing to project code/documentation; the stated qualified Gazette exception tracks Copyright Ordinance s. 57(1)(q)(i), PDF p. 35. |
| Reproduction of the annotated precision CSV | **FAIL** | The documented `--sample-out results/precision-sample.csv` rewrites the checked-in annotated CSV with blank verdict and note fields. Generate an unannotated sample at a different path and document ID-based annotation/reconciliation if reproducing audit artifacts. |

### Recomputed numbers

- **Corpus:** 956 `native_text` (954 with sections), two `scanned_or_empty`, four `upstream_404`. Types: 656 Acts, 290 Ordinances, nine Orders, four Codes, one Rules compilation and two unknown. There are 39,354 sections (38,456 active and 898 omitted), 117,913 subdivisions, 9,157 definitions, and 19,644 reference rows (12,294 internal, 7,309 external, 41 definition). External references: 4,756 resolved, 2,553 unresolved, zero marked resolved to an absent index code.
- **Faults and additional checks:** 22 missing internal targets, 49 internal references to omitted targets, 2,553 unresolved external references, and zero definition-reference faults. There are 1,018 distinct repeated `(ctx, label)` keys within instruments (3,660 occurrences in excess of one per key). Of 1,019 checked cross-instrument citation rows with a structured target section, 16 target a missing and nine an omitted section. `CONTENTS`: 937 audited, 816 exact (87.09%), 886 with no missing listed labels, 99.5933% mean recall, and 28,308/28,575 = 99.0656% label-weighted recall.
- **Fetch:** All 445 English discovery-page URLs have corresponding archived HTML. Two additional listing-directory HTML files are the Urdu and National Assembly download pages. The English PDF directory contains 406,727,532 bytes, including the English Pakistan Code Constitution, which is excluded from the federal cache and also archived under `constitution/`. The Urdu and Constitution directories contain 386,052,123 and 2,596,274 PDF bytes respectively. The archived repeal index has 86 rows. The four upstream 404s are verified as archived fetch outcomes, not repeated live.
- **Constitution:** National Assembly PDF, 252 pp. (27th Amendment identified on PDF p. 3, 21 November 2025 on p. 5); Pakistan Code PDF, 176 pp. The formalization has 329 body articles (312 active, 17 omitted), 25 Fundamental Rights articles, and 12 `175A`–`175L` articles. The 521 section records include all seven schedule headers/placeholders, 184 active schedule entries, and one Objectives Resolution, beside the 329 body articles. There are 41 definitions and 175 internal reference rows.
- **Precision:** Round 1: 137/200 = 68.50% unweighted and 87.7195% weighted using its archived 20,162-row stratum counts. Round 2: 157/182 = 86.2637% unweighted and 96.1034% weighted on 19,603 recomputed internal/external rows. Strict: 154/182 = 84.6154% unweighted and 92.9807% weighted. Round 2 stratum populations and true positives/sample sizes: internal OK 12,223 and 40/40; missing internal 22 and 9/22; omitted reference 49 and 38/40; external resolved 4,756 and 38/40; external unresolved 2,553 and 32/40. Neither weighted estimate measures citation recall. The Round 1 raw cache was not present to replay its population or sample; the cross-model reviewer assignments are reported metadata.
- **Classification:** 1,284 `notInIndex`, 478 `repealedOrReplacedFederal`, 315 `provincialOrRegionalStatute`, 298 `constitutionRef`, 134 `subordinateOrGazette`, 25 `financeOrAppropriationAct`, 14 `unclassified`, five `internationalOrForeign` and zero `federalActByName`. Canonical leaders from the repeal detail labels: Companies Ordinance, 1984 (193); Companies Act, 1913 (82); Evidence Act, 1872 (38); Securities and Exchange Ordinance, 1969 (32); Income Tax Ordinance, 1979 (29); Insurance Act, 1938 (12); Merchant Shipping Act, 1923 and Patents and Designs Act, 1911 (11 each); Banking Tribunals Ordinance, 1984 and Trade Marks Act, 1940 (10 each).

| `results/` CSV | Data rows (header excluded) |
|---|---:|
| `extraction-audit.csv` | 962 |
| `contents-audit.csv` | 962 |
| `duplicates.csv` | 1,018 |
| `faults-internal.csv` | 22 |
| `faults-omitted.csv` | 49 |
| `faults-external.csv` | 2,553 |
| `faults-defRefs.csv` | 0 |
| `faults-cross-section.csv` | 25 |
| `external-classified.csv` | 2,553 |
| `external-sample.csv` | 190 |
| `precision-sample-run1.csv` | 200 |
| `precision-sample.csv` | 182 |

### Primary-source checks

Page numbers are 1-based PDF pages, not the printed Gazette page numbers. These are findings about the archived editions, not blanket legal conclusions.

| Claim tested against official PDFs | Result | Source evidence |
|---|---|---|
| PECA 2016 `ACT-XL-2016`, s. 43A | **PASS** | P. 35 prints `21A, 21B, 21C, 21D, 21E, 2lF` (lowercase `l`); the insertion note names Act XXXVII of 2023. No headings for ss. 21A–21F occur; ss. 21 and 22 are on p. 22, then 22A–22C on p. 23. The five numbered targets are in the kernel fault list; `2lF` is a separate source typo. |
| AML/CFT Authority Act `ACT-LIII-2023`, s. 20(1) | **PASS** | P. 10 cites s. 24; s. 23 is last on p. 11 of 11. |
| Countervailing Duties Act `ACT-XIII-2015`, s. 12(6) | **PASS** | P. 17 cites s. 42; numbered body ends at s. 40 on p. 35, with schedules continuing through p. 40. |
| Microfinance `ORD-LV-2001`, s. 13A(1)(a) | **PASS** | P. 10 cites s. 13(2), and the footnote confirms s. 13A replaced s. 13 under Finance Act 2006, s. 18. No separate s. 13 remains. |
| NUTECH `ACT-VI-2018`, s. 17(n) | **PASS** | P. 15 refers to ss. 27 and 28. Contents p. 2 and body p. 22 both print `47. Statutes`; s. 28 begins p. 23. This is a numbering error, not missing substantive text. |
| Police Act `ACT-V-1861`, s. 34A caption | **PASS** | P. 16 caption says s. 33; operative text says s. 33A, which exists in the body on p. 13. The Contents also prints `33` for the street-rules entry. |
| Zina Ordinance `ORD-VII-1979`, s. 5A → PPC | **PASS** | Citation to `468B` is on p. 4. PPC pp. 164–165 show ss. 467–469 with no s. 468B; pp. 165 and 171 show Forgery at s. 468 and Fornication at s. 496B. |
| CrPC `ACT-V-1898` and QSO `PO-X-1984` → PPC | **PASS** | CrPC pp. 80 and 100 cite both ss. 497 and 498, repealed on PPC p. 171; the executable report captures s. 498 (not both targets). CrPC s. 238 illustration (b), p. 112, and QSO Art. 121 illustration (c), p. 54, cite s. 325, printed as an omission on PPC p. 112. |
| Constitution, Arts. 267B and 230(2) | **PASS** | Art. 267B deliberately refers to the omission of Art. 152A (NA p. 192 / Pakistan Code p. 134); none of the 175 extracted references targets the four listed newly omitted articles. Art. 230(2) reads `Article 299` on Pakistan Code p. 116 and `Article 229` on NA p. 163. |
| State Bank Act `ACT-XXXIII-1956`, s. 17(4D) | **PASS** | P. 20 explicitly refers to omitted ss. 17A–17E in a transfer clause; p. 22 marks each as omitted. |
| Income Tax `ORD-XLIX-2001`, ss. 214E and 169(1)(b) | **PASS** | Pp. 461–462 cite and explain omission of s. 214D. P. 379 cites s. 152A, whose 2021 omission is corroborated on p. 345. |
| Railways `ACT-IX-1890` and Banking Companies `ORD-LVII-1962` | **PASS** | Railways s. 143(1) cites s. 34 on p. 40; p. 15 shows repeal of ss. 26–40. Banking Companies s. 70(6) quotes s. 47 on p. 86; p. 72 marks the provision omitted. Ss. 70(3)–(4) also cite s. 47 on pp. 85–86. |
| Other named PDF examples | **PASS** | Hindu Marriage Act `ACT-VII-2017` p. 8 prints `Pakistan Panel Code, 1860`; North-West Frontier Constabulary Act `ACT-XIII-1915` p. 11 prints `Code of Criminal Procedure, 1998 (V of 1898)`; Elephants’ Preservation Act `ACT-VI-1879` p. 1 prints `CONTETNS`. Elections Act `ACT-XXXIII-2017` p. 111, s. 241(b) expressly repeals the still-indexed Delimitation of Constituencies Act, 1974. |
| Repealed-title ranking | **FAIL** | The ranking is an aggregation of classification CSV rows, not an independent primary-source census of all citations. Canonical re-aggregation yields the corrected counts above. |

### Commands and verification limits

```sh
export PATH="$HOME/.elan/bin:$PATH"
lean --version
lake --version
lake build PkLaw PkLaw.Index
for shard in 01 06 09 04 15 22; do lake env lean "Gen/pk-acts-$shard.lean"; done
lake env lean PkLaw/Constitution.lean
lake env lean /tmp/pk-verify/AxConstitution.lean
lake env lean /tmp/pk-verify/Ax06.lean
lake env lean /tmp/pk-verify/Ax09.lean
python3 /tmp/pk-verify/recount.py
/usr/bin/python3 /tmp/pk-verify/inventory.py
python3 tools/classify_external.py --self-test
rsvg-convert -w 1280 -h 640 assets/banner.svg -o /tmp/pk-verify/banner.png
```

The direct checks ran sequentially on shards 01, 06 (Estacode), 09 (Income Tax), 04 (Companies), 15 (PPC) and 22, taking approximately 16, 19, 28, 21, 23 and 3 seconds respectively in this run. The public Lake build reused available artifacts; the direct Constitution check took 7.7 seconds and re-elaborated the source. The scratch axiom files used `set_option Elab.async false`: all three public Constitution theorems and all four main theorems each for Estacode (`instr_223`) and Income Tax (`instr_334`). This included unchunked theorems, Estacode’s four-chunk external theorem, and Income Tax’s six-chunk internal and omitted and five-chunk external theorems. The axiom check is a sample, not an exhaustive `#print axioms` run.

The scratch recount independently grouped section labels and omissions, tested membership in the parsed Lean index and local definition sets, compared multisets of CSV rows, and parsed the Lean expected lists separately. Primary-source checks used `/usr/bin/pdftotext -layout` and PyMuPDF on the hashed local files. No project generator, parser, or live fetch was run. Citation sample arithmetic is reproducible; it does not independently validate every adjudication, estimate precision outside the sampled strata, or prove that the PDFs were parsed faithfully. Timing and peak-RAM estimates in the reproduction guide were not independently benchmarked end-to-end.

**Initial documentation SHA-256:** `README.md` `ca067f107458e66e1e77c55c9460bb2c45d3eee1f175a3bad5397d61e5e19943`; `REPRODUCE.md` `ce4b041c8042d791dfb663b31805f9da0b5dd1db1df733e3ee786dfbc1db33b8`.
