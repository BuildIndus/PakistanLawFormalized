# Independent pre-release verification

## Phase 2 — Maximum-Granularity Structural & Reference Formalization

**Date:** 2026-12-09 UTC · **Verifier:** OpenAI ChatGPT (exact backend model identifier not exposed) · **Toolchain:** Lean 4.23.0 (`50aaf682e9b74ab92880292a25c68baa1cc81c87`), Lake `5.0.0-src+50aaf68`.

**Final Phase 2 verdict: PASS on the amended documentation and the checked release artifacts.** All twelve initial documentation findings were corrected and independently re-verified. The initial FAIL record and fingerprints remain below for traceability. PASS applies to the stated checks, not to exhaustive primary-source interpretation, unmeasured performance, or unsampled axiom dependencies.

### Re-verification of the amended documentation

The independent full recount and sampled core/Index/Constitution axiom output were byte-identical to the initial runs. The PDF archive inventory, warm public library build, 40 core/Index/Constitution axiom queries, and both Python self-tests were rerun successfully. The unchanged shard proof and PDF evidence below were used to check the revised claims. No generator or parser was rerun.

| Initial issue | Re-check | Evidence in the amended snapshot |
|---|---|---|
| 1. Core declarations | **PASS** | Explicit declarations are correctly scoped: Trees 77 and Basic 69, including 134 total `def`/`theorem` declarations, of which 67 are theorems. |
| 2. Words false-positive terminology | **PASS** | Both locations now state 31/33 adjudicated FPs across the seven counted classes, not 31 parser misses. |
| 3. Certificate execution boundary | **PASS** | The Python pre-screen implementing the Words designation tests covers 673 candidates: 286 executable suspect flags and one no-text case are distinguished from the 386 Lean absence proofs. |
| 4. Axiom claim | **PASS** | The absence of `axiom` declarations is distinct from the zero dependencies reported by sampled `#print axioms` queries. |
| 5. Art. 272 locator | **PASS** | The standalone paragraph is now `272(a)`, matching NA p. 201 and PC p. 140. |
| 6. Railways target range | **PASS** | S. 3 now ends at `(w)` (pp. 8–10); s. 148(1)'s four numbered targets are still absent. |
| 7. CrPC capture scope | **PASS** | The PDF and modeled faults are now distinguished at ss. 156 and 199, and the two s. 497 hits at s. 235 are identified. The 411A description correctly gives both printed source subsections and one captured row. |
| 8. Estacode 1962 attribution | **PASS** | Four rules and the 1966 Act XII preamble are identified; vintage and constitutional context are distinguished from explicitly dated footnotes at some sites. |
| 9. Supreme Court Review Act citation count | **PASS** | Two captured section citations plus the separate printed preamble citation match archive p. 2 and the checked section rows. |
| 10. Income Tax Ordinance wording | **PASS** | The amended text quotes `clauses (a), (13) and (c)` from p. 285. |
| 11. Index, status, and legal-force scope | **PASS** | The opening now distinguishes representation in Lean from extraction where official PDF text is available; resolution is scoped to active-index entries. Federal subdivision counts match the independent recount, and printed structural findings are distinguished from legal defects. |
| 12. Reproduction boundary | **PASS** | The guide separates a live crawl from snapshot replay, names the two Constitution PDF basenames and manifest digests, preserves frozen audit artifacts, and distinguishes substantive outputs from the wall-clock `generated_at` and build log. Timing and RAM are expressly environment-specific, not performance guarantees independently measured here. |

**Amended Phase 2 documentation SHA-256:** `README.md` `cb8c020cebcb243242331f58fd6ca47cb236f51a37373efd99b0f65021b2af18`; `REPRODUCE.md` `a9d1b4a1bcee2ec36e9d39041599a6b41587df7d740e6796238469a2507336c8`.

### Initial Phase 2 verification record

**Initial verdict: FAIL for the initial documentation snapshot.** The independent corpus, generated Lean reconciliation, direct builds, sampled axiom audit, and recorded precision arithmetic passed. The initial README had factual wording and scope errors, and the initial reproduction guide did not distinguish a fresh crawl from an exact snapshot replay. The FAIL entries below are historical and do not invalidate the checked kernel outputs.

#### Initial verification checklist

| Check | Result | Independent evidence |
|---|---|---|
| Archived source inventory and cache membership | **PASS** | 963 distinct English manifest PDF URLs; 959 PDFs on disk (406,727,532 bytes) and four archived HTTP 404 outcomes. The 962 federal cache PDFs/placeholder records reconcile by URL, path and digest, excluding just the English Pakistan Code Constitution, which is formalized separately. All 959 English, 51 Urdu (386,052,123 bytes), and two Constitution files (2,596,274 bytes) match the manifests by exact byte size, SHA-256 and `%PDF-` signature; total 795,375,929 PDF bytes across folders. Repeal index: 86 rows. Listing archive: 445 English discovery pages plus Urdu and NA listing pages. |
| Full federal recount, `counts.json`, and structural/fault CSVs | **PASS** | Recomputed counts, complete CSV row tuples and multiplicities, and `CONTENTS` label-set and recall metrics from the 962 cache records, not from cache summaries or generator outputs. Zero numerical or row-content discrepancies after normalizing ordering of displayed label sets. |
| External classification and sample | **PASS** | 2,569 classified rows reconcile with every independently recomputed external fault, including exact raw citation and context; class, rule, unclassified-text and sample-allocation totals agree with the JSON. All 190 sampled rows belong to this population, have unique IDs and are unadjudicated. Canonical repeal-title totals agree with the README. This is aggregation and row reconciliation, not an independent legal adjudication of the taxonomy. |
| Amendment-origin provenance | **PASS** | All 473 origin rows match the recomputed fault census by source file, source, site, target and kind; trace coverage, evidence-method/action counts and top-ten ranking reconcile. This does not independently adjudicate every origin attribution against the official gazette. |
| Constitution structure and internal fault lists | **PASS** | All 529 section records and 1,426 subdivision/status records, 41 definitions, and 381 citation rows reconcile with the Lean payload. Independently recomputed eight internal faults match both JSON and Lean lists, including the two distinct Art. 271 occurrences. Body, schedule, rights, subdivision and reference counts are below. |
| All act, cross and certificate shards; Index and build log | **PASS** | All 962 instruments appear exactly once; full ordered data and all nine ordered main fault lists per instrument match the independent cache reconstruction. All 1,750 cross citation inputs and their ordered main fault lists match; zero mismatches. The 386 proved certificate IDs and Lean quotes agree with the certificate CSV and independent designation-pattern checks. Index code order matches cache order. The log has exactly one library PASS, 47 distinct shard PASS lines matching the on-disk paths, and zero FAIL lines (recorded elapsed: 807 s). |
| Lean scanner, build and direct checks | **PASS** | A nested-comment-, line-comment-, and string-aware scanner found no `sorry`, `admit`, `native_decide`, or `axiom` tokens in the 54 Lean files in scope. `lake build PkLaw PkLaw.Index PkLaw.Words` (warm cache) and all six requested direct checks exited 0. No independent all-shard re-build or controlled peak-memory measurement was made. |
| Actual axiom dependency checks | **PASS** | All 52 `#print axioms` calls under `set_option Elab.async false` said “does not depend on any axioms”: nine public Basic bridges/helpers, twelve Trees theorems, five Words bridges/helpers, both Index theorems, all twelve Constitution theorems, and twelve explicitly named shard theorems including chunked proofs. No claim about dependencies of unsampled theorems. |
| Primary-source findings | **FAIL** | The cited missing/omitted targets and PECA's six kernel faults were confirmed from the archived PDFs. The source designation `272(1)(a)` and the `(z)` endpoint in Railways s. 3 are wrong; the scope of the CrPC→PPC examples and the Estacode explanation also needs correction. See PDF evidence below. |
| Python self-tests | **PASS** | `python3 -B tools/classify_external.py --self-test`: 96/96, exit 0. `python3 -B tools/trace_origins.py --self-test`: seven groups, exit 0. The generator self-test was not rerun; it exercises generation, which was outside this independent audit. |
| Phase-2 precision artifacts and earlier arithmetic | **PASS** | 311/311 matching CSV-to-verdict records, exact deterministic replay of the blank sample, 9/9 stratum population/TP/FP totals, both weighted readings, 40/40 joins to Words certificate statuses, and the complete 13-row federal-to-Constitution fault census. Archived Rounds 1 and 2 annotated rows and weighted arithmetic also reconcile; the old populations are archived claims, not re-parsed here. |
| README numeric wording and proof/empirical scope | **FAIL** | Incorrect combined “62 declarations” and “31/33 parser misses” claims; certificate execution and axiom evidence are overstated; several primary-source descriptions need correction. Headline corpus/theorem counts and weighted precision figures otherwise agree with the audited artifacts. |
| REPRODUCE exact replay guidance | **FAIL** | Documented CLI options match the tools, and the unannotated sample path and digest guard are sound. A fresh crawl of mutable sites cannot guarantee these archived inputs, and the Constitution script hardcodes the two snapshot PDF basenames. The guide does not explain this precondition for exact replay or the difference between regenerated artifacts and checked-in human/agent annotations. Wall-time/RAM figures are not independently verified performance guarantees. |

### Recomputed totals

- **Federal instruments:** 962 = 656 Acts + 290 Ordinances + 9 Orders + 4 Codes + 1 Rules compilation + 2 unknowns. Extraction: 956 native text (954 with recovered sections), 2 scanned-or-empty and 4 upstream HTTP 404 placeholders. The eight sectionless instruments are `ACT-I-1944`, `ORD-IV-2026`, `PK-1892-GOVERNMENT-MANAGEMENT-OF-PRIVATE-ESTATES-ACT-1892`, `ORD-III-1999`, `ORD-V-1942`, `ORD-IX-2025`, `PK-1887-SUITS-VALUATION-ACT-1887`, and `ORD-X-2025`. The two archive buckets with four existing but sectionless PDFs were previously inspected in Phase 1.
- **Federal structure and references:** 38,747 sections = 37,595 in force + 821 omitted + 331 repealed (1,152 non-live); 132,521 subdivisions = 131,439 in force + 1,082 omitted + zero marked repealed; 9,161 definitions. 29,775 reference rows = 21,956 internal (9,655 plain, 2,702 explicit section+subdivision, 9,599 bare subdivision) + 7,598 external (5,029 resolved to index entries, including 1,570 with pinpoints; 2,569 unresolved; no erroneous resolved flag against the index) + 180 federal-to-Constitution + 41 definition references.
- **Federal kernel results:** 13 missing sections, 48 non-live sections, 311 missing subdivisions and 18 non-live subdivisions; 2,569 external and zero definition faults. 858 repeated keys produce 3,081 excess occurrences; zero duplicate numbered subdivision paths; 301 bounded body-section gaps. Federal-to-federal faults: 17 missing sections, 28 non-live sections, 25 missing subdivisions, zero non-live subdivisions (70). Federal-to-Constitution: zero missing Articles, seven non-live Articles, six missing subdivisions and zero non-live subdivisions (13).
- **`CONTENTS`:** 962 data rows: 938 with an extracted label set and 24 without. Exact equality is 827/938 = 88.1663%; complete listed-label recall is 897/938 = 95.6290%, including 70 cases with extra parsed body labels. Mean per-instrument recall is 99.722589%; weighted recall is 28,540/28,619 = 99.72396%. These are checks against extracted contents, not citation recall.
- **Constitution:** 529 sections (502 in force, 23 omitted, four repealed); 329 body Articles (312 in force, 15 omitted, two repealed), including 25 Fundamental Rights Articles and the 12 `175A`–`175L` Federal Constitutional Court Articles. Seven schedule headers/placeholders (five live, two omitted), 192 schedule entries and one Objectives Resolution. 1,426 subdivisions (1,377 in force, 47 omitted, two repealed), including 42 definition subdivisions, one omitted, and 41 definitions. 381 references = 120 Article-only + 72 pinpoint + 189 bare. Eight internal faults = zero missing articles + one omitted article + three missing subdivisions + four omitted subdivisions. Zero duplicate body/schedule keys, duplicate numbered subdivisions, or defref faults.
- **Declarations:** 35 act shards = 9,815 (`8,658` main + `807` chunk + `350` private helpers); eight cross shards = 1,048 (1,008 non-private + 40 private helpers); four certificate shards = 386; Constitution = 12 (seven structural/reference and five Words); Index = two. Total **11,263**. The balanced-tree height equality checked by Lean is 10; the index contains exactly the 962 federal codes.
- **Certificate audit:** 673 candidates (13 internal missing sections + 311 internal missing subdivisions + 17 cross missing sections + 31 cross missing subdivisions + 301 body gaps); 128 `kernel_proved_absent`, 258 `kernel_proved_absent_in_window`, 286 `text_contains_desig_parser_suspect`, and one `no_text` (`ACT-VII-1870`, source `sch2:11`, target section `35`). The certificate tests concern the specified designation in the quoted text, not absence in the full law or the correctness of quote selection.
- **External classifications:** `notInIndex` 1,245 (48.5%), `repealedOrReplacedFederal` 518 (20.2%), `provincialOrRegionalStatute` 327 (12.7%), `constitutionRef` 300 (11.7%), `subordinateOrGazette` 133 (5.2%), `financeOrAppropriationAct` 25 (1.0%), `unclassified` 16 (0.6%), `internationalOrForeign` five (0.2%), `federalActByName` zero. Canonical leaders: Companies Ordinance 1984 **210**; Companies Act 1913 **82**; Evidence Act 1872 **42**; Income Tax Ordinance 1979 **34**; Securities and Exchange Ordinance 1969 **32**; Patents and Designs Act 1911 **24**; Merchant Shipping Act 1923 **13**; Insurance Act 1938 **12**; Trade Marks Act 1940 **11**; Banking Tribunals Ordinance 1984 **10**.
- **Origins:** 66/473 (13.95%) traced and 407/473 (86.05%) untraced. Exact-method buckets: 17 inline headings, 19 explicit footnote labels, 30 same-page superscript anchors. Actions: 32 inserted, 10 omitted, 8 repealed, 16 substituted. Leaders: Indian Mines Amdt. Act 1936 (10), Offence of Zina Ordinance 1979 (7), Act XXXVII of 2023 (6), Finance Act 2018 (5), Act XXXI of 2024 (4) and Finance Act 2021 (4).

| `results/` CSV (data rows, header excluded) | Rows | `results/` CSV (data rows, header excluded) | Rows |
|---|---:|---|---:|
| `certificates-audit.csv` | 673 | `contents-audit.csv` | 962 |
| `duplicate-subs.csv` | 0 | `duplicates.csv` | 858 |
| `external-classified.csv` | 2,569 | `external-sample.csv` | 190 |
| `extraction-audit.csv` | 962 | `fault-origins.csv` | 473 |
| `faults-cross-section.csv` | 83 | `faults-defRefs.csv` | 0 |
| `faults-external.csv` | 2,569 | `faults-internal.csv` | 13 |
| `faults-omitted.csv` | 48 | `faults-subdivisions.csv` | 329 |
| `precision-sample-run1.csv` | 200 | `precision-sample-run2.csv` | 182 |
| `precision-sample.csv` | 311 | `section-gaps.csv` | 301 |

### Precision audit

| Stratum | Independently reconstructed population | TP / sample | Row precision |
|---|---:|---:|---:|
| `internal_ok` | 9,600 | 39/40 | 97.5% |
| `internal_fault` | 13 | 9/13 | 69.23% |
| `omitted_ref` | 48 | 40/40 | 100%; strict 38/40 |
| `sub_ok` | 11,966 | 39/40 | 97.5% |
| `sub_fault` | 311 | 5/40 | 12.5%; strict 4/40 |
| `sub_omitted` | 18 | 18/18 | 100% |
| `const_ref` | 180 | 40/40 | 100% |
| `external_resolved` | 5,029 | 38/40 | 95% |
| `external_unresolved` | 2,569 | 37/40 | 92.5% |

The population is 29,734 extracted citation rows; 41 definition-reference rows are excluded. Equal allocation: 265/311 = 85.209%, strict 262/311 = 84.244%. Applying each stratum rate to its population yields **95.764445%** (`142373/148670`); strict, overriding `PK-REF-0071`, `PK-REF-0083`, `PK-REF-0143`, gives **95.730225%** (`1138577/1189360`). Both meet the 95% weighted bar; neither unweighted figure does. This is precision on sampled extracted rows, not PDF citation recall. Reviewer families are archived metadata, not independently established identities.

All 40 sampled `sub_fault` rows join unambiguously by source/site/target/path to the certificate audit: `kernel_proved_absent` 3 TP / 4 FP; `text_contains_desig_parser_suspect` 2 TP / 31 FP. The 31 false positives include 13 `parser_miss`, six `wrong_target`, five `implicit_sub1`, three `extraction_error`, two `relative_ref`, one `wrong_site_schedule` and one `glyph_l_vs_1`. Among the four certified-absent FPs, three are `wrong_target` and one `glyph_l_vs_1`. The federal-to-Constitution census matches the 13 emitted rows, including multiplicities, and has eight true printed links to non-live provisions and five wrong-constitution rows. Historical recalculations: Run 1 137/200 and 87.719472%; Run 2 157/182 and 96.103403%.

### Primary-source PDF spot-checks

Page numbers are 1-based PDF pages, not printed page numbers. Quotes below describe the archived editions and do not establish legal force or a legislative drafting error in every case.

| Claim tested | Result | Direct PDF evidence |
|---|---|---|
| Constitution Art. 183(1) → omitted 183(3) | **PASS** | NA p. 126 and PC p. 90 both have “subject to clause (3)”; NA attributes the omission to the 27th Amendment (s. 28), PC groups the changes under ss. 28–30. |
| Constitution Art. 203H(2) → nonexistent 203B(1) | **PASS** | NA pp. 145 / 137 and PC pp. 102 / 97 give the cited wording and the definitions target. Target has `(a)`, `(b)`, `(bb)`, `(c)`, and an elided `(d)`, but no clause (1). The date of the older source citation is historical context, not inferred conclusively from these two consolidated PDFs alone. |
| Constitution Art. 271 → nonexistent Art. 51(2A), twice | **PASS** | Both citations NA p. 200 / PC p. 139, with no clause (2A) in target Art. 51 (NA pp. 48–49 / PC pp. 33–34). A historical note for **Art. 271** mentioning its own temporary clause (2A) is not the referenced target. |
| Constitution Arts. 59(3A) and 272 → omitted Art. 59 paragraphs | **FAIL** (source locator) | NA p. 55 / PC p. 38 contain both explicit omission references; 25th-Amendment omission markers/notes are at NA pp. 53–54 / PC pp. 37–38. NA p. 201 / PC p. 140 contain the third reference in Art. **272(a)**, not `272(1)(a)`. The three fault rows are genuine printed references. |
| Constitution Arts. 267B and 230(2) | **PASS** | NA p. 192 / PC p. 134 refer to the omission of Art. 152A in the saving provision. PC p. 116 prints Art. `299`, NA p. 163 prints `229`. |
| Supreme Court Practice & Procedure Act 2023 s. 2A → 191A | **PASS** | `ACT-XVII-2023` p. 2 has three citations to clause (3) and one to clause (4); omission by 27th Amendment s. 37 at NA p. 128 / PC p. 91. |
| Supreme Court Review Act 2023 ss. 2, 5 → 184 | **PASS** | `ACT-XXIII-2023` p. 2 has both checked section citations and a separate preamble occurrence. Art. 184 omission (27th Amendment s. 29): NA p. 126 / PC p. 90. The judgment invalidating the Act is not established by these archived statutory PDFs. |
| General Clauses Act 1897 s. 3(46) → 247 | **PASS** | `ACT-X-1897` p. 12 specifies Article 247 “of the Constitution of 1973”; omission NA p. 179 / PC p. 126. |
| President to Hold Another Office Act 2004 s. 2 → 41(7)(b) proviso | **PASS** | `ACT-VII-2004` p. 2 prints the proviso citation. NA pp. 43–44 / PC p. 30 show clauses (7)–(9) omitted by the 18th Amendment. |
| Five Estacode wrong-constitution citations | **FAIL** (description) | Estacode pp. 93, 541, 740, 797, 919 confirm five printed pre-1973 citations to Arts. 178, 179 and 131. The last source is the **1966 Act XII preamble**, not a rule. Some sites have explicit 1962 Constitution footnotes (e.g. pp. 93 and 740); the era and text support the attribution at the other sites, not five direct footnote confirmations. |
| State Bank Act s. 38 → 36(6)–(8) | **PASS** | `ACT-XXXIII-1956` p. 30 names all three; substituted s. 36 on pp. 28–29 ends at (3) before s. 37. |
| CrPC ss. 528(4) → 192(2), 411A → 423(2) | **PASS** | `ACT-V-1898` p. 180 prints the first citation, p. 96 shows unnumbered substituted s. 192; ss. 411A(1) and (2) on pp. 149–150 both print the second citation, p. 153 marks target as omitted. There is one modeled 411A→423(2) row, not a count of both print occurrences. |
| Income Tax Ordinance ss. 130(4), 159(6) | **PASS** | `ORD-XLIX-2001` p. 285 reads “clauses (a), (13) and (c)” (rather than literal singular “clause (13)”), and same-page s. 130(3) uses (a)–(e). P. 364 s. 159(6) expressly saves under omitted (3), (4), (5); footnote 4 describes “sub-section (4)” but quotes “(5) The Board shall place …”. |
| NADRA Ordinance s. 2(k) → 14(1) | **PASS** | `ORD-VIII-2000` p. 6 cites sub-section (1) of s. 14; p. 15 prints one unnumbered paragraph at s. 14. |
| Legal Practitioners Act s. 35(1)(a) → 23(a) | **PASS** | `ACT-XXXV-1973` p. 24 prints the citation; p. 20 has substituted s. 23 without any clauses. |
| Small Claims Ordinance s. 6(v) → clause (4) | **PASS** | `ORD-XXVI-2002` p. 4 prints “clause (4)”; its s. 6 lists (i)–(vi), with (iv) the immediate preceding clause. |
| Railways Act s. 148(1) → s. 3(4)–(7) | **FAIL** (target range description) | `ACT-IX-1890` p. 41 prints the three clauses (5), (6), (7) and later bare (4) of s. 3. Substituted s. 3 pp. 8–10 ends at **(w)**, not `(z)`. None of the four numbered clauses exists. |
| Pakistan Penal Code s. 376(1A) → omitted s. 376(2) | **PASS** | `ACT-XLV-1860` p. 134 prints the reference and a star elision for (2), with a footnote “Omitted. by Act LVI of 2021, s.4.” |
| PECA s. 43A → ss. 21A–21E and `2lF` | **PASS** | `ACT-XL-2016` p. 35 prints `21A, 21B, 21C, 21D, 21E, 2lF`; p. 22 has 21 and 22, p. 23 continues 22A–22C. Six ordered kernel missing-section tuples, with the glyph normalized to `21F`; the PDF is not claimed to print a literal `21F`. |
| CrPC ss. 156, 199 → PPC 497 and 498 | **FAIL** (kernel-report scope) | CrPC pp. 80 and 100 print both targets; PPC p. 171 confirms repeal. For these two sites the current cross-statute theorem/CSV reports **only s. 498**; s. 497 is captured at a different site, CrPC s. 235 (two rows). Read the four printed occurrences separately from the two modeled rows. |

### Initial discrepancies and release boundary

1. Replace the ambiguous combined “62 zero-axiom core library declarations” claim. In `Basic.lean`, 38 `def` + 24 `theorem` = 62, plus six structures and one inductive; `Trees.lean` adds 29 `def`, 43 `theorem`, five inductives. That is 146 explicit declarations combined across these kinds (134 definitions/theorems, 67 theorems), including private declarations. Use an explicitly scoped count or omit it.
2. Apply the primary-source corrections in the FAIL rows above. Prefer “eight confirmed structural findings” to implying all are drafting errors; in particular Art. 59(3A) and 267B are deliberate references to omissions. Clarify that Art. 184 occurred twice **in captured sections**, not twice in the whole Review Act PDF.
3. Change both README descriptions of Words filtering from “31/33 parser misses” to “31/33 adjudicated false positives”; see the class breakdown. Separate 386 successfully proved certificate outcomes from the executable 286 suspect flags and the one no-text result. Avoid “Lean [checks] every … or flags”, and describe “zero axioms” as no new axiom declarations plus actual zero axioms for the sampled proofs. A pattern absence in a chosen quote is not proof of source completeness or citation correctness.
4. Replace “resolved to active federal statutes” where it could suggest legal-force adjudication with “resolved to active-index entries”; the tally includes placeholders and instruments listed without authoritative present-force status. Likewise, the scope is all indexed candidates **represented**, not successful PDF conversion for the eight entries without body sections.
5. Explain in REPRODUCE that a live crawl is best effort. Exact replay requires the archived bytes/input manifests, the expected Constitution basenames (or explicit configuration if added), and preservation of annotated artifacts. The current and independently reconstructed blank sample hashes agree, so the positional-ID guard is correct for this snapshot. Archived time (807 s for two jobs) is a concrete run; tooling, timing and peak memory outside that run depend on environment. This audit did not benchmark a fresh crawl, parser regeneration, a cold all-shard build or peak memory.

### Commands and initial Phase 2 fingerprints

Independent scripts were written under `/tmp/p2-verify/` (`inventory.py`, `recount.py`, `audit_results.py`); no use of `tools/generate.py` or `tools/parse_corpus.py` to regenerate outputs. The raw citation strata were recomputed from target/status joins and replayed with the published sampler seed; Lean fault equalities were read from literal or append-of-chunk expected lists. Official PDF evidence was inspected with `pdftotext -layout`.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build PkLaw PkLaw.Index PkLaw.Words
lake env lean PkLaw/Constitution.lean
lake env lean Gen/pk-acts-01.lean
lake env lean Gen/pk-acts-14.lean       # Income Tax Ordinance 2001, instr_334
lake env lean Gen/pk-acts-11.lean       # Estacode, instr_223
lake env lean Gen/pk-cross-03.lean      # includes CONST-1973, target_0
lake env lean Gen/pk-certificates-01.lean
```

Axiom checks used the public Basic theorems (including the six `*_sound` bridges), `StrTree.contains_iff_mem_toList`, `KeyCheck.nodup_of_build` and related Trees results, `mem_findDuplicates_iff`, `printsSecDesig_false_imp_absent`, `printsSubDesig_false_imp_absent` and the other public Words results, both Index theorems and every Constitution theorem. The shard checks used `instr_1_missing_sec`, `instr_1_external`, `instr_334_missing_sec`, `instr_334_missing_sec_0`, `instr_334_missing_sub`, `instr_334_missing_sub_0`, all four `target_0_{missing,omitted}_{sec,sub}` and `cert_2` / `cert_10`.

| Audited input/artifact | SHA-256 |
|---|---|
| `README.md` | `cbf89a58f9a7ca81465070f9698ff05dd528293d8510c97b9c858118af9e37c5` |
| `REPRODUCE.md` | `000ad8694d3df2798ede60392e2d9b84ae0606b9929b2c8c78c8c057432dbbd1` |
| `src-data/manifest.json` | `77f269a697717aeb31f41327adbdc5ff6552d625ae4c299a10d4e8679b48fd61` |
| `src-data/parse-cache.json` | `9d311bbf274799b8067605ce766d86ba0e5a93b59a672f9ce5df4ca2c51145f1` |
| Constitution PDF, National Assembly (252 pp.) | `1a6740ea1af759b4baa5ddf50ef9a242475876eaa5e996f765dff8f0ecd170f1` |
| Constitution PDF, Pakistan Code (176 pp.) | `bd0caf96b8ea2b257e7dd5d70684fba71b70e41e7c64720314d9ba619b4009e9` |
| `results/constitution-sections.json` | `c500e0d783c5c320c29140b5b0d1be7c900710e9486161bcefaadd7a16ceefe7` |
| `results/counts.json` | `1e26b5de860c71f45b41d951c13261be03877b40ceb7d28fdf35243b2ca4aa96` |
| `results/build-log.txt` | `3d8f903d61bdf88751d1ada05ab4fc1a4bc2a80f76a60706a05b255af666fe1d` |
| `results/precision-summary.json` | `6a86e920dff206813944380370f1f6736c10d375908fceb5363f619aeb74f3d4` |
| Phase 2 precision sample, independently replayed before annotation | `e43b109f137938d7c1e30afe745d3cd598c472668bd48403d39610fa6c243d07` |
| `results/precision-sample.csv` (annotated) | `d1550a597b6cfbdedc0ffb0a8b1857c9fb3c2cc02e9c3e55e72f97dc2973a574` |

---

## Phase 1 — historical audit and re-verification

**Date:** 2026-12-09 UTC · **Verifier:** Tilda / OpenAI ChatGPT (exact backend model identifier not exposed) · **Toolchain:** Lean 4.23.0 (`50aaf682e9b74ab92880292a25c68baa1cc81c87`), Lake `5.0.0-src+50aaf68`.

**Phase 1 final verdict: PASS — the eight documentation and reproduction findings were corrected and re-verified.** The initial FAIL record and both Phase 1 document snapshots are preserved below. PASS applies to the Phase 1 release artifacts and stated verification scope; it is not an exhaustive validation of PDF extraction, statutory interpretation, citation adjudication, or every theorem's axiom dependencies.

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
