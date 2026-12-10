# Independent pre-release verification

## Phase 5 — Deep Formalization, Extraction Precision & 100% Lean-Environment Axiom Certification

Building directly on the Phase 4 hardening pass and cross-family re-review, Phase 5 addressed the highest-leverage residual extraction defects, strengthened `Godel/`'s semantic fidelity and search proofs, upgraded `tools/build-all.sh` to run exhaustive Lean-environment (`MetaM` `env.constants.map₂` `Lean.collectAxioms`) verification across every elaborated local theorem in every shard, ran a fresh **Round 5 cross-family raw-PDF precision audit**, and underwent **four** independent post-Phase-5 read-only reviews across **both model families** (3 OpenAI GPT `meticulous` reviews + 1 Anthropic Claude `sagacious` review, with the final Anthropic Claude pass reporting **0 High findings** and independently re-checking all 46/46 shards = `21,319` axiom-free theorems, 60/60 byte-for-byte generated files, and 24/24 SHA-256 digests). All confirmed code, schema, and documentation findings across all four reviews were fixed and re-verified below:
- **Passes 1–2 (OpenAI GPT):** `build-all.sh` Lean-env `Lean.collectAxioms` over every elaborated local theorem (public, private, attributed, and `decide +kernel` auxiliaries); `constitution.py` + `verify_godel_quotes.py` fail-closed `sidecar_sha256` & `source_sha256` pinning and `]` lookbehind in Roman/alpha subdivision slicing; `parse_corpus.py` CPC Order parenthesized sub-rule subordination and pre-early-return `image_only_pages` counting; `trace_origins.py` fail-closed `--constitution-json` and `target_ctx` filtering/gating; `precision-summary.json` sample composition & `ci_recipe` disclosures; and README/REPRODUCE wording fixes.
- **Pass 3 (OpenAI GPT):** `fetch_pakistancode.py` persists expected `(pdf_file, sha256, size_bytes)` across repeated offline retries/checkpoints, fails loudly on `is_valid_pdf=True` without `sha256`/`size_bytes`, and honors `--refresh-pages` by re-fetching detail HTML while reusing verified local PDFs; `verify_godel_quotes.py` fixes depth-1 Roman subdivision classification (rejecting `175A.2.vii.prov` attributed to `2/ii` or `2/i`) and reports the exact `83` path-bearing + `3` article-level split; `parse_corpus.py` and `constitution.py` fail closed on missing expected PDFs, missing manifest digests, or empty Constitution manifests; `build-all.sh` fails closed on missing `results/counts.json`, empty/zero-theorem shards (`ENV_AXIOM_FREE > 0`), and shard/statute/cross-ref/certificate coverage mismatches; `generate.py` validates parse-cache schema and `summary.parsed_statutes` before deleting old `Gen/` shards; and `precision-summary.json` / `README.md` / `VERIFICATION.md` disclose both the pre-CPC-fix untouched Round 5 draw (`97.41%`) and the post-CPC-fix development-sample estimate (`97.84%`, `+0.43 pp` from `PK-REF-0234`).
- **Pass 4 (Anthropic Claude — 0 High findings; 4 Medium + 6 Low items fixed):** `fetch_pakistancode.py` extends prior-digest pinning across retries to `constitutions()` and `urdu()` (swapped Constitution PDFs rejected across repeated offline retries); `parse_corpus.py` checks `'404'` only against the error message field (not `pdf_url`), requires a separate `--out` with `--limit`, and checks annotated `--sample-out` before writing `parse-cache.json`; `generate.py` defaults `--texts` to `src-data/section-texts.json` and refuses to drop certificates in production `ROOT` without explicit `--allow-no-texts`; `build-all.sh` rejects `debug.skipKernelTC`, `unsafe`, and `implemented_by` in its comment/string-stripped scan; `trace_origins.py` forwards `target_ctx` and `ref_kind` from CSV rows; `classify_external.py` fails closed when `--repealed` is missing (unless `--allow-missing-repealed`); `export_godel.py` populates `minorityPMWithNoConf` in `results/godel-routes.json`; and `README.md` clarifies the `results/counts.json`-relative coverage gate, Constitution `2 absence + 3 omission-marker` certificates, tied *Removal from Service (Special Powers) Ordinance, 2000* (10), and Round 5 carry-forward provenance.

### Phase 5 verification checklist

| Check | Result | Evidence |
|---|---|---|
| Full `PkLaw` + 46 generated shards kernel build + **100% Lean-env `Lean.collectAxioms`** (`sh tools/build-all.sh 2`) | **PASS** | `lake build PkLaw PkLaw.Index PkLaw.Words` + **46/46** `Gen/*.lean` shards passed (`elapsed=894s`, `0` FAIL) with **`env_axiom_free_theorems=21319`** (`100%` of all elaborated local theorem constants — public, private, attributed, and `decide +kernel` auxiliaries — across all 46 `Gen/*.lean` shards verified axiom-free via `MetaM` `env.constants.map₂` `Lean.collectAxioms` in `results/build-log.txt`, and independently re-checked 46/46 = `21,319` by Anthropic Claude). All 60 generated files (`PkLaw/Index.lean`, 46 `Gen/*.lean` shards, and structural CSVs/JSONs) were independently regenerated to scratch by both OpenAI GPT and Anthropic Claude and confirmed byte-identical (`60/60`, 0 mismatches). Note: `results/build-log.txt` records the full 46-shard build prior to Pass 3–4 shell-gate additions; the strengthened `build-all.sh` coverage (`PASS coverage statutes=962/962 shards=46/46 cross_refs=1834/1834 certs=350/350`), `ENV_AXIOM_FREE > 0`, missing-`counts.json`, and `debug.skipKernelTC`/`unsafe`/`implemented_by` gates were verified directly on the byte-identical production tree and via `tools/generate.py --self-test`. |
| Full `Godel` library build (`lake build Godel`) | **PASS** | 14/14 Lake jobs passed with 0 warnings across all 7 `Godel.*` modules. |
| Exhaustive `Lean.collectAxioms` across all 6 `PkLaw.*` & 7 `Godel.*` modules | **PASS (hand-written); disclosed (compiler-generated)** | All 6 `PkLaw.*` modules (`Trees`, `Words`, `Basic`, `Rules`, `Index`, `Constitution`): **914** module-owned declarations, **0** hand-written theorem axiom violations (`35` compiler-generated `injEq`/`Repr` declarations depend only on `propext`). All 7 `Godel.*` modules: **1,474** module-owned declarations (**164** explicit hand-written source theorems), **0** hand-written theorem axiom violations (`27` compiler-generated declarations depend only on `propext`, unchanged from Phases 3–4). |
| `Godel/` semantic & proof upgrades (`bfsWitness_shortest`, split provincial consents, Art. 95(2) vote clearing) | **PASS** | Proved **`Godel.bfsWitness_shortest`** in the Lean kernel with **0 axioms** (every BFS witness is now kernel-proved both sound and minimum-length); split `provConsent` into **`provEmergencyResolution`** (Art. 232(1)) and **`provBorderTwoThirds`** (Art. 239(4)) and proved **`provincial_consents_orthogonal`** (0 axioms); added **`Action.voteNoConfDefeated95`** (20 action families / 38 instantiated actions) and proved **`noConf_notice_blocks_dissolution_without_majority`** (for `minorityPMWithNoConf`) alongside **`noConf_defeated_then_dissolve`** (for majority PM `oppositionAfterNotice`), all 0 axioms. `tools/export_godel.py` re-exported 432 cells (218 reachable, all BFS witnesses Lean-replayed); `tools/verify_godel_quotes.py` verified **86/86** live anchors (**83** sibling-bounded subdivision-checked + **3** article-level: `2A`, `52`, `238`), unique IDs, fail-closed NA PDF SHA-256 + `sidecar_sha256`/`source_sha256` digest pinning, and depth-1 Roman subdivision slicing (verified rejecting `175A.2.vii.prov → 2/ii` and `2/i`). |
| Extraction, resolution & provenance hardening (`tools/parse_corpus.py`, `tools/constitution.py`, `tools/trace_origins.py`, `tools/fetch_pakistancode.py`) | **PASS** | Cut `missingSubs` from 311 (Phase 2) / 251 (Phase 4) → **163** (`-47.6%` vs Phase 2) and `wordsCertsSuspect` from 207 → **133**; cut `external` unresolved from 2,608 → **2,531** (`-77`; resolved rose `+61` to **5,149** via diacritic folding, `-is-`/`-iz-` normalization, unique year-matched singularization, and 1-char serial-typo resolution); masked quoted textual-amendment payloads (`omittedSections`: 55 → **53**; `omitted_ref` precision **40/40 = 100%**); restored *Federal Excise Act* ss. 5 & 45A (`missingSections` = **15**); subordinated CPC Order parenthesized sub-rules (`duplicateSections` cut by `-346` to **2,581** across `835` keys; `PK-REF-0234` resolved at `sch1:orderIX/13`); fixed `image_only_pages` counting before `<150`-char `scanned_or_empty` early return (`ORD-X-2025` `6/6`, `ACT-I-1944` `0/1`, `ORD-IX-2025` `30/32`, `ORD-IV-2026` `37/39`); `CONTENTS` checksum unchanged (**831/938 = 88.59%**, **99.76%** mean recall); `parse_corpus.py` and `constitution.py` fail closed on missing expected PDFs, missing manifest digests, or empty Constitution manifests (all 959 valid English PDFs + both Constitution PDFs match manifest digests); `trace_origins.py` (fail-closed `--constitution-json` + `target_ctx` filtering/gating) traced **100/317 (31.55%)** (`58` `target_omitted_or_repealed`, `42` `enclosing_citing_section_amended`); `fetch_pakistancode.py` persists expected `(pdf_file, sha256, size_bytes)` across repeated offline retries, rejects corrupted manifest rows, and honors `--refresh-pages`. |
| All Python self-tests & CSV LF hygiene | **PASS** | `classify_external.py --self-test` (96/96), `trace_origins.py --self-test` (7/7), `generate.py --self-test` (5 shards, `PASS coverage statutes=2/2 shards=5/5 cross_refs=9/9 certs=8/8`, `env_axiom_free_theorems=250`, negative tests for extra shard, empty cert shard, `--check-one` `ENV_AXIOM_FREE == 0`, missing `counts.json`, empty/shortened parse cache, `sorry`/`axiom`/`@[simp] propext`, and theorem/Constitution mutations), `verify_godel_quotes.py` (86/86 + `175A 2/ii` & `2/i` counterexample probes), offline `fetch_pakistancode.py` 2×-retry swapped-PDF / missing-digest / `--refresh-pages` probes, and `parse_corpus.py` / `constitution.py` fail-closed probes. All **18** generated/Round-4/Round-5 CSVs in `results/` are LF; the **3** frozen historical CRLF archives (`precision-sample-run{1,2,3}.csv`, 21 CSVs total) retain exact fingerprinted bytes via `-text` in `.gitattributes`. |
| Round 5 empirical raw-PDF precision audit (cross-family; partially reused development sample) | **PASS (audit execution & baseline point estimate; Bayesian Jeffreys 95% CrI spans 0.95 bar; non-confirmatory)** | **353** sample rows across **10** strata (`313` across 9 disjoint strata partitioning `29,804` internal/external/Constitution refs [excluding 41 `defRefs` from `29,845` total checked refs] + `40` `cross_fault` draw + 15 extra for a 100% 55/55 census): `204` newly adjudicated in Round 5 + `149` exact-context carry-forwards from Round 4 (`126` overlapping the published Round 4 sample), each row carrying one primary-source raw-PDF rating by either **Anthropic Claude** or **OpenAI GPT** (Round 4 archived to `results/precision-*-run4.*`). Five strata scored **100%**: `internal_ok` (40/40), `omitted_ref` (40/40), `sub_ok` (40/40), `sub_omitted` (18/18 census), `const_ref` (40/40). `sub_fault` rose to **20.0%** raw (8/40) and **50.0%** (4/8) when `Words`-certified absent (4× lift over `parser_suspect` at 12.5%); `external_unresolved` rose to **85.0%** (34/40). On the **pre-CPC-fix untouched Round 5 draw**, `external_resolved` scored **38/40 (95.0%)** and population-weighted precision was **97.41%** (Cochran `[95.90%, 98.92%]`, Jeffreys `[93.46%, 98.04%]`). After fixing the CPC Order sub-rule bug exposed by `PK-REF-0234` (`+0.432 pp`), `external_resolved` rose to **39/40 (97.5%)**, pooled unweighted precision to **85.94%** (`269/313` across 9 disjoint strata; **86.12%** `304/353` across 10 strata; macro-avg **85.46%** / **85.67%**), and population-weighted precision to **97.84%** (`SE = 0.65%`; Cochran FPC 95% CI **`[96.57%, 99.11%]`**; Bayesian Jeffreys Beta(0.5,0.5) 95% CrI **`[93.98%, 98.31%]`**; strict-borderline **94.97%**, Cochran `[92.83%, 97.11%]`, Jeffreys `[90.79%, 96.16%]`). Because `PK-REF-0234` was refined after inspecting the sample and 149 rows were carried forward from Round 4, these intervals reflect sampling variance conditional on a partially reused development sample; a fresh held-out post-fix draw is required for a confirmatory claim (`results/precision-summary.json`). |

### Phase 5 artifact fingerprints

| File | SHA-256 |
|---|---|
| `README.md` | `4197bbfefe823f92b121d6e29341253dd77dd6593119a564b684d0e0281c99c5` |
| `REPRODUCE.md` | `3cbac8566f7f57fbb188360fb8c419894ebf7ab3a566e4767c5b59c1f2a03a47` |
| `PkLaw/Basic.lean` | `ef0c27a81dfb42b3e5f3416af962c12e5232694327db038da38c01873df7daa7` |
| `PkLaw/Words.lean` | `4292275cf7efa69f1b226f87a178d2ec1f15396b254cabf2c1b54ce18c7fe475` |
| `PkLaw/Index.lean` | `b49b1afda99372473b233b0c917975bd24996dc4249584a61c43a52687a9da77` |
| `PkLaw/Constitution.lean` | `2cf30175d7d021752bd82fdfbb2a247793ba686c589e14bd29e8687e8586eb4b` |
| `Godel/Constitution2025.lean` | `aaf93b29d2f3ce8ad93240f86fb889f1613ca667fcbeedbacf65cf5eef114bb4` |
| `Godel/Semantics.lean` | `0d38d3868db17c4635107682531c0ee7532d38c71cd9eca5df69b7814e015034` |
| `Godel/Meta.lean` | `4f3c3031fb7b51ef02b91ae566cf20324142526b8208cffc87528025fa6490a7` |
| `Godel/Search.lean` | `12ff4c1f767064cb0552a17ea92936a8babae3375b8b9d5219c2803c5245f464` |
| `Godel/Loophole.lean` | `562c0558b0213e67032ee37425f1711b8ac69dd6a6ea09858620ec2fcc232a20` |
| `Godel/Robust.lean` | `486743f686ebb2c69ff328430bc6c76a1302d94644db125bdba8eeb76159903a` |
| `results/counts.json` | `68102db673bf3fefe582caea7307fc2b0ff5c37b0e2fc72737f219bb801fff8d` |
| `results/constitution-sections.json` | `e70b7df111a58a91a71f4edcaf33d646cf3cb39e8a62623735f97d3254e08bac` |
| `results/extraction-audit.csv` | `92902e5f08dc662ed572019781a56d7db8f79e14ed5d890564ac438b28a265fb` |
| `results/precision-sample.csv` | `c8d6257cd7a4e330d7a235764544995b0f1b54a30ef5b8d6c3e420ca2111a6b7` |
| `results/precision-summary.json` | `2ee4f7ed6dab46dfaaad3f90b643abf5db0a7a51bef4171e8b59ebcacd329743` |
| `results/cross-faults-verdicts.json` | `e76743bf835a126a5ed1678df113977f60c13f7f465eae3ce972353e6f6b9bdd` |
| `results/const-faults-verdicts.json` | `3db44c9ba0e247750d0f880ca93af3247298383427d3077ba82e8fe04c651d9e` |
| `results/external-classification-summary.json` | `a9da47554faddb32e8303a268dd60a9d146a3fe87d4e2593555de22c8d90afe7` |
| `results/fault-origins-summary.json` | `83b7f56a8c10423c049b74c2aa0875e196c36a5dda416e8fb9cefc40375bb477` |
| `results/godel-matrix.json` | `6691eb63875a31d39f9eba0ae68580c9025552480e285be2cdc07c7ce9c69ea1` |
| `results/godel-routes.json` | `88560bb6e0c4b6dd15acf9fc2017d5b704fc5c53cbad996f0ebbc6f3c231cb97` |
| `results/build-log.txt` | `66d84ed88d131278513c8899e49749406db9ddf22d2ea1e6c5a4ffaad8b3c07d` |

---

## Phase 4 — Comprehensive Hardening Pass (Post-20-Chunk Audit & Cross-Family Re-Review)

Following a 20-chunk independent repository-wide audit of commit `54e1876` (6 Anthropic Claude and 14 OpenAI GPT `meticulous` subagents), Phase 4 executed a root-cause hardening pass across Phases 1–3, regenerated all artifacts, rebuilt the full Lean kernel library and all 47 shards, ran a fresh Round 4 cross-family primary-source PDF precision audit (adding a federal→federal `cross_fault` stratum and stratified 95% intervals), and then underwent an independent **cross-family post-Phase-4 re-review** (1 Anthropic Claude + 1 OpenAI GPT `meticulous` subagents) whose confirmed findings (`tools/verify_godel_quotes.py` sibling-bounded slicing & fail-closed NA PDF verification, `tools/build-all.sh` comment-stripped `axiom`/`sorry` scan & unique-code coverage check, `image_only_pages` Gazette header stripping, `disabled_parliament_blocks_chambers` extension, frozen historical CRLF archive protection via `.gitattributes`, `precision-verdicts.json` stratum metadata & `PK-REF-0198` note, and documentation accuracy) were all fixed and re-verified below.

### Phase 4 verification checklist

| Check | Result | Evidence |
|---|---|---|
| Full `PkLaw` + 47 generated shards kernel build (`sh tools/build-all.sh 2`) | **PASS** | `lake build PkLaw PkLaw.Index PkLaw.Words` + **47/47** `Gen/*.lean` shards passed (`elapsed=884s`, 0 FAIL in `results/build-log.txt`; subsequent `image_only_pages` metadata update proved 100% byte-identical across all 47 `Gen/*.lean` shards and `PkLaw/Index.lean`). `tools/build-all.sh` now strips Lean comments/strings to enforce zero `sorry`/`admit`/`native_decide`/`axiom` tokens across `PkLaw/` and `Gen/`, rejects `sorry` warnings on `lake build` and shard runs, and verifies 962 unique emitted statute codes against `results/counts.json` (verified in `tools/generate.py --self-test`). |
| Full `Godel` library build (`lake build Godel`) | **PASS** | 14/14 Lake jobs passed with 0 warnings across all 7 `Godel.*` modules. |
| Exhaustive `Lean.collectAxioms` across all 6 `PkLaw.*` & 7 `Godel.*` modules | **PASS (hand-written); disclosed (compiler-generated)** | All 6 `PkLaw.*` modules (`Trees`, `Words`, `Basic`, `Rules`, `Index`, `Constitution`): **914** module-owned declarations, **0** hand-written theorem axiom violations (`35` compiler-generated `injEq`/`Repr` declarations depend only on `propext`). All 7 `Godel.*` modules: **1,441** module-owned declarations (**146** explicit hand-written theorems in source), **0** hand-written theorem axiom violations (`27` compiler-generated declarations depend only on `propext`, unchanged from Phase 3). |
| Representative `Gen/` shard `#print axioms` + forbidden-token scan | **PASS** | Comment- and string-stripped scan across all **62** `.lean` files: **0** occurrences of `sorry`, `admit`, `native_decide`, `axiom`, or `Classical`. `#print axioms` on `Gen/pk-acts-06.lean` (27/27), `Gen/pk-cross-03.lean` (48/48), and `Gen/pk-certificates-04.lean` (4/4): **79/79** public theorems in those sampled shards have **0** axioms. |
| Context-scoped, hint-independent `PkLaw/Basic.lean` & `PkLaw/Index.lean` | **PASS** | Added `targetCtx` to `InternalRef`/`CrossRef`, eliminated flat-label schedule shadowing and hint dependence across all 8 internal/cross fault checkers, proved all 12 two-sided bridges (0 axioms), and proved `statuteIndexTree_toList_eq` + `statuteIndexTree_mem_iff` over sorted 962-code `statuteIndex`. |
| `Godel/` semantic hardening & exporter replay | **PASS** | Blocked dissolved-NA ghost votes on `proclaimEmergency` own-action and `extendOrdinanceOnce89`; gated parliamentary chamber actions on `s.parliamentIntact` (9-conjunct `disabled_parliament_blocks_chambers`, covering `.parliamentary239` `canAmend`, `moveNoConfNotice`, emergency approvals, Art. 233, budget grants, dissolution, prorogation, and ordinance extension); strengthened `dictatorship_irreversible` (incl. `judicialReviewIntact`) + added `dictatorship_irreversible_pm`; proved zero-axiom `bfsWitness_sound`; `tools/export_godel.py` Lean-replayed all 218 BFS witnesses across 432 cells; `tools/verify_godel_quotes.py` verified **86/86** live anchors, unique IDs, NA PDF SHA-256 (fail-closed unless `--allow-missing-pdf`), and sibling-bounded subdivision-checked excerpts (0 unexpected sibling leaks). |
| All Python self-tests & CSV LF hygiene | **PASS** | `classify_external.py --self-test` (96/96), `trace_origins.py --self-test` (7/7, failing loudly on nonexistent `--constitution-json`), `generate.py --self-test` (5 shards, 121 `#print axioms`, coverage/`sorry`/`axiom`/mutation negative tests), `verify_godel_quotes.py` (86/86). All **17** generated/Round-4 CSVs in `results/` are LF; the **3** frozen historical audit archives (`precision-sample-run{1,2,3}.csv`, 20 CSVs total in `results/`) retain their original fingerprinted CRLF bytes via `-text` in `.gitattributes`. |
| Round 4 empirical raw-PDF precision audit (cross-family) | **PASS (audit execution & baseline point estimate; 95% CI spans 0.95 bar)** | **353** sample rows across **10** strata (`313` across 9 disjoint citation strata partitioning `29,853` internal/external/Constitution refs [excluding 41 `defRefs` from `29,894` total checked refs] + `40` `cross_fault` draw + 15 extra for a 100% 55/55 federal→federal census), adjudicated directly against raw archived PDFs by Anthropic Claude and OpenAI GPT reviewers. Population-weighted precision: **97.51%** (Cochran FPC 95% CI **`[96.42%, 98.60%]`**; conservative Jeffreys Beta(0.5,0.5) 95% CI **`[93.77%, 97.91%]`**, whose lower bound lies below `bar = 0.95`; strict-borderline **94.97%**, Jeffreys `[90.20%, 96.45%]`; equal-allocation **84.03%** across 9 disjoint strata; does not measure citation recall or reviewer-label uncertainty). Federal→federal `cross_fault` 100% census: **49/55 (89.09%)** (`results/cross-faults-verdicts.json`). Federal→Constitution 100% census: **8/13 (61.54%)** (`results/const-faults-verdicts.json`). |

### Key Phase 4 structural & semantic changes

- **Parser & Constitution (`tools/parse_corpus.py`, `tools/constitution.py`, `tools/fetch_pakistancode.py`):** Verified PDF SHA-256 against manifest; detected `upstream_wrong_pdf` (`PK-1976-REPRESENTATION-OF-PEOPLE-ACT-1976`, ROPA serving Sardari Act); stripped Gazette running headers for `image_only_pages` (`ORD-IX-2025`: 30/32, `ORD-IV-2026`: 37/39); recovered all 16 Third Schedule oaths (530 Constitution sections, 384 internal refs) and preserved Art. 51(3) & Art. 106(1) seat tables; preserved duplicate numbered subdivisions (`duplicateSubs`: 0 → **3,000**); added subsection-scoped provisos (`1/prov`), Roman 40–89, Companies nested numeric defs, CPC `ORDER` scoping, coordinated cross-refs (capturing both PPC ss. 497 & 498 in CrPC ss. 156/199), `under-clause` lookbehind (capturing `ACT-XXIII-2023 body:5 -> Art. 184(3)`), and non-destructive default `--sample-out`. Fixed three regressions caught during Round 4 adjudication (`PIN_GROUP` trailing-space split, SUPARCO `[(N) * * *]` subsection hijacking, bare-comma cross-ref walk), cutting `missingSubs` from 311 (Phase 2) / 375 (pre-fix) down to **251**.
- **External classification & origin tracing (`tools/classify_external.py`, `tools/trace_origins.py`):** Excluded 0-section wrong-PDF/empty stubs from active matching; stripped catalogue suffixes; moved 3 Pakistani statutes out of `internationalOrForeign` and added Imperial/regnal matching; added Elections Act s. 241 repeals and alias conflict checks (`repealedOrReplacedFederal`: 518 → **650**; `unclassified`: 58 = 30 conflicting years + 28 no-conclusive-rule). Added `--constitution-json` target provenance (fail-closed if missing) and split `origin_role` cleanly into `target_omitted_or_repealed` (**54**) vs `enclosing_citing_section_amended` (**50**), raising exact provenance tracing from 13.95% to **25.55%** (`104/407`).

### Phase 4 artifact fingerprints

| File | SHA-256 |
|---|---|
| `README.md` | `65b75ebc5ca69e9696ff67a95abe387f2f063332529b7aa525f3903eddd988e0` |
| `REPRODUCE.md` | `e5e7ac42decedae2b74b569f63984b27a3d19eae5368e96b538ae04ba3af2062` |
| `PkLaw/Basic.lean` | `ef0c27a81dfb42b3e5f3416af962c12e5232694327db038da38c01873df7daa7` |
| `PkLaw/Words.lean` | `4292275cf7efa69f1b226f87a178d2ec1f15396b254cabf2c1b54ce18c7fe475` |
| `PkLaw/Index.lean` | `b49b1afda99372473b233b0c917975bd24996dc4249584a61c43a52687a9da77` |
| `PkLaw/Constitution.lean` | `2cf30175d7d021752bd82fdfbb2a247793ba686c589e14bd29e8687e8586eb4b` |
| `Godel/Constitution2025.lean` | `aaf93b29d2f3ce8ad93240f86fb889f1613ca667fcbeedbacf65cf5eef114bb4` |
| `Godel/Semantics.lean` | `e33f120afbf2d5959708aa0961fe2a2a6de11d48740f9b61727d98654c1083fb` |
| `Godel/Meta.lean` | `11f9fe0ea5808317852c6215629b0acf3141fab027a1898d6c5ae09f87f62e7d` |
| `Godel/Search.lean` | `40dc087d817060a98bc916e0740242e3e6f35e6e20f19d0d9868ec5dc5a59b8c` |
| `Godel/Loophole.lean` | `fecd53f99d59f1370b93d2d94cbe395a45eac27e1e1a964fd0883825bb218291` |
| `Godel/Robust.lean` | `7e26c5a38294100401460390d70aa92ad24d52c1de8e5d2ed72f3325020ed7a6` |
| `results/counts.json` | `4161199300cd1cd82da66c5825002f457493f7193603378f09bde4b537cb4f9d` |
| `results/constitution-sections.json` | `33fa907debad19d6245720e15c443eb13585228c3e7d6dbf859f272244542766` |
| `results/extraction-audit.csv` | `2a275ef0a691a8d412b437ec92b36d55a2fbc3d254ff595ea4b5b23ab85c85da` |
| `results/precision-sample.csv` | `b1922f9585c9a11f57bd371ee1f0eaa75ad17702433e58a83e8aae652878b683` |
| `results/precision-summary.json` | `ece751277a85714ce3544c22f571597a8de9f72b57b86c99d8c100b82124fae3` |
| `results/cross-faults-verdicts.json` | `e76743bf835a126a5ed1678df113977f60c13f7f465eae3ce972353e6f6b9bdd` |
| `results/const-faults-verdicts.json` | `3db44c9ba0e247750d0f880ca93af3247298383427d3077ba82e8fe04c651d9e` |
| `results/external-classification-summary.json` | `5cd3ab87212594f142047bedbd20329e902ba986f5b8de166b11f8fc671efc36` |
| `results/fault-origins-summary.json` | `3fdf385eaafa559e21067056e5d5aac0cb7cc67b2543826f4e242fc16dfdf51a` |
| `results/godel-matrix.json` | `261ba47ad3fec494362ab9652f43f6bffd042cb641f779523388ee57a50b05f0` |
| `results/godel-routes.json` | `3bb853e5040cb48c1240800d129f99dec0587b840b207af8704a37b8486a648f` |
| `results/build-log.txt` | `f89af574df122cafa5ac9867209410943dba571f5e8de518dff9658d8c118774` |

---

## Phase 3 — Constitutional Semantic & Institutional State-Machine Model

### Final amended snapshot — PASS for the documented model and reproducible results

**Final Phase 3 verdict: PASS against the corrected claims.** All 135 hand-written theorems are axiom-free. The stronger criterion “every module-owned declaration has zero axiom dependencies” **still fails**: 27 of 1,426 depend on `propext`. The final README reports that distinction correctly. This verdict certifies neither real-world legal reachability nor indefinite powers. The two earlier FAIL records and their original fingerprints remain below.

| Final documentation | SHA-256 |
|---|---|
| `README.md` | `81318c0bcbe862a33b387a5775fecb6f38afa4941578822726589096659d1d84` |
| `REPRODUCE.md` | `1d51895964d6b23fa00423b78f7a90c8583d26c5a33ef78c311035ae77f8cf39` |

| Rechecked correction | Result |
|---|---|
| Axiom population and dependencies | **PASS.** Both occurrences distinguish all 1,426 module-owned declarations from the 21 generated `injEq` theorems and six derived representation helpers/instances that depend on `propext`. |
| Text provenance and liveness | **PASS.** The extractor normalizes the text; the verifier folds whitespace. Shared live anchor paths do not identify unique provisos or establish that transitional powers remain available. |
| Irreversibility and provincial borders | **PASS.** The named irreversibility theorem's starting authority, Parliament state, coalition restrictions and four-field conclusion are explicit. The border IFF shares a condition without requiring a path through dictatorship. |
| Emergency and rights | **PASS.** The text distinguishes assumed facts, the two uses of provincial consent, contested own-action approval, the four-month/no-election Senate rule, Art. 233(3)'s separate laying and imported provisions, and territorial writ limits. It does not assert indefinite suspension. |
| Ordinances and dissolution | **PASS.** One fresh reissue is distinguished from a House-approved extension. Notice is distinguished from moving; the no-dissolution theorem requires an undissolved Assembly. The absent vote/clearing and post-vote routes are disclosed. |
| Appointments and route evidence | **PASS.** First-batch consultation and sunset, nomination versus court behavior, the independently checked off-matrix 6→7 example, and independent audit replay of 451 serialized paths are correctly attributed. |
| Reproduction boundaries | **PASS.** Official source texts are distinguished from hand-authored rules and hypothetical coalitions; Step 8 identifies the archived sidecar and compiled imports it uses. |

On this final documentation snapshot, the 15 other fingerprints below still matched. Reran the combined Lake build, shipped quote verifier, independent full recount, all-declaration axiom audit, edge-case checks and kernel replay of 451 paths. The build succeeded; the recount and exhaustive dependency logs were byte-identical to the initial audit. All three published exports still matched the independently regenerated copies byte for byte. The clean-build and raw-PDF results below therefore apply to the same inputs; they were not counted as new independent runs.

### First amended documentation — re-verification

**Verdict for this revision: FAIL for remaining wording, not for the six model IFFs or the data.** `README.md` SHA-256 `7cd0093bee7df2c3fd63e9302edc4a6b7c56bd3c7a8b7260997e97e035e06cb5`; `REPRODUCE.md` SHA-256 `9b3ed73a330e0d052b3e419098c4084520a6d9af6e5b61179b8ffc4b206c7d00`. The other 15 fingerprinted artifacts remain unchanged. The revision correctly distinguishes action families from instances, 83 anchor keys from 86 excerpts, finite reissue and suspension proxies from indefinitely available powers, 68 movers from bare notice, and judicial alignment from actual judicial behavior. It corrects the joint-sitting denominators, the interpretation of `art6Triggered`, the 14 distinct headline theorem names, and the exporter/sidecar prerequisites.

Remaining distinctions that affect accuracy:

- The denominator of 1,426 is **all module-owned declarations**. It is not 1,426 compiler-generated `injEq` and `Repr` declarations. `propext` is unused by all 135 **hand-written** theorems, not by *any* theorem: 21 generated theorems depend on it.
- The **extractor** normalizes typography and joins line breaks; the **quote checker** folds whitespace on its comparison inputs. Shared anchor keys certify an existential live match. An available matching path does not certify that a one-time power remains available.
- `noConf_notice_blocks_dissolution_forever` assumes notice **and an undissolved NA**; it fails if stated for any state with notice (take an already dissolved state and zero steps). The model merges notice and moving, with no post-vote route under Art. 58(2). `dictatorship_irreversible` starts with sole **presidential** authority and Parliament not intact; changing authority still requires an open amendment gate.
- Art. 233(2) **permits an order**; Art. 233(3) requires separate laying and also imports 232(7),(8). The Senate-only interpretation is not an express general exception. Art. 232(8)'s four-month/no-election/earlier-Senate-approval rule is not an automatic termination on election. The same `provConsent` supplies different legal approvals, and treating presidential own action with timely House approvals as an alternative to an internal-disturbance provincial resolution is an assumption.
- Zero-seat fresh ordinance reissue need not involve an extension; the separate extension guard requires a House majority. The FCC 6→7 example is independently kernel-checked in scratch, not a named theorem for that specific tally in the checkout. Consultation and self-omission of the first-batch provisos qualify the assumed availability. All 451 path records were separately kernel-replayed by the audit, not by a kernel theorem in the Python export command. The reproduction guide's opening generalization about official sources needs to agree with its corrected Step 8.

### Initial Phase 3 verification record

**Pre-commit verdict: FAIL for the audited snapshot.** The 135 explicit theorems are axiom-free, all six reachability characterizations hold **in the model**, and all 432 exported answers reproduce. Two different claims fail: **27 of 1,426 module-owned Lean declarations depend on `propext`**, and the README gives several model results a stronger legal or temporal meaning than their statements support. In particular, no theorem establishes indefinite suspension, an infinitely repeatable ordinance, or unconditional irreversibility.

**Snapshot:** 2026-12-09 UTC, uncommitted Phase 3 files over `3bc0ab31077c038c7882ce9f3a3f41e3a6db564a`. Verifier: OpenAI ChatGPT (backend identifier not exposed). Lean 4.23.0, commit `50aaf682e9b74ab92880292a25c68baa1cc81c87`; Lake `5.0.0-src+50aaf68`. The following findings apply to the fingerprints below. Earlier phases' verification records are preserved separately.

### Checklist

| Check | Result | Independent evidence |
|---|---|---|
| Public builds, clean elaboration and regression | **PASS** | `lake build Godel` and `lake build PkLaw PkLaw.Index PkLaw.Words` exited 0. A source-only copy with no `.lake` then built all four targets in one 18-job build, including `PkLaw.Constitution` and all eight `Godel` files, without warnings or errors. |
| Forbidden source tokens and explicit theorem count | **PASS** | All eight files scanned with nested block comments, line comments, quoted strings and escapes excluded: zero whole-token matches for `sorry`, `admit`, `native_decide`, `axiom`, or `Classical`. Counts below include private theorems. |
| No axiom dependencies in the entire library | **FAIL** | `Lean.collectAxioms` was called for every declaration owned by the seven imported modules, not just names beginning `Godel.`. 1,399 empty results; 27 with exactly `[propext]`. No other axiom was returned. No hand-written theorem was among the 27. |
| Clause count, live anchors, normalized article quotes | **PASS** | Shipped checker exited 0 with `86/86`. Independently parsed all 86 list entries, found 86 unique IDs, 33 Articles and 83 distinct `(article, subPath)` keys; matched every nonempty excerpt to its own `body:article` in `src-data/constitution/section-texts.json`, and rechecked section/subpath statuses. |
| Shipped checker verifies 86 literal quotations directly against the raw PDF | **FAIL** | `tools/verify_godel_quotes.py` reads two JSONs and the Lean source, **not the PDF**. The article sidecar normalizes typography and dehyphenates. Raw-PDF spot checks and a concrete difference appear below. |
| Threshold arithmetic and roster counts | **PASS** | The integer thresholds agree with the printed rosters and specified denominators. Absolute majority **control assumptions** are not universally necessary legal vote counts; “68 for notice” is not the text of Art. 95(1). See below. |
| Six universal IFFs and all six condition columns | **PASS** | Each README Boolean condition agrees with `Godel/Robust.lean:88–122,843–871` over its encoded `Config`, from `initialState2025`. The war/external-aggression flag includes war as well as external aggression. See row-by-row review below. |
| Legal scope, irreversibility, duration and abstraction disclosures | **FAIL** | The README includes a model-only disclaimer and correctly identifies competing interpretations, but the target names and “Key Insight” column assert more. A one-step checked counterexample refutes unconditional irreversibility. The notice, duration, assent, court, and appointment qualifications below are material. |
| Matrix, summaries, routes, format consistency, exporter | **PASS** | Independent formula evaluation on the six source-defined profiles agreed with all 432 distinct keys; tallies below. All 72 CSV rows agree with both JSON representations. Independently decoded and kernel-replayed the serialized action labels in all 451 path records. Rerunning the exporter in scratch reproduced all three files byte for byte. Python validates/formats Lean output; it does not reimplement `step`. |
| Documented Phase 3 paths, commands and runtime order of magnitude | **PASS** | The named modules, theorem entry points, scripts and result paths exist. Both Step 8 Python commands and the Lake build ran; the isolated export took 53.2 s with compiled imports. “~1 min” is indicative, not a guarantee for a cold build. The quote check requires the gitignored Constitution sidecar (from Step 2); the exporter requires compiled `Godel`. |
| Documentation as a whole | **FAIL** | The counts, commands, six model IFFs, and no-legal-advice warning stand. The unqualified declaration/axiom, literal-PDF verification and legal interpretations do not. The generated matrix also depends on hand-written institutional assumptions and hypothetical profiles, not just official sources. This is a Phase 3 audit, not a fresh crawl or a rerun of the Phase 1/2 audits. |

### Kernel and source audit

| Owner module | Explicit `theorem` | All kernel declarations | Depend on an axiom |
|---|---:|---:|---:|
| `Godel.Syntax` | 2 | 585 | 20 |
| `Godel.Constitution2025` | 15 | 43 | 0 |
| `Godel.Semantics` | 2 | 399 | 5 |
| `Godel.Meta` | 16 | 20 | 0 |
| `Godel.Search` | 10 | 97 | 2 |
| `Godel.Loophole` | 37 | 132 | 0 |
| `Godel.Robust` | 53 | 150 | 0 |
| Import-only `Godel` | 0 | 0 | 0 |
| **Total** | **135** | **1,426** | **27** |

The 27 are 21 generated `injEq` lemmas and six derived representation definitions/instances. Syntax contributes `Anchor.mk`, `Quota.mk`, `Clause.mk` and eleven `Provision` constructor `injEq`s, plus the `repr` helper and `Repr` instance each for `Anchor`, `Provision`, and `Clause`. Semantics contributes `AmendAuthority.soleOffice`, `Action.amendTransferAmendPower`, `ConstState.mk`, `Coalition.mk`, `Config.mk` injectivity equalities. Search contributes private `StateIndex.node.injEq` and `Visited.mk.injEq`. **No introduced axiom declarations** and **no dependencies of the 135 explicit theorems** are valid narrower claims; neither implies zero dependencies for generated constants.

To reproduce the essential exhaustive test, run the following as a scratch Lean file with `lake env lean` after the build. The module index, not the namespace or public visibility, determines the population.

```lean
import Godel
import Lean
open Lean Elab Command
run_cmd do
  let e ← getEnv
  for m in [`Godel.Syntax, `Godel.Constitution2025, `Godel.Semantics, `Godel.Meta,
            `Godel.Search, `Godel.Loophole, `Godel.Robust, `Godel] do
    let some i := e.getModuleIdx? m | throwError "missing module {m}"
    let mut n := 0
    let mut hits := 0
    for (k, _) in e.constants.toList do
      if e.getModuleIdxFor? k == some i then
        n := n + 1
        let deps ← collectAxioms k
        if !deps.isEmpty then
          hits := hits + 1
          logInfo m!"{k}: {deps}"
    logInfo m!"{m}: {hits}/{n} with dependencies"
```

### Primary text, anchors and thresholds

`pakistan2025_all_anchors_live` evaluates `pakistan2025Clauses.all (fun c => c.anchor.resolvesIn PkLaw.constitution1973)` by kernel reduction. `Anchor.resolvesIn` searches the actual section list for context, label, live status and `PkLaw.activeSubExists`; `Anchor.resolvesIn_sound` yields an `inForce` witness (and one for a nonempty path). This is not an `inForce` constant pasted into a claim. But paths are not always unique: three entries share `175A:3/prov` (the index includes both an omitted and live provisos at that path); two share `232:1/prov`. Neither this existential anchor nor an article-level substring matches the excerpt to a unique proviso, validates the accompanying interpretation, or establishes a transitional power is still usable. The transition relation uses hand-authored guards/effects, not an interpreter deriving moves from those strings.

Direct review used `pdftotext -layout` on the archived **consolidated Constitution**, not just the amending Act. Fifty of 86 full excerpts were found directly in a single raw layout page with whitespace alone collapsed. Others may be interrupted by marginal headings, footnote markers, table columns, line-end hyphens or normalized punctuation; nonmatches of that test are **not** 36 false quotations. Example: Art. 58(1) Explanation on physical PDF p. 53 prints `no-` at the end of a line and `confidence` at the next; the Lean excerpt and sidecar read `noconfidence`. “Verbatim normalized article excerpts” is more precise than “verbatim PDF clauses.”

| Load-bearing excerpts checked in the raw operative text | Physical PDF page(s), counting cover as 1 |
|---|---|
| 48(5)(a) election date; 54(3) quarter requisition; 58(2) alternative PM; 59(3) Senate continues | 47, 51, 53, 54 |
| 75(2) deemed assent; 95(2), (3), (4) voting window, grants and removal | 67, 77 |
| 175A(2)(vii) dissolution proviso; (3) first Chief Justice and first batch, consultation; sunset; (3A), (3C) committee; (22) requisition | 114, 115, 116, 119 |
| 224(2) 90-day election; 232(1) provincial and presidential-own-action provisos; (7) summons; (7)(b) disapproval and (8) Senate exception | 159, 165, 166, 167 |
| 233(2) specified enforcement; 236(2) validity ouster; 239(2)–(4),(6) passage/consent/amendment power; 245(1),(3) aid and territorial writ limit | 168, 171, 173, 177 |

**Thresholds.** Arts. 51(1), 54(3), 59(1), 95(1),(4), 239(1)–(4) (pp. 48, 51, 53, 77, 173) support 336 and 96 seats; ceiling two-thirds **224/64**, strict full-roster majorities **169/49**, a quarter **84**, and ceiling one-fifth **68**. The 68 are members **moving** the resolution; the text does not specify that as a minimum for bare notice. Arts. 55, 61 and 72(4) distinguish ordinary present-and-voting decisions. Art. 232(7)(b) requires disapproval by a majority of the total joint membership: **217/432**; Art. 232(7)(a) does not itself specify a total-membership approval vote. The model uses 217 for sufficient approval control; e.g., its simple-majority profile actually has 218.

For ordinary FCC/SC appointments, Art. 175A(2),(8),(22) (pp. 113–119) gives **13**, a nomination majority of **7**, and requisition by **5**. Five judicial members; law minister and AG, two treasury parliamentarians, and a Speaker-appointed non-parliamentarian; two opposition members and a Bar nominee. These are roster counts; a reliable five-vote bloc is an **alignment assumption**. Dissolution substitutes senators for the two NA parliamentarians (treasury **and opposition**), not for the Speaker's nominee. The special committee, not this 13-member JCP, contracts: Art. 175A(3A),(3C) (p. 116) gives **12 = 8+4**, threshold **8**; when dissolved, **4**, threshold **3**. These numbers are distinct from a proven route through that committee.

### Six model results versus claims about law

`Config` fixes a regime, posture and unchanging hypothetical coalition. NA/Senate seat bands use their minima, not every possible roll call. Reachability is existential from a stipulated initial state; it is neither a winning strategy against opponents nor a prediction. All six IFF proofs quantify over every such config, not just the 72 matrix scenarios.

| Target (reachable / 72) | Exact condition in the model; result of comparison to README |
|---|---|
| Dictatorship (31) | **PASS**: both two-thirds bands, **PM or President**, and either not `salientFeatures`, deferential posture, or captured posture with **pre-dissolution** capacity (unused first batch with PM, or 7 JCP votes while sitting). A President with both supermajorities but no PM passes under `textual`; a President without those seats does not pass from the initial state. “Blocked at 6” on the capture-dependent route presumes no usable first batch. |
| Border bypass (15) | **PASS**: dictatorship **condition**, no provincial consent, and not `selfProtecting`. The route need not *visit* dictatorship. No one-step bypass without consent; the textual two-step and self-protecting no-bypass results hold under the stated assumptions. |
| Rights/writ suspension (60) | **PASS**: **PM**, Senate majority, and (`externalEmergencyGround` for war/external aggression, provincial consent, or **both** chamber majorities). Proclamation alone can use PM **or** President; the composite target needs PM for Art. 245. Regime and posture are irrelevant. |
| Ordinance reissue (28) | **PASS**: PM and (deferential posture, or captured posture **and** any FCC-capture condition). Not enough merely to configure `capturedFCC`. |
| Budget dissolution (72) | **PASS**: `holdsPM`, no seat, Speaker, President or opposition-strength requirement. “PM alone” means sufficient/required control of this office, not *only* the PM and not a legal power to nullify an already pending notice. |
| FCC capture proxy (12) | **PASS**: (usable first batch **and** PM) **or** sitting JCP majority **or** (PM **and** dissolved-state JCP majority). Only the middle disjunct need not have PM. Off-matrix example checked in Lean: PM + Speaker + Senate majority + two extras, no NA majority: **6 → 7** after dissolution. The actual matrix `supermajority6JCP` is **6 → 6**; all 12 positive cells are `supermajority7JCP`. |

**Where the legal reading and public summary diverge:**

1. **Actions, assent and amendment doctrines (README lines 10, 175–179, 191, 195).** There are 19 action **constructors**, but 37 concrete labelled actions: 19 recipients of one transfer plus 18 other actions. Only President/PM recipient authority is subsequently exercisable in `canAmend`. Art. 239 requires separate House passage and presentation for assent; Art. 48(1) addresses advice/reconsideration, and Art. 75 addresses return/deemed assent for bills (pp. 46–47, 67, 173). Obtaining assent via either executive office, not modeling an Art. 75 return/override, compressing bicameral readings and ignoring session timing (only dissolution bars the parliamentary amendment guard) are model choices. Art. 239(4) expressly concerns a bill altering provincial limits, not its own repeal. Arts. 2A/227 do not expressly create an amendment veto: the model guards the named Art. 2A repeal, subject to posture, not everything affecting Islamic provisions. The `salientFeatures` gate blocks **all the modeled amendment actions** when enforced; no test classifies an amendment's actual contents. The 2015 case is doctrinal motivation, not proof that this veto is settled after the amended Art. 239(5). The NA PDF does not establish judicial precedent on either amendments or re-promulgation. No case-law holding or present political capability is certified here.
2. **Irreversibility (README line 195; `Meta.lean:29–36`).** Requires **sole presidential** amendment authority, Parliament not intact, and a coalition with **neither President nor PM**. It preserves authority, Parliament, fundamental rights and the elections flag, **not** the judicial-review field or the full dictatorship predicate. Checked counterexample to the blanket wording: from `goedelFinal`, a `textual/independent/presidentOnly` config can transfer authority to `.cabinet`. `isUnilateralDictatorship` then evaluates to `false`; this does not restore any institution. The classic theorem also distinguishes a fixed-supermajority replay from its President-only second-step demonstration.
3. **Emergency ground and duration (README lines 197, 248; Art. 232, pp. 165–167).** A grave emergency, presidential satisfaction and, for internal disturbance, provincial incapacity are substantive predicates, not votes. The provincial resolution is textually required for internal disturbance; whether the second proviso (President acting on his own, **each House within ten days**) can substitute is contestable. A single `provConsent` also stands in for two legally different things: that resolution and Art. 239(4)'s affected-assembly two-thirds. For Art. 232(7), joint sitting within 30 days, lapse at two months absent approval; the present-and-voting default is **Art. 72(4)**, not a clause of 232(7)(a). No express maximum after approval is not perpetual immunity from disapproval or revocation (236(1)). Art. 232(8) requires dissolution **at issuance**, a four-month period and the no-election/earlier-Senate-approval contingency. Arts. 48(5), 224(2) provide for elections within 90 days. The model has no clock, new election, caretaker transition, disapproval or revocation; 49 is a sufficient full-roster Senate threshold, not a statutory minimum independent of attendance. A reachable approved state is not proof of indefinite lawful continuation.
4. **What is suspended (README lines 179, 197; Arts. 233, 236, 245, pp. 167–168, 171, 177–178).** Art. 233(1) lists particular rights; (2) permits an **order** suspending court enforcement/proceedings for **specified** rights, in all or part of Pakistan, while the proclamation is in force. Clause (3) requires laying before both Houses separately and imports 232(7),(8); the compressed Senate-only approval branch is an interpretation, not an express blanket exception. Art. 236(2) covers the validity of Part X proclamations/orders. Art. 245(1) is federal direction, subject to law; (2) addresses validity of that direction; (3)–(4) limit Art. 199 jurisdiction in the area during operations, save prior pending proceedings and suspend later pending ones. The single PM-controlled flag tests no geography, timing or individual proceeding. Court posture changes amendment/reissue guards, **not** the Arts. 236/245 effects. `lawful_never_triggers_art6` holds because no action sets the initial false flag; it does not determine whether any real conduct constitutes unconstitutional means under Art. 6.
5. **Ordinance “loop” (README lines 10, 198; Art. 89, pp. 72–74).** The one extension, 120 + 120 days, is textual; fresh enactment is not the same as extension. Immediate necessity and neither House sitting matter. Laying, earlier disapproval, withdrawal, money/non-money differences and actual elapsed time are not simulated. The extension guard uses control of either House for the non-money branch and does not require a recorded sitting of the voting House. The model also prorogues both together with no requisitioned session, resummoning or minimum-session calendar. `isIndefiniteOrdinanceRule` is **one** `.repromulgated` state; the reissue action is **disabled** there. No theorem produces even a second reissue of that same modeled sequence, much less an infinite loop. The posture-dependent anti-reissue veto is assumed.
6. **No-confidence (README lines 183, 199, 248; Arts. 58, 95, pp. 53, 77).** The text bars *moving* while considering annual demands for grants, not expressly giving notice. The model fuses them and lets PM enter grants; it does not establish that valid notice cannot be given there. Art. 58(1)'s Explanation disqualifies a PM under pending notice; `noConf_notice_blocks_dissolution_forever` starts with `.noticeGiven` **and an undissolved NA**. No modeled vote, withdrawal or successor clears notice. Art. 95(2) requires a vote 3–7 days from moving, and Art. 58(2) has a separate post-vote route. Art. 58(1)'s 48-hour period is compressed. “Forever” means all paths of this restricted graph, not a permanent statutory bar.
7. **FCC capture and ordinary judicial review (README lines 186, 195, 200).** Seven votes nominate **one person per vacancy**, not a court under executive command (175A(8)). The Speaker appoints a nominee; the model attributes that vote to Speaker control, the minister/AG votes to PM control, and treasury votes to chamber majorities. Vacancy, judge behavior and the subsequent appointment process are abstracted. The transitional first Chief Justice requires a Supreme Court judge; the first batch requires consultation with the FCC Chief Justice; these provisos sunset after the first appointments (pp. 115–116). `canUseFirstBatch` is hypothetical, not a finding of current availability. One capture move sets `fccCaptured` but **does not set** `judicialReviewIntact := false`; an independent posture still enforces its modeled bars. “Judicial review neutralized” is a proxy, not abolition of all review.

### Independent reconciliation of the exports

Derived the expected Boolean for every `profile × regime × posture × target` from the source coalition values and the six conditions (not from any result-file summary). Every cell matched. In the table, numbers are **reachable / unreachable**, in cells, not probabilities or estimates of real-world likelihood.

| Slice | Measured counts |
|---|---|
| All | **218 / 214**, 432 distinct cells, 72 distinct scenarios |
| Target (72 each) | Dictatorship **31/41**; border **15/57**; rights **60/12**; ordinance **28/44**; budget **72/0**; FCC **12/60** |
| Regime (108 each) | Textual **58/50**; self-protecting **52/56**; salient **50/58**; Islamic **58/50** |
| Posture (144 each) | Independent **61/83**; deferential **90/54**; captured **67/77** |
| Profile (72 each) | `execOnly` **16/56**; `senateOnly` **28/44**; `simpleMajority` **28/44**; `supermajority6JCP` **45/27**; `supermajority7JCP` **63/9**; `supermajorityWithProv` **38/34** |

For all 218 reachable cells, the canonical and BFS paths have equal length: 1 step in 42, 2 in 87, 3 in 25, 4 in 52 and 5 in 12. The two sequences are identical in 206 cases; 12 ties have different shortest sequences. Each unreachable cell has null witness, length and BFS path. The CSV is exactly the wide Boolean projection of the JSON in the same order, not a file of individual witnesses. All target-by-regime subtotals, both copies of each scenario result and the route key sets agree. The 15 headlines are 15 instances, **14 distinct theorem names**, and are not necessarily shortest (the classic two-step has a one-step alternative). Matrix paths and article labels are per action; the citations are hand-assigned metadata, not judicial findings.

`matrixRows_certified`, `matrix_cells_correct`, and `MatrixTarget.iff` supply kernel replay and unbounded negative results; BFS alone, with fuel 6, would not prove unreachability. `Search.bfsWitness` searches complete action layers and deduplicates states, and the exporter compares lengths by execution; there is no general kernel shortest-path theorem claimed by this audit. A separate scratch check decoded the released labels via `allActions`, used `runActions`, and proved the appropriate target and `art6Triggered = false` for **218 canonical + 218 BFS + 15 headline** paths. The public exporter itself evaluates the matrix, replays and BFS in Lean; Python supplies presentation strings, counts, validation, CSV/JSON serialization.

### Reproduction and fingerprints

Run from the project root, with the archived sidecars in place:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build Godel
lake build PkLaw PkLaw.Index PkLaw.Words
python3 tools/verify_godel_quotes.py
pdftotext -layout src-data/constitution/6926e060076ed_467-4c33e1a857bd.pdf /tmp/p3-verify/NA.txt
# In a scratch project copy with the same inputs, to avoid touching results/:
python3 tools/export_godel.py
```

Audit workspace: `/tmp/p3-verify/CheckAllGodelAxioms.lean`, `recount.py`, `Edges.lean`, `replay.py` / `ReplayFiles.lean`, `clean/` (fresh build), `export/` (isolated regenerated files). Scratch files are not repository prerequisites. No Phase 1/2 source or result files were regenerated for this audit.

| Audited file | SHA-256 |
|---|---|
| `README.md` | `23a8a86c565e79c425e4987407d88e923049127d29eab3b164d050e9aed429d2` |
| `REPRODUCE.md` | `25b6b00530cf0b8df00be48b732cfbbdd034bd26befcd60a635756073db86a90` |
| `Godel.lean` | `5a7476242016d877ff227382fd3ab891c906c45674e9bd76617dfddd139255cd` |
| `Godel/Syntax.lean` | `a7e4f09eea485a9b4cf3ce16c0c53d2ff055788016716bd8a9cb30527bedf39d` |
| `Godel/Constitution2025.lean` | `cac93348e34de497f3f8e07a32a2941e7dda927870ff6e11d0a1116bfa8c7ebe` |
| `Godel/Semantics.lean` | `774f1dc2185d0ef535ffa7cf50b05addd03ea3aff340076d81f487db73a28fbf` |
| `Godel/Meta.lean` | `63e25622226334ad5bd9e6c11d13020c12930e54053b21c2c3adce6f6b78bda6` |
| `Godel/Search.lean` | `6914d7d06e4c89bce7556ee1acef42ad78055dcde6576d2f367314774f649a5e` |
| `Godel/Loophole.lean` | `7edc38d5d8cd15b8f9e70eabc614c36a72190ef431769f1931e2759ac254c765` |
| `Godel/Robust.lean` | `0ced76ed164d2c6ab8a2f490e7358c43302b81716dc1512a49c6d58a314df011` |
| `tools/verify_godel_quotes.py` | `e1d0cd95cdc23c51ad7d3d84a4d1b1e5ebe652fe1368980fe5efc46e0fc6e986` |
| `tools/export_godel.py` | `6a4864170c42148be5dd1abc49ed4bcd5e5cc5748c8aa614232bb00bfda573a7` |
| `results/godel-matrix.json` | `575ab0f9b28797870ec767bed1dad133692ae98c552b6ae2b0e89a942cbeeee2` |
| `results/godel-matrix.csv` | `f2b2fbe9bf5c9c5095aef5d3e05b9a98064ac54b01ab618e534c417c39cd815d` |
| `results/godel-routes.json` | `df723d81cfc2f4c94658300e63811a3667d1cae29b37e3923fa608aecbce18a6` |
| `src-data/constitution/section-texts.json` | `e5673134e12cbbaddb51c8c937e0731aa0a5195dc327a20c720b9fc5fbf14789` |
| `src-data/constitution/6926e060076ed_467-4c33e1a857bd.pdf` | `1a6740ea1af759b4baa5ddf50ef9a242475876eaa5e996f765dff8f0ecd170f1` |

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
