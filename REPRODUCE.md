# Reproduce from Official Pakistani Sources

The statutory and constitutional source material in this repository derives from official Government of Pakistan portals (`pakistancode.gov.pk` and `na.gov.pk`), while the Phase-3 `Godel/` model outputs (`results/godel-*`) additionally depend on hand-authored constitutional transition rules and hypothetical coalition profiles. Raw PDFs, parse caches, verbatim text sidecars, and footnote sidecars live under `src-data/` (gitignored) and are not committed.

> **Exact-replay note:** Live government portals change over time (new amendments, updated PDFs, or resolved/new 404s), `src-data/` is gitignored and not hosted in this repository, and `tools/constitution.py` reads the two archived Constitution PDF basenames under `src-data/constitution/` (`6926e060076ed_467-4c33e1a857bd.pdf` and `administrator9d8e2ecc414c6d3371ac41114b61a2c4-ef05ae93ff67.pdf`). Byte-for-byte replay of the checked-in Lean and result outputs therefore requires a local copy of the archived `src-data/` PDF snapshot matching the manifest SHA-256 digests; a fresh crawl from live portals reflects whatever the portals serve on the crawl date. Note also that `src-data/parse-cache.json` carries a `generated_at` timestamp, Step 7 rewrites elapsed timings in `results/build-log.txt`, and checked-in hand-audit verdict/summary files (`results/precision-{sample,verdicts,summary}*.{csv,json}`, `results/cross-faults-verdicts.json`, `results/const-faults-verdicts.json`) are frozen primary-source audit artifacts rather than script-generated outputs. All runtimes and peak-RAM figures below are environment-specific measurements from a 4-vCPU / 7.8 GiB RAM Linux sandbox.

## Prerequisites

- **Lean 4.23.0** and **Lake 5.0.0** (pinned in `lean-toolchain`; core Lean only, no Mathlib)
- **Python ≥ 3.10** (tested on Python 3.13.5) with **PyMuPDF** (`fitz`, tested on 1.25.4, Debian package `python3-fitz` / `python3-pymupdf`) for layout-aware PDF extraction (`tools/fetch_pakistancode.py`, `tools/generate.py`, `tools/classify_external.py`, and `tools/trace_origins.py` use Python 3 standard library only)
- **Poppler utilities** (`pdftotext`, `pdfinfo`, Debian package `poppler-utils`)
- Optional for re-rendering vector branding PNGs: `rsvg-convert` (`librsvg2-bin`)

## End-to-End Steps

```sh
# 1. Crawl The Pakistan Code (all listing views, 963 active-candidate entries,
#    86 Ministry-annotated repealed titles, 51 Urdu PDFs) and both official
#    27th-Amendment Constitution PDFs (National Assembly + Pakistan Code).
#    Note: pakistancode.gov.pk currently requires --insecure for TLS chain quirks.
#    The script exits 1 if any upstream HTTP 404s, fetch errors, or manifest/disk
#    mismatches remain (4 known 404s in the archived snapshot); inspect
#    src-data/fetch-summary.json to verify only the expected 404s failed. Resumable;
#    expect ~45–60 min due to upstream latency
#    (~407 MB English PDFs; ~795 MB total including 51 Urdu and 2 Constitution PDFs).
python3 tools/fetch_pakistancode.py --insecure

# 2. Parse and formalize the 1973 Constitution (27th Amendment) with
#    hierarchical subdivisions, clause/paragraph refs, and Words.lean certificates
/usr/bin/python3 tools/constitution.py

# 3. Parse all 962 federal statutes into src-data/parse-cache.json, extract
#    cleaned operative section texts and structured amendment footnotes into
#    sidecars, and draw an unannotated 10-stratum citation audit sample (~1 min on
#    4 cores; refuses to overwrite any CSV that already has non-empty verdicts).
#    Because sample_id values are positional, only join against
#    results/precision-verdicts.json after verifying that the unannotated sample's
#    SHA-256 matches `input_sample_sha256` in results/precision-summary.json
#    (otherwise match rows on citation fields and context).
/usr/bin/python3 tools/parse_corpus.py \
  --manifest src-data/manifest.json \
  --out src-data/parse-cache.json \
  --texts-out src-data/section-texts.json \
  --footnotes-out src-data/footnotes.json \
  --sample-out src-data/precision-sample-unannotated.csv

# 4. Emit PkLaw/Index.lean (sorted statuteIndex + balanced StrTree with
#    statuteIndexTree_toList_eq), all 46 Gen/ shards (35 federal statute shards,
#    8 cross-statute & Constitution shards, 3 Words.lean certificate shards),
#    and structural result CSVs/JSON (~3 s)
python3 tools/generate.py emit \
  --cache src-data/parse-cache.json \
  --texts src-data/section-texts.json \
  --constitution-json results/constitution-sections.json \
  --outdir .

# 5. Classify all 2,531 unresolved external references into 9 statutory classes (< 2 s)
python3 tools/classify_external.py classify \
  --faults results/faults-external.csv \
  --cache src-data/parse-cache.json \
  --repealed src-data/repealed-index.json \
  --outdir results

# 6. Trace amendment-origin provenance from official footnotes, inline headings,
#    and 1973 Constitution omission notes (< 2 s)
python3 tools/trace_origins.py \
  --footnotes src-data/footnotes.json \
  --cache src-data/parse-cache.json \
  --constitution-json results/constitution-sections.json \
  --results-dir results \
  --outdir results

# 7. Build PkLaw (Trees, Words, Basic, Rules, Index, Constitution) and
#    kernel-check all 46 shards (~15 min with 2 parallel jobs, <2 GB peak RAM;
#    scans comment/string-stripped PkLaw/ & Gen/ sources for forbidden tokens
#    sorry/admit/native_decide/axiom, verifies 962 unique emitted statute codes,
#    and runs Lean.Meta.MetaM env.constants.map₂ Lean.collectAxioms across all
#    21,319 elaborated local theorem constants in Gen/*.lean)
sh tools/build-all.sh 2

# 8. Build the Constitutional Semantic Model (Godel/), verify all 86
#    normalized article excerpts (83 sibling-bounded subdivision-checked + 3 article-level) against
#    both the gitignored NA sidecar SHA-256 and NA PDF SHA-256 recorded in
#    results/constitution-sections.json (pass --allow-missing-pdf if only the
#    sidecar is present), and export the Lean-certified 72x6 matrix and
#    Lean-replayed BFS witness routes into results/godel-*.{json,csv}
#    (requires compiled Godel; export alone took ~43 s with warm imports;
#    results/godel-* reflect hand-authored institutional rules and hypothetical
#    coalition profiles alongside the official 27th-Amendment baseline).
lake build Godel
python3 tools/verify_godel_quotes.py
python3 tools/export_godel.py
```

## Self-Tests

```sh
python3 tools/classify_external.py --self-test   # 96/96 unit checks
python3 tools/trace_origins.py --self-test       # 7 unittest groups (inline, footnote, superscript, targetCtx, Constitution targets, negative/label cases)
python3 tools/generate.py --self-test            # 5-shard Lean emit, Lean-env collectAxioms (250 local theorems), coverage/sorry/axiom/attributed-propext/mutation negative tests
python3 tools/verify_godel_quotes.py             # 86/86 live anchors (83 subdivision-checked + 3 article-level), unique IDs, NA PDF & sidecar SHA-256
```

## Branding Assets

Vector SVGs in `assets/` render cleanly with `rsvg-convert`:

```sh
rsvg-convert -w 1280 -h 640 assets/banner.svg -o assets/banner.png
rsvg-convert -w 900  -h 600 assets/flag.svg -o assets/flag.png
rsvg-convert -w 512  -h 512 assets/crescent-star.svg -o assets/crescent-star.png
rsvg-convert -w 128  -h 128 assets/favicon.svg -o assets/favicon.png
```
