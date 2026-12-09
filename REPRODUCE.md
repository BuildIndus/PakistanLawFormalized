# Reproduce from Official Pakistani Sources

The statutory and constitutional source material in this repository derives from official Government of Pakistan portals (`pakistancode.gov.pk` and `na.gov.pk`), while the Phase-3 `Godel/` model outputs (`results/godel-*`) additionally depend on hand-authored constitutional transition rules and hypothetical coalition profiles. Raw PDFs, parse caches, verbatim text sidecars, and footnote sidecars live under `src-data/` (gitignored) and are not committed.

> **Exact-replay note:** Live government portals change over time (new amendments, updated PDFs, or resolved/new 404s), and `tools/constitution.py` reads the two archived Constitution PDF basenames under `src-data/constitution/` (`6926e060076ed_467-4c33e1a857bd.pdf` and `administrator9d8e2ecc414c6d3371ac41114b61a2c4-ef05ae93ff67.pdf`). Reproducing the substantive checked-in Lean and result outputs requires those archived PDF bytes matching the manifest SHA-256 digests; a fresh crawl reflects the current live portals. Note that `src-data/parse-cache.json` carries a `generated_at` timestamp and Step 7 rewrites elapsed timings in `results/build-log.txt`, while checked-in hand-audit verdict files (`results/precision-verdicts*.json`, `results/const-faults-verdicts.json`, `results/precision-sample*.csv`) are frozen audit artifacts rather than script-generated outputs. All runtimes and peak-RAM figures below are environment-specific measurements from a 4-vCPU / 7.8 GiB RAM Linux sandbox.

## Prerequisites

- **Lean 4.23.0** and **Lake 5.0.0** (pinned in `lean-toolchain`; core Lean only, no Mathlib)
- **Python 3** with **PyMuPDF** (`fitz`, Debian package `python3-fitz` / `python3-pymupdf`) for layout-aware PDF extraction (`tools/fetch_pakistancode.py`, `tools/generate.py`, `tools/classify_external.py`, and `tools/trace_origins.py` use Python 3 standard library only)
- **Poppler utilities** (`pdftotext`, `pdfinfo`, Debian package `poppler-utils`)
- Optional for re-rendering vector branding PNGs: `rsvg-convert` (`librsvg2-bin`)

## End-to-End Steps

```sh
# 1. Crawl The Pakistan Code (all listing views, 963 active-candidate entries,
#    86 Ministry-annotated repealed titles, 51 Urdu PDFs) and both official
#    27th-Amendment Constitution PDFs (National Assembly + Pakistan Code).
#    Note: pakistancode.gov.pk currently requires --insecure for TLS chain quirks.
#    Resumable; expect ~45–60 min due to upstream server latency
#    (~407 MB English PDFs; ~795 MB total including 51 Urdu and 2 Constitution PDFs).
python3 tools/fetch_pakistancode.py --insecure

# 2. Parse and formalize the 1973 Constitution (27th Amendment) with
#    hierarchical subdivisions, clause/paragraph refs, and Words.lean certificates
/usr/bin/python3 tools/constitution.py

# 3. Parse all 962 federal statutes into src-data/parse-cache.json, extract
#    verbatim section texts and structured amendment footnotes into sidecars,
#    and draw an unannotated 9-stratum citation audit sample (~1 min on 4 cores).
#    Write the sample under src-data/ so you do not overwrite the checked-in
#    hand-annotated results/precision-sample.csv. Because sample_id values are
#    positional, only join against results/precision-verdicts.json after verifying
#    that the unannotated sample's SHA-256 matches `input_sample_sha256` in
#    results/precision-summary.json (otherwise match rows on citation fields).
/usr/bin/python3 tools/parse_corpus.py \
  --manifest src-data/manifest.json \
  --out src-data/parse-cache.json \
  --texts-out src-data/section-texts.json \
  --footnotes-out src-data/footnotes.json \
  --sample-out src-data/precision-sample-unannotated.csv

# 4. Emit PkLaw/Index.lean (balanced StrTree), all 47 Gen/ shards
#    (35 federal statute shards, 8 cross-statute & Constitution shards,
#    4 Words.lean certificate shards), and structural result CSVs/JSON (~3 s)
python3 tools/generate.py emit \
  --cache src-data/parse-cache.json \
  --texts src-data/section-texts.json \
  --constitution-json results/constitution-sections.json \
  --outdir .

# 5. Classify all 2,569 unresolved external references into 9 statutory classes (< 2 s)
python3 tools/classify_external.py classify \
  --faults results/faults-external.csv \
  --cache src-data/parse-cache.json \
  --repealed src-data/repealed-index.json \
  --outdir results

# 6. Trace amendment-origin provenance from official footnotes & inline headings (< 2 s)
python3 tools/trace_origins.py \
  --footnotes src-data/footnotes.json \
  --cache src-data/parse-cache.json \
  --results-dir results \
  --outdir results

# 7. Build PkLaw (Trees, Words, Basic, Rules, Index, Constitution) and
#    kernel-check all 47 shards (~13.5 min with 2 parallel jobs, <2 GB peak RAM)
sh tools/build-all.sh 2

# 8. Build the Phase-3 Constitutional Semantic Model (Godel/), verify all 86
#    normalized article excerpts against the gitignored NA sidecar produced in
#    Step 2 (src-data/constitution/section-texts.json), and export the
#    Lean-certified 72x6 matrix and witness routes into results/godel-*.{json,csv}
#    (requires compiled Godel; export alone took ~53 s with warm imports;
#    results/godel-* reflect hand-authored institutional rules and hypothetical
#    coalition profiles alongside the official 27th-Amendment baseline).
lake build Godel
python3 tools/verify_godel_quotes.py
python3 tools/export_godel.py
```

## Self-Tests

```sh
python3 tools/classify_external.py --self-test   # 96/96 unit checks
python3 tools/trace_origins.py --self-test       # 7 unittest groups (23 formats, 29+ negative/label cases)
python3 tools/generate.py --self-test            # 5-shard Lean emit, negative mutations, 119 #print axioms checks
python3 tools/verify_godel_quotes.py             # 86/86 live anchors & normalized excerpts against NA text sidecar
```

## Branding Assets

Vector SVGs in `assets/` render cleanly with `rsvg-convert`:

```sh
rsvg-convert -w 1280 -h 640 assets/banner.svg -o assets/banner.png
rsvg-convert -w 900  -h 600 assets/flag.svg -o assets/flag.png
rsvg-convert -w 512  -h 512 assets/crescent-star.svg -o assets/crescent-star.png
rsvg-convert -w 128  -h 128 assets/favicon.svg -o assets/favicon.png
```
