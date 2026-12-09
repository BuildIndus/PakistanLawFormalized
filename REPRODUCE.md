# Reproduce from Official Pakistani Sources

Everything generated in this repository derives from official Government of Pakistan portals (`pakistancode.gov.pk` and `na.gov.pk`). Raw PDFs and parse caches are placed under `src-data/` (gitignored) and are not committed.

## Prerequisites

- **Lean 4.23.0** and **Lake 5.0.0** (pinned in `lean-toolchain`; core Lean only, no Mathlib)
- **Python 3** with **PyMuPDF** (`fitz`, Debian package `python3-fitz` / `python3-pymupdf`) for layout-aware PDF extraction (`tools/fetch_pakistancode.py`, `tools/generate.py`, and `tools/classify_external.py` use Python 3 standard library only)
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

# 2. Parse and formalize the 1973 Constitution (27th Amendment)
/usr/bin/python3 tools/constitution.py

# 3. Parse all 962 federal statutes into src-data/parse-cache.json and draw an
#    unannotated stratified citation audit sample (~6 min on 4 cores).
#    Write the sample under src-data/ so you do not overwrite the checked-in
#    hand-annotated results/precision-sample.csv. Because sample_id values are
#    positional, only join against results/precision-verdicts.json after verifying
#    that the unannotated sample's SHA-256 matches `input_sample_sha256` in
#    results/precision-summary.json (otherwise match rows on citation fields).
/usr/bin/python3 tools/parse_corpus.py \
  --manifest src-data/manifest.json \
  --out src-data/parse-cache.json \
  --sample-out src-data/precision-sample-unannotated.csv

# 4. Emit PkLaw/Index.lean, Gen/pk-acts-*.lean (22 shards), and results/* (< 1 s)
python3 tools/generate.py emit --cache src-data/parse-cache.json --outdir .

# 5. Classify all 2,553 unresolved external references into 9 statutory classes (< 2 s)
python3 tools/classify_external.py classify \
  --faults results/faults-external.csv \
  --cache src-data/parse-cache.json \
  --repealed src-data/repealed-index.json \
  --outdir results

# 6. Build PkLaw (Basic, Rules, Index, Constitution) and kernel-check all 22 shards
#    (~3.5 min with 2 parallel jobs, ~1.6 GB peak RAM)
sh tools/build-all.sh 2
```

## Self-Tests

```sh
python3 tools/classify_external.py --self-test   # 96/96 unit checks
python3 tools/generate.py --self-test            # synthetic Lean emit, negative mutation checks, #print axioms
```

## Branding Assets

Vector SVGs in `assets/` render cleanly with `rsvg-convert`:

```sh
rsvg-convert -w 1280 -h 640 assets/banner.svg -o assets/banner.png
rsvg-convert -w 900  -h 600 assets/flag.svg -o assets/flag.png
rsvg-convert -w 512  -h 512 assets/crescent-star.svg -o assets/crescent-star.png
rsvg-convert -w 128  -h 128 assets/favicon.svg -o assets/favicon.png
```
