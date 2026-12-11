<p align="center">
  <img src="assets/banner.svg" alt="Lean Pakistani Law — Pakistani federal law and the 1973 Constitution, formally verified in Lean 4" width="880">
</p>

# Lean Pakistani Law

Pakistan's **962 federal statutes** and **1973 Constitution (amended through the 27th Amendment, Nov 2025)**, formally checked in **core Lean 4** (no Mathlib, zero `sorry`, zero custom `axiom`).

The repository has two layers:

1. **Structural & Reference Formalization (`PkLaw/` + `Gen/`):** Models every active-candidate federal Act, Ordinance, Code, and Order from [The Pakistan Code](https://pakistancode.gov.pk) alongside the official National Assembly 1973 Constitution, then proves exact fault lists, numbering gaps, cross-statute reference checks, and printed-text absence certificates inside the Lean kernel.
2. **Constitutional State-Machine Model (`Godel/`):** A formal "Gödel's Loophole" model of Pakistan's 27th-Amendment Constitution anchored to 86 verified excerpts across 33 Articles, proving exact necessary-and-sufficient reachability conditions and shortest lawful action paths across 4 interpretive regimes and 3 court postures.

Inspired by [lean-us-law](https://github.com/lexifina/lean-us-law) and [lean-canadian-law](https://github.com/richardsondx/lean-canadian-law); built independently from Pakistan's official government PDFs.

---

## At a Glance

| Layer | Verified Scope |
|---|---|
| **Federal Statutes** | **962** instruments indexed (**38,962** sections · **138,659** subdivisions · **9,167** defined terms) |
| **1973 Constitution** | **530** structural entries (**1,426** subdivisions · **384** internal references · **8/8** genuine faults confirmed in both official PDFs) |
| **Cross-References Checked** | **29,845** total (**21,944** internal · **7,680** cross-statute · **180** statute → Constitution · **41** definition refs) |
| **Lean 4 Proofs** | **21,319** axiom-free shard theorems across **46** shards + **164** hand-written `Godel/` theorems (`Lean.collectAxioms` certified) |
| **Primary-Source Audits** | 5-round raw-PDF audit (**97.8%** weighted precision across 353 stratified rows) + 100% censuses of all 55 cross-statute and 13 Constitution faults |

All numbers reconcile directly to [`results/counts.json`](results/counts.json) and [`VERIFICATION.md`](VERIFICATION.md).

---

## Highlighted Verified Findings

Every example below is confirmed directly against the downloaded official National Assembly / Ministry of Law PDFs:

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

---

## Repository Layout

```text
PkLaw/          Core Lean 4 data structures, balanced lookup tree, Words certificates, 1973 Constitution
Gen/            46 generated Lean shards (35 federal corpus, 8 cross-statute/Constitution, 3 text certs)
Godel/          27th-Amendment constitutional state machine, IFF theorems, and kernel-proved BFS search
results/        Machine-readable counts, fault CSVs, PDF audit verdicts, and Gödel reachability exports
tools/          Corpus fetchers, parsers, shard generators, quote verifier, and build harness
assets/         Project SVG/PNG graphics
```

---

## Quick Build

Requires **Lean 4.23.0** (pinned in `lean-toolchain`) and **Python ≥ 3.10**.

```sh
lake build PkLaw PkLaw.Index PkLaw.Words   # Core library & 1973 Constitution (~5 s)
lake build Godel                           # 27th-Amendment constitutional model & proofs
sh tools/build-all.sh 2                    # Full 46-shard build + Lean-env axiom check (~15 min, <2 GB RAM)
python3 tools/verify_godel_quotes.py       # Verify 86/86 constitutional anchors (requires local NA PDF)
```

For end-to-end reproduction from official PDFs, see [`REPRODUCE.md`](REPRODUCE.md). For full audit logs, statistical intervals, and artifact fingerprints, see [`VERIFICATION.md`](VERIFICATION.md).

---

## Limits

- **Structural vs. legal force:** `PkLaw/` and `Gen/` check structure, cross-references, and printed text — not legal validity or current judicial force. Nine of the 962 federal entries have 0 extracted sections (4 upstream 404s, 1 wrong upstream PDF, 2 image-only bodies, 1 wholly scanned PDF, 1 repeal-only notice; no OCR applied).
- **Subdivision-fault precision:** Always pair `results/faults-subdivisions.csv` with `results/certificates-audit.csv` (`Words.lean`-certified absences have 4× higher precision than parser-suspect rows).
- **Model boundaries:** `Godel/` proves what follows *within its encoded transition rules and explicit interpretive parameters* — never legal advice or prediction of court/political outcomes. Provincial codes, subordinate rules/SROs, and Urdu texts remain out of scope.

---

## Sources & License

- **Primary sources:** [The Pakistan Code](https://pakistancode.gov.pk) (Ministry of Law and Justice) and the [National Assembly of Pakistan](https://na.gov.pk) (1973 Constitution, 14th Edition, amended through 21 Nov 2025).
- **License:** Code and documentation are MIT licensed ([`LICENSE`](LICENSE)). Official statutory texts are reproduced for non-official research and verification under Pakistan's **Copyright Ordinance, 1962, s. 57(1)(q)(i)**. This repository is **not** an official version of Pakistani law.
