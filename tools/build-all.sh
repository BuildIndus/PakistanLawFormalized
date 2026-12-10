#!/bin/sh
# Build the library (PkLaw, plus the generated PkLaw.Index), then
# kernel-check every generated shard Gen/*.lean. A shard passes when
# `lake env lean <shard>` exits 0: every `by decide +kernel` theorem in
# it has been checked by the Lean kernel.
#
# Usage: tools/build-all.sh [jobs]          (default 2)
#
# Light shards are checked `jobs` at a time; heavy shards are then
# checked one at a time, so two heavy shards never compete for memory.
# A shard is heavy when its first line, written by tools/generate.py,
# says so:
#     -- shard-weight: 231408 heavy=true
# A shard without that header is heavy when it is at least HEAVY_BYTES
# bytes (default 1000000).
#
# Environment:
#   HEAVY_BYTES  size fallback above, for shards without a header.
#   BUILD_LOG    log file; defaults to results/build-log.txt when
#                results/ exists. Set it empty to disable the log.
#
# Prints `PASS <shard> (<n>s)` or `FAIL <shard> (<n>s)` per shard and
# exits non-zero if the library build or any shard fails.
set -u

SELF=$(cd "$(dirname "$0")" && pwd)/$(basename "$0")
PATH="$HOME/.elan/bin:$PATH"
export PATH

if [ "${1:-}" = "--check-one" ]; then
    # Internal: tools/build-all.sh --check-one <shard> <statedir>
    f=$2
    d=$3
    b=$(basename "$f" .lean)
    t0=$(date +%s)
    python3 - "$f" "$d/$b.ax.lean" <<'PYEOF'
import sys
from pathlib import Path
lines = Path(sys.argv[1]).read_text(encoding="utf-8").splitlines()
imp_end = 0
for i, l in enumerate(lines):
    if l.startswith("import "):
        imp_end = i + 1
check = """
#eval show Lean.Meta.MetaM Unit from do
  let env ← Lean.getEnv
  let mut checked := 0
  for (n, info) in env.constants.map₂.toList do
    if let .thmInfo _ := info then
      checked := checked + 1
      let axs ← Lean.collectAxioms n
      if !axs.isEmpty then
        throwError s!"AXIOM_VIOLATION {n}: {axs.toList}"
  IO.println s!"ENV_AXIOM_FREE={checked}"
"""
out = "\n".join(lines[:imp_end] + ["import Lean"] + lines[imp_end:]) + "\n" + check
Path(sys.argv[2]).write_text(out, encoding="utf-8")
PYEOF
    if lake env lean "$d/$b.ax.lean" >"$d/$b.out" 2>&1; then
        ok_ax=$(sed -n 's/^ENV_AXIOM_FREE=\([0-9][0-9]*\)$/\1/p' "$d/$b.out" | tail -n 1)
        if [ -z "$ok_ax" ] || [ "$ok_ax" -le 0 ] || grep -Eq "uses 'sorry'|declaration uses 'sorry'|AXIOM_VIOLATION" "$d/$b.out"; then
            ok_ax=0
            st=FAIL
        else
            st=PASS
        fi
    else
        ok_ax=0
        st=FAIL
    fi
    rm -f "$d/$b.ax.lean"
    t1=$(date +%s)
    line="$st $f ($((t1 - t0))s, env-axiom-free=$ok_ax)"
    echo "$line" >"$d/$b.res"
    echo "$line"
    exit 0
fi

cd "$(dirname "$SELF")/.." || exit 1

JOBS=${1:-2}
case $JOBS in
    '' | *[!0-9]*) echo "usage: $0 [jobs]" >&2; exit 2 ;;
esac
[ "$JOBS" -ge 1 ] || JOBS=1
HEAVY_BYTES=${HEAVY_BYTES:-1000000}
if [ -z "${BUILD_LOG+set}" ]; then
    if [ -d results ]; then BUILD_LOG=results/build-log.txt; else BUILD_LOG=; fi
fi

STATE=$(mktemp -d "${TMPDIR:-/tmp}/pklaw-build.XXXXXX") || exit 1
trap 'rm -rf "$STATE"' EXIT
trap 'exit 130' INT TERM

START=$(date +%s)
{
    echo "# tools/build-all.sh $(date -u +%Y-%m-%dT%H:%M:%SZ)"
    echo "# $(lean --version 2>/dev/null)"
    echo "# jobs=$JOBS heavy_bytes=$HEAVY_BYTES"
} >"$STATE/header"

write_log() {
    [ -n "$BUILD_LOG" ] || return 0
    {
        cat "$STATE/header"
        [ -f "$STATE/lib" ] && cat "$STATE/lib"
        [ -f "$STATE/all.res" ] && cat "$STATE/all.res"
        [ -f "$STATE/summary" ] && cat "$STATE/summary"
    } >"$BUILD_LOG"
}

TARGETS="PkLaw PkLaw.Index PkLaw.Words"
echo "== lake build $TARGETS"
t0=$(date +%s)
# shellcheck disable=SC2086
if lake build $TARGETS >"$STATE/lake.out" 2>&1; then
    cat "$STATE/lake.out"
    if grep -Eq "uses 'sorry'|declaration uses 'sorry'" "$STATE/lake.out"; then
        echo "FAIL lake build $TARGETS contained sorry warning ($(($(date +%s) - t0))s)" | tee "$STATE/lib"
        echo "SUMMARY library build failed (sorry warning); shards not checked" | tee "$STATE/summary"
        write_log
        exit 1
    fi
    echo "PASS lake build $TARGETS ($(($(date +%s) - t0))s)" | tee "$STATE/lib"
else
    cat "$STATE/lake.out"
    echo "FAIL lake build $TARGETS ($(($(date +%s) - t0))s)" | tee "$STATE/lib"
    echo "SUMMARY library build failed; shards not checked" | tee "$STATE/summary"
    write_log
    exit 1
fi

# Strip Lean comments and string literals before scanning for forbidden tokens
# (Lean prints no warning when an explicit `axiom` declaration is used).
if ! python3 - <<'PYEOF'
import re, sys
from pathlib import Path

def strip_lean(s):
    out = []
    i = 0; n = len(s); depth = 0
    while i < n:
        if depth > 0:
            if s[i:i+2] == "/-": depth += 1; i += 2
            elif s[i:i+2] == "-/": depth -= 1; i += 2
            else:
                if s[i] == "\n": out.append("\n")
                i += 1
        elif s[i:i+2] == "/-":
            depth = 1; i += 2
        elif s[i:i+2] == "--":
            j = s.find("\n", i)
            i = n if j == -1 else j
        elif s[i] == '"':
            i += 1
            while i < n:
                if s[i] == "\\": i += 2
                elif s[i] == '"': i += 1; break
                else: i += 1
            out.append('""')
        else:
            out.append(s[i]); i += 1
    return "".join(out)

forb = re.compile(r"\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by)\b|debug\.skipKernelTC")
files = sorted(list(Path("PkLaw").glob("*.lean")) + list(Path("Gen").glob("*.lean")))
for f in files:
    m = forb.search(strip_lean(f.read_text(encoding="utf-8")))
    if m:
        print(f"FAIL forbidden token {m.group(0)!r} in {f}", file=sys.stderr)
        sys.exit(1)
PYEOF
then
    echo "FAIL forbidden token (sorry/admit/native_decide/axiom/unsafe/implemented_by/debug.skipKernelTC) detected in PkLaw/ or Gen/" | tee "$STATE/summary"
    write_log
    exit 1
fi

: >"$STATE/light.lst"
: >"$STATE/heavy.lst"
N=0
ACTS=0
CROSS=0
CERTS=0
for f in Gen/*.lean; do
    [ -e "$f" ] || continue
    N=$((N + 1))
    case "$f" in
        Gen/pk-acts-*.lean) ACTS=$((ACTS + 1));;
        Gen/pk-cross-*.lean) CROSS=$((CROSS + 1));;
        Gen/pk-certificates*.lean) CERTS=$((CERTS + 1));;
    esac
    hdr=$(head -n 1 "$f")
    case $hdr in
        '-- shard-weight: '*' heavy=true'*) heavy=1 ;;
        '-- shard-weight: '*) heavy=0 ;;
        *) if [ "$(wc -c <"$f")" -ge "$HEAVY_BYTES" ]; then heavy=1; else heavy=0; fi ;;
    esac
    if [ "$heavy" -eq 1 ]; then
        echo "$f" >>"$STATE/heavy.lst"
    else
        echo "$f" >>"$STATE/light.lst"
    fi
done
if [ "$ACTS" -eq 0 ] || [ "$CROSS" -eq 0 ]; then
    echo "FAIL missing statute or cross-reference shards; run python3 tools/generate.py emit first" | tee "$STATE/summary"
    write_log
    exit 1
fi
if [ ! -f results/counts.json ]; then
    echo "FAIL missing results/counts.json; cannot verify shard, statute, cross-ref, and certificate coverage" | tee "$STATE/summary"
    write_log
    exit 1
fi
COV_RES=$(python3 - "$ACTS" "$CROSS" "$CERTS" <<'PYEOF'
import json, re, sys
from pathlib import Path

acts_n, cross_n, certs_n = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
counts = json.loads(Path("results/counts.json").read_text(encoding="utf-8"))
expect_shards = int(counts["shards"])
found_shards = acts_n + cross_n + certs_n
if found_shards != expect_shards:
    print(f"FAIL shard count mismatch (expected {expect_shards}, found {found_shards})")
    sys.exit(1)
expect_cert_shards = int((counts.get("certificateAudit") or {}).get("cert_shards", 0))
if certs_n != expect_cert_shards:
    print(f"FAIL certificate shard count mismatch (expected {expect_cert_shards}, found {certs_n})")
    sys.exit(1)
gen = Path("Gen")
for f in sorted(gen.glob("pk-*.lean")):
    txt = f.read_text(encoding="utf-8")
    if not re.search(r"^(?:private\s+)?theorem\s+\w+", txt, re.M):
        print(f"FAIL empty or theorem-free shard: {f}")
        sys.exit(1)

expect_st = int(counts["statutes"])
codes = []
pat = re.compile(r'^def instr_\d+ : Instr :=\s*\n\s*\{\s*code := "([^"]+)"', re.M)
for f in sorted(gen.glob("pk-acts-*.lean")):
    codes.extend(pat.findall(f.read_text(encoding="utf-8")))
uniq = set(codes)
if len(codes) != expect_st or len(uniq) != expect_st:
    print(f"FAIL statute coverage mismatch (expected {expect_st} unique instruments, found {len(codes)} defs / {len(uniq)} unique codes)")
    sys.exit(1)

expect_certs = int((counts.get("kernelFaults") or {}).get("wordsCertsProved", 0))
cert_thms = sum(
    len(re.findall(r"^theorem cert_\d+\b", f.read_text(encoding="utf-8"), re.M))
    for f in sorted(gen.glob("pk-certificates*.lean"))
)
if cert_thms != expect_certs:
    print(f"FAIL certificate theorem coverage mismatch (expected {expect_certs}, found {cert_thms})")
    sys.exit(1)

exec_chk = counts.get("executableChecks") or {}
expect_cross_refs = (
    int((exec_chk.get("crossStatuteSectionBreakdown") or {}).get("checked", 0))
    + int(exec_chk.get("constitutionChecked", 0))
)
found_cross_refs = 0
for f in sorted(gen.glob("pk-cross-*.lean")):
    txt = f.read_text(encoding="utf-8")
    for m in re.finditer(r"^def refs_\d+_\d+ : List CrossRef := \[(.*)\]$", txt, re.M):
        found_cross_refs += m.group(1).count("⟨")
    targets = re.findall(r"^def (target_\d+) : TargetDoc :=", txt, re.M)
    for t in targets:
        for suf in ("_missing_sec", "_omitted_sec", "_missing_sub", "_omitted_sub"):
            if not re.search(rf"^theorem {re.escape(t)}{suf}\b", txt, re.M):
                print(f"FAIL missing cross theorem {t}{suf} in {f}")
                sys.exit(1)
if found_cross_refs != expect_cross_refs:
    print(f"FAIL cross-reference coverage mismatch (expected {expect_cross_refs}, found {found_cross_refs})")
    sys.exit(1)

print(
    f"PASS coverage statutes={len(uniq)}/{expect_st} shards={found_shards}/{expect_shards} "
    f"cross_refs={found_cross_refs}/{expect_cross_refs} certs={cert_thms}/{expect_certs}"
)
PYEOF
)
if [ $? -ne 0 ]; then
    echo "$COV_RES" | tee "$STATE/summary"
    write_log
    exit 1
fi
echo "$COV_RES" | tee -a "$STATE/lib"
echo "== checking $N shard(s): $(wc -l <"$STATE/light.lst") with $JOBS job(s), $(wc -l <"$STATE/heavy.lst") heavy sequentially"

mkdir "$STATE/res"
if [ -s "$STATE/light.lst" ]; then
    if [ "$JOBS" -gt 1 ]; then
        xargs -I{} -P "$JOBS" sh "$SELF" --check-one {} "$STATE/res" <"$STATE/light.lst"
    else
        while IFS= read -r f; do sh "$SELF" --check-one "$f" "$STATE/res"; done <"$STATE/light.lst"
    fi
fi
while IFS= read -r f; do sh "$SELF" --check-one "$f" "$STATE/res"; done <"$STATE/heavy.lst"

# Every shard must have produced a result line (a killed worker counts as a failure).
while IFS= read -r f; do
    [ -n "$f" ] || continue
    b=$(basename "$f" .lean)
    [ -f "$STATE/res/$b.res" ] || echo "FAIL $f (no result)" >"$STATE/res/$b.res"
done <<EOF
$(cat "$STATE/light.lst" "$STATE/heavy.lst")
EOF

cat "$STATE"/res/*.res | sort -k2,2 >"$STATE/all.res"
PASSN=$(grep -c '^PASS' "$STATE/all.res")
FAILN=$(grep -c '^FAIL' "$STATE/all.res")

if [ "$FAILN" -gt 0 ]; then
    echo "== failures"
    grep '^FAIL' "$STATE/all.res" | while IFS= read -r line; do
        f=$(echo "$line" | cut -d' ' -f2)
        b=$(basename "$f" .lean)
        echo "--- $f"
        [ -f "$STATE/res/$b.out" ] && head -n 40 "$STATE/res/$b.out"
    done
fi
TOTAL_AX=$(sed -n 's/.*env-axiom-free=\([0-9]*\)).*/\1/p' "$STATE/all.res" | awk '{s+=$1} END{print s+0}')
echo "SUMMARY shards=$N pass=$PASSN fail=$FAILN env_axiom_free_theorems=$TOTAL_AX elapsed=$(($(date +%s) - START))s" | tee "$STATE/summary"
write_log
[ "$FAILN" -eq 0 ] && [ "$PASSN" -eq "$N" ]
