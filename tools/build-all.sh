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
    if lake env lean "$f" >"$d/$b.out" 2>&1; then st=PASS; else st=FAIL; fi
    t1=$(date +%s)
    line="$st $f ($((t1 - t0))s)"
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
if lake build $TARGETS; then
    echo "PASS lake build $TARGETS ($(($(date +%s) - t0))s)" | tee "$STATE/lib"
else
    echo "FAIL lake build $TARGETS ($(($(date +%s) - t0))s)" | tee "$STATE/lib"
    echo "SUMMARY library build failed; shards not checked" | tee "$STATE/summary"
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
if [ -f results/counts.json ]; then
    EXPECT=$(python3 -c 'import json; print(json.load(open("results/counts.json"))["shards"])') || exit 1
    if [ "$((ACTS + CROSS + CERTS))" -lt "$EXPECT" ]; then
        echo "FAIL missing generated shards (expected $EXPECT, found $((ACTS + CROSS + CERTS)))" | tee "$STATE/summary"
        write_log
        exit 1
    fi
fi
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
echo "SUMMARY shards=$N pass=$PASSN fail=$FAILN elapsed=$(($(date +%s) - START))s" | tee "$STATE/summary"
write_log
[ "$FAILN" -eq 0 ] && [ "$PASSN" -eq "$N" ]
