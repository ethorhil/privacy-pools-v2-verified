#!/usr/bin/env bash
# Context test on the DEPLOYED keys: deposit and the 25 transact circuits (ragequit has no `context` signal).
# Run from the repository root. usage: match-context-run.sh <outdir> [circuit ...]
set -uo pipefail
HERE=$(cd "$(dirname "$0")/.." && pwd)
B=${UPSTREAM:-$HERE/upstream}/privacy-pools-v2-monorepo/packages/circuits/build
OUT=$1; shift; mkdir -p "$OUT"
export SNARKJS=$HERE/match/work/deps/node_modules/.bin/snarkjs
CIRCUITS=("$@"); if [ ${#CIRCUITS[@]} -eq 0 ]; then CIRCUITS=(deposit); for n in 1 2 3 4 5; do for m in 1 2 3 4 5; do CIRCUITS+=(transact_${n}x${m}); done; done; fi
for c in "${CIRCUITS[@]}"; do
  if [ "$c" = deposit ]; then idx=3; else n=${c#transact_}; n=${n%x*}; m=${c#*x}; idx=$((n+m+5)); fi
  "$HERE/tools/match-gen-inputs.sh" "$c" 1 99 "$OUT/$c/in" > /dev/null 2>&1 || { echo "$c	GENERATOR-FAILED"; continue; }
  python3 -I "$HERE/tools/match-context-test.py" "$c" "$B/$c/${c}_js/$c.wasm" "$B/$c/groth16_pkey.zkey" "$B/$c/groth16_vkey.json" "$OUT/$c/in/in0.json" $idx "$OUT/$c/run"
done
