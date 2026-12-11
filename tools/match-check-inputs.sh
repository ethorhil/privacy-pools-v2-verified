#!/usr/bin/env bash
# usage: match-check-inputs.sh <circuit> <count> <seed>   : generate inputs, run the DEPLOYED wasm on each, snarkjs wtns check against the deployed r1cs. Witnesses in match/work/inputs/<circuit>/theirs<i>.wtns
set -uo pipefail
HERE=$(cd "$(dirname "$0")/.." && pwd); C=$1; N=$2
B=${UPSTREAM:-$HERE/upstream}/privacy-pools-v2-monorepo/packages/circuits/build/$C; SJ=$HERE/match/work/deps/node_modules/.bin/snarkjs; D=$HERE/match/work/inputs/$C
"$HERE/tools/match-gen-inputs.sh" "$C" "$N" "$3" "$D" > /dev/null 2>&1 || { echo "generator failed"; exit 2; }
ok=0; for ((i=0;i<N;i++)); do
  "$SJ" wtns calculate "$B/${C}_js/$C.wasm" "$D/in$i.json" "$D/theirs$i.wtns" > "$D/calc$i.log" 2>&1 && "$SJ" wtns check "$B/$C.r1cs" "$D/theirs$i.wtns" 2>&1 | grep -q "FINISHED SUCCESSFULLY" && ok=$((ok+1)) || echo "input $i: failed ($(grep -m1 -i 'assert\|error' "$D/calc$i.log" | cut -c1-90))"
done; echo "$C: $ok of $N generated inputs give a witness that passes snarkjs wtns check on the deployed r1cs"
