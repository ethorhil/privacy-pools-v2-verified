#!/usr/bin/env bash
# M5 + context test for a copy whose witnesses come from the hinted solver.
# usage: match-m5-copy-solved.sh <circuit> <copy r1cs> <ptau> <outdir>   needs match/work/pilot-<circuit>/ours0.wtns, ours1.wtns (from match-pilot-solved.sh)
set -uo pipefail
C=$1; R1=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); PT=$3; OUT=$4
HERE=$(cd "$(dirname "$0")/.." && pwd); SJ=$HERE/match/work/deps/node_modules/.bin/snarkjs; export SNARKJS=$SJ
PD=$HERE/match/work/pilot-$C; mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd)
$SJ groth16 setup "$R1" "$PT" "$OUT/z0.zkey" > "$OUT/setup.log" 2>&1 && $SJ zkey contribute "$OUT/z0.zkey" "$OUT/copy.zkey" --name=match -e="m5 $C" > /dev/null 2>&1 && $SJ zkey export verificationkey "$OUT/copy.zkey" "$OUT/copy.vkey.json" > /dev/null 2>&1 || { echo "test setup failed"; exit 2; }
"$HERE/tools/match-m5-run.sh" "$PD/ours0.wtns" "$OUT/copy.zkey" "$OUT/copy.vkey.json" "$PD/ours0.wtns" "$OUT/run" "$PD/ours1.wtns"
echo "---- context test on the copy"
# public signals of the copy: outputs first, then ALL inputs in declaration order, so context is at index N+M+5 as in the deployed circuit
n=${C#transact_}; n=${n%x*}; m=${C#*x}; IDX=$((n+m+5))
python3 -I "$HERE/tools/match-context-test.py" "copy-$C" WTNS "$OUT/copy.zkey" "$OUT/copy.vkey.json" "$PD/ours0.wtns" $IDX "$OUT/ctx"
# sanity: the signal at that index is the context input of the witness (index of context among inputs = 5)
python3 -I - "$OUT/run/public.json" "$HERE/match/work/inputs/$C/in0.json" $IDX <<'PY'
import json, sys
pub = json.load(open(sys.argv[1])); ctx = json.load(open(sys.argv[2]))['context']
print('public[%s] equals the input json context of input 0: %s' % (sys.argv[3], pub[int(sys.argv[3])] == ctx))
PY
