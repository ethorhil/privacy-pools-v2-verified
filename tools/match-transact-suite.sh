#!/usr/bin/env bash
# Everything for one Transact copy that does not need the semantic pairing: copy witnesses by the hinted solver for 3 valid inputs,
# M5 (test setup, honest + tampered), context test on the copy, M6 differential test on invalid inputs.
# Run from the repository root. usage: match-transact-suite.sh <circuit> <copy r1cs> <ptau> <outdir>
set -uo pipefail
C=$1; R1=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); PT=$3; OUT=$4
HERE=$(cd "$(dirname "$0")/.." && pwd); SJ=$HERE/match/work/deps/node_modules/.bin/snarkjs; export SNARKJS=$SJ
mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd); PD=$HERE/match/work/pilot-$C; mkdir -p "$PD"; D=$HERE/match/work/inputs/$C
echo "== $C copy $(shasum -a 256 "$R1" | cut -c1-16)  $(date '+%F %T')"
"$HERE/tools/match-check-inputs.sh" "$C" 3 71
for i in 0 1 2; do
  python3 -I "$HERE/tools/match-flatten-inputs.py" "$C" "$D/in$i.json" "$PD/flat$i.json" > /dev/null
  python3 -I "$HERE/tools/match-solve.py" "$R1" "$PD/flat$i.json" "$PD/ours$i.wtns" "$D/theirs$i.wtns" > "$PD/solve$i.log" 2>&1
  echo "input $i: solver $(grep -c 'every row holds: yes' "$PD/solve$i.log") rows-hold, $(grep -c 'outputs equal the reference witness: True' "$PD/solve$i.log") outputs-equal-deployed; check on copy r1cs: $($SJ wtns check "$R1" "$PD/ours$i.wtns" 2>&1 | grep -c 'FINISHED SUCCESSFULLY')"
done
echo "---- M5"
"$HERE/tools/match-m5-copy-solved.sh" "$C" "$R1" "$PT" "$OUT/m5" 2>&1 | grep -v '^tampered (public signal' | cut -c1-200
echo "     (public-signal +1 cases: $(grep -c 'Invalid proof' "$OUT/m5/run/../../m5.log" 2>/dev/null))"
echo "---- M6 differential"
python3 -I "$HERE/tools/match-differential.py" "$C" "$D/in0.json" "$R1" "$OUT/diff" | tail -3
