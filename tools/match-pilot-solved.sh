#!/usr/bin/env bash
# Pilot comparison for a circuit whose copy has no usable witness generator (the CLean wasm exceeds WASM's locals limit):
# the copy's witnesses come from the hinted solver (match-solve.py), each checked by `snarkjs wtns check` and its outputs
# compared with the deployed generator's. Local files only.
# usage: match-pilot-solved.sh <circuit> <copy .r1cs> <n inputs> <seed>      (circuit: ragequit | transact_NxM)
set -uo pipefail
C=$1; COPY=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); N=$3; SEED=$4
HERE=$(cd "$(dirname "$0")/.." && pwd)
SJ=$HERE/match/work/deps/node_modules/.bin/snarkjs
B=${UPSTREAM:-$HERE/upstream}/privacy-pools-v2-monorepo/packages/circuits/build/$C
D=$HERE/match/work/inputs/$C; PD=$HERE/match/work/pilot-$C; mkdir -p "$PD"
strip() { sed 's/\x1b\[[0-9;]*m//g'; }
echo "copy: $(shasum -a 256 "$COPY" | cut -c1-16)... $(basename "$COPY"); deployed: $(shasum -a 256 "$B/$C.r1cs" | cut -c1-16)... $C.r1cs"
echo; echo "######## 1. strict comparison, then comparison after the O1-style reduction of both files"
python3 -I "$HERE/tools/match-r1cs-pilot.py" "$COPY" "$B/$C.r1cs" --sym-b "$B/$C.sym" | cut -c1-230
echo; echo "######## 2. $N honest inputs: deployed witness generator and the hinted solver on the copy, each witness checked against its own r1cs"
"$HERE/tools/match-check-inputs.sh" "$C" "$N" "$SEED"
bad=0; for ((i=0;i<N;i++)); do
  python3 -I "$HERE/tools/match-flatten-inputs.py" "$C" "$D/in$i.json" "$PD/flat$i.json" > /dev/null
  python3 -I "$HERE/tools/match-solve.py" "$COPY" "$PD/flat$i.json" "$PD/ours$i.wtns" "$D/theirs$i.wtns" > "$PD/solve$i.log" 2>&1
  ok=$($SJ wtns check "$COPY" "$PD/ours$i.wtns" 2>&1 | grep -c "FINISHED SUCCESSFULLY"); eq=$(grep -c 'outputs equal the reference witness: True' "$PD/solve$i.log")
  [ "$ok$eq" = 11 ] || { echo "input $i: copy witness check=$ok outputs-equal=$eq"; bad=$((bad+1)); }
done
echo "copy witnesses (hinted solver): $((N-bad)) of $N pass snarkjs wtns check on the copy's r1cs and have the deployed generator's outputs; solver notes on input 0: $(grep -h 'solver steps' "$PD/solve0.log")"
WA=(); WB=(); for ((i=0;i<N;i++)); do WA+=("$PD/ours$i.wtns"); WB+=("$D/theirs$i.wtns"); done
echo; echo "######## 3. semantic comparison (equivalence up to helper wires)"
python3 -I "$HERE/tools/match-r1cs-semantic.py" "$COPY" "$B/$C.r1cs" --wit-a "${WA[@]}" --wit-b "${WB[@]}" | cut -c1-230 | sed -n '/^helper wires: /,$p' | tail -8
echo; echo "######## 3b. the deployed-only (helper) wires, by .sym name"
python3 -I "$HERE/tools/match-helper-names.py" "$COPY" "$B/$C.r1cs" "$B/$C.sym" --wit-a "${WA[@]}" --wit-b "${WB[@]}" | sed -n '/^---/,$p'
echo; echo "######## 4. the deployed wire vector built from the COPY's witness, then proof under the deployed final key"
python3 -I "$HERE/tools/match-pilot-ourwitness.py" "$COPY" "$B/$C.r1cs" "$PD/projected0.wtns" --wit-a "${WA[@]}" --wit-b "${WB[@]}"
$SJ wtns check "$B/$C.r1cs" "$PD/projected0.wtns" 2>&1 | strip | tail -1
$SJ groth16 prove "$B/groth16_pkey.zkey" "$PD/projected0.wtns" "$PD/proof.json" "$PD/public.json" > /dev/null 2>&1 && echo "proof produced with the deployed groth16_pkey.zkey"
echo "verify with deployed groth16_vkey.json: $($SJ groth16 verify "$B/groth16_vkey.json" "$PD/public.json" "$PD/proof.json" 2>&1 | strip | tail -1)"
