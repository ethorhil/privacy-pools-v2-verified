#!/usr/bin/env bash
# Pilot comparison: the copy's deposit.r1cs (exported with PP/Export/Deposit.lean) against the deployed one.
# usage: match-pilot-deposit.sh <copy-dir with deposit.r1cs and deposit.wasm>   (local files only)
# output on stdout; scratch files in match/work/pilot-deposit
set -uo pipefail
COPY=$(cd "$1" && pwd)
HERE=$(cd "$(dirname "$0")/.." && pwd)
SJ=$HERE/match/work/deps/node_modules/.bin/snarkjs
B=${UPSTREAM:-$HERE/upstream}/privacy-pools-v2-monorepo/packages/circuits/build/deposit
D=$HERE/match/work/pilot-deposit; mkdir -p "$D"
strip() { sed 's/\x1b\[[0-9;]*m//g'; }
echo "copy files: $(shasum -a 256 "$COPY/deposit.r1cs" | cut -c1-16)... deposit.r1cs, $(shasum -a 256 "$COPY/deposit.wasm" | cut -c1-16)... deposit.wasm"
echo "deployed:   $(shasum -a 256 "$B/deposit.r1cs" | cut -c1-16)... deposit.r1cs"
echo; echo "######## 1. strict comparison, then comparison after the O1-style reduction of both files"
python3 -I "$HERE/tools/match-r1cs-pilot.py" "$COPY/deposit.r1cs" "$B/deposit.r1cs" --sym-b "$B/deposit.sym" | cut -c1-260
echo; echo "######## 2. honest witnesses from both generators for 48 random inputs (fewer leave bit wires tied by value: 3 inputs gave 296 tied wires, 12 gave 26, 48 give 8) (each checked by snarkjs against its own r1cs)"
python3 -I - "$D" <<'PY'
import json, random, sys
r = random.Random(20261130)
P = 21888242871839275222246405745257275088548364400416034343698204186575808495617
for i in range(48):
    json.dump({'tokenId': str(r.randrange(2**160)), 'value': str(r.randrange(2**128)), 'context': str(r.randrange(P)),
               'noteAddressHash': str(r.randrange(P)), 'depositSecret': str(r.randrange(P))}, open('%s/in%d.json' % (sys.argv[1], i), 'w'))
PY
for i in $(seq 0 47); do
  $SJ wtns calculate "$B/deposit_js/deposit.wasm" "$D/in$i.json" "$D/theirs$i.wtns" > /dev/null 2>&1
  $SJ wtns calculate "$COPY/deposit.wasm" "$D/in$i.json" "$D/ours$i.wtns" > /dev/null 2>&1
  [ $i -lt 3 ] && { echo "input $i: deployed: $($SJ wtns check "$B/deposit.r1cs" "$D/theirs$i.wtns" 2>&1 | strip | tail -1 | cut -c1-80)"
  echo "         copy:     $($SJ wtns check "$COPY/deposit.r1cs" "$D/ours$i.wtns" 2>&1 | strip | tail -1 | cut -c1-80)"; }
  ok1=$($SJ wtns check "$B/deposit.r1cs" "$D/theirs$i.wtns" 2>&1 | grep -c "FINISHED SUCCESSFULLY"); ok2=$($SJ wtns check "$COPY/deposit.r1cs" "$D/ours$i.wtns" 2>&1 | grep -c "FINISHED SUCCESSFULLY")
  [ "$ok1$ok2" = 11 ] || echo "input $i: witness check FAILED (deployed $ok1, copy $ok2)"
done
echo "(inputs 3..47: failures, if any, are listed above)"
WA=(); WB=(); for i in $(seq 0 47); do WA+=("$D/ours$i.wtns"); WB+=("$D/theirs$i.wtns"); done
echo; echo "######## 3. semantic comparison (equivalence up to helper wires)"
python3 -I "$HERE/tools/match-r1cs-semantic.py" "$COPY/deposit.r1cs" "$B/deposit.r1cs" \
  --wit-a "${WA[@]}" --wit-b "${WB[@]}" | cut -c1-260
echo; echo "######## 3b. the deployed-only (helper) wires, by .sym name"
python3 -I "$HERE/tools/match-helper-names.py" "$COPY/deposit.r1cs" "$B/deposit.r1cs" "$B/deposit.sym" --wit-a "${WA[@]}" --wit-b "${WB[@]}" | sed -n '/^---/,$p'
echo; echo "######## 4. the deployed wire vector built from the COPY's witness, then proof under the deployed final key"
python3 -I "$HERE/tools/match-pilot-ourwitness.py" "$COPY/deposit.r1cs" "$B/deposit.r1cs" "$D/projected0.wtns" --wit-a "${WA[@]}" --wit-b "${WB[@]}"
$SJ groth16 prove "$B/groth16_pkey.zkey" "$D/projected0.wtns" "$D/projected_proof.json" "$D/projected_public.json" > /dev/null 2>&1 && echo "proof produced with the deployed groth16_pkey.zkey"
echo "verify with deployed groth16_vkey.json: $($SJ groth16 verify "$B/groth16_vkey.json" "$D/projected_public.json" "$D/projected_proof.json" 2>&1 | strip | tail -1)"
echo "the copy's own witness (3063 entries) against the deployed key (expected to fail, wrong size): $($SJ groth16 prove "$B/groth16_pkey.zkey" "$D/ours0.wtns" "$D/x.json" "$D/y.json" 2>&1 | strip | grep -i -m1 error | cut -c1-120)"
