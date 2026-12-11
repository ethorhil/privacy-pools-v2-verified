#!/usr/bin/env bash
# Mutants, end to end for one assignment: the MUTANT's .r1cs accepts the witness (snarkjs wtns check), a proof is made under a
# TEST key (groth16 setup on the mutant r1cs with the public ptau, one contribution with fixed entropy) and verifies with the
# test verification key. Local files only. The test key is not the deployed key.
# usage: match-mutants-prove.sh <mutant.r1cs> <w.wtns> <outdir> [keydir]   (keydir caches the setup of one r1cs)
set -uo pipefail
R=$(cd "$(dirname "$1")" && pwd)/$(basename "$1"); W=$(cd "$(dirname "$2")" && pwd)/$(basename "$2"); OUT=$3; KEY=${4:-$3}
HERE=$(cd "$(dirname "$0")/.." && pwd)
SJ=$HERE/match/work/deps/node_modules/.bin/snarkjs; PTAU=$HERE/match/work/ptau/ppot_0080_18.ptau
strip() { sed 's/\x1b\[[0-9;]*m//g'; }
mkdir -p "$OUT" "$KEY"; OUT=$(cd "$OUT" && pwd); KEY=$(cd "$KEY" && pwd)
chk=$($SJ wtns check "$R" "$W" 2>&1 | strip | grep -c "FINISHED SUCCESSFULLY")
echo "wtns check on the mutant's r1cs: $([ "$chk" = 1 ] && echo PASS || echo FAIL)"
[ "$chk" = 1 ] || exit 1
if [ ! -f "$KEY/test.zkey" ]; then
  $SJ groth16 setup "$R" "$PTAU" "$KEY/t0.zkey" > "$KEY/setup.log" 2>&1 || { echo "setup failed: $KEY/setup.log"; exit 2; }
  $SJ zkey contribute "$KEY/t0.zkey" "$KEY/test.zkey" --name=match-test -e="match mutants test key" > "$KEY/contribute.log" 2>&1 || { echo contribute failed; exit 2; }
  $SJ zkey export verificationkey "$KEY/test.zkey" "$KEY/vkey.json" > /dev/null 2>&1; rm -f "$KEY/t0.zkey"
fi
$SJ groth16 prove "$KEY/test.zkey" "$W" "$OUT/proof.json" "$OUT/public.json" > "$OUT/prove.log" 2>&1 || { echo "prove failed: $OUT/prove.log"; exit 2; }
echo "proof under the test key verifies: $($SJ groth16 verify "$KEY/vkey.json" "$OUT/public.json" "$OUT/proof.json" 2>&1 | strip | tail -1)"
