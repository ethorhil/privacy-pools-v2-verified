#!/usr/bin/env bash
# M5: an honest proof verifies; tampered cases give a proof that the verifier rejects.
# usage: match-m5-run.sh <wasm> <zkey> <vkey> <input.json> <outdir> [other-input.json]
#    or: match-m5-run.sh <w.wtns> <zkey> <vkey> <w.wtns> <outdir> [other.wtns]   (when the first argument ends in .wtns:
#        witnesses are given, e.g. from tools/match-solve.py; both witness arguments are then .wtns files)
# A tampered case counts only if a proof was produced AND `snarkjs groth16 verify` printed
# "Invalid proof". Witness-generator refusals are not cases here (the witness is edited by hand).
# Local files only. snarkjs = match/work/deps/node_modules/.bin/snarkjs (0.7.5).
set -uo pipefail
WASM=$1 ZKEY=$2 VKEY=$3 IN=$4 OUT=$5 IN2=${6:-}
HERE=$(cd "$(dirname "$0")/.." && pwd)
SJ=$HERE/match/work/deps/node_modules/.bin/snarkjs
mkdir -p "$OUT"; cd "$OUT"
strip() { sed 's/\x1b\[[0-9;]*m//g'; }
fail=0
if [[ "$WASM" == *.wtns ]]; then cp "$IN" w.wtns; WTNSMODE=1; else WTNSMODE=0
$SJ wtns calculate "$WASM" "$IN" w.wtns > calc.log 2>&1 || { echo "witness generation failed (honest input): see $OUT/calc.log"; exit 2; }; fi
$SJ groth16 prove "$ZKEY" w.wtns proof.json public.json > prove.log 2>&1 || { echo "prove failed"; exit 2; }
r=$($SJ groth16 verify "$VKEY" public.json proof.json 2>&1 | strip | tail -1)
echo "honest: $r"; [[ "$r" == *OK* ]] || fail=1
reject() { # name proof public
  local r; r=$($SJ groth16 verify "$VKEY" "$3" "$2" 2>&1 | strip | tail -1)
  echo "tampered ($1): proof produced=yes, verifier says: $r"; [[ "$r" == *"Invalid proof"* ]] || fail=1
}
# T1: proof unchanged, ONE public signal changed (+1), for every public signal in turn
NPUB=$(python3 -I -c "import json;print(len(json.load(open('public.json'))))")
for ((i=0; i<NPUB; i++)); do
python3 -I - "$i" <<'PY'
import json, sys
i = int(sys.argv[1]); p = json.load(open('public.json')); p[i] = str(int(p[i]) + 1); json.dump(p, open('public_t1.json', 'w'))
PY
reject "public signal #$i of $NPUB +1, proof unchanged" proof.json public_t1.json
done
# T2: proof elements pi_a and pi_c exchanged (both valid curve points)
python3 -I - <<'PY'
import json
p = json.load(open('proof.json')); p['pi_a'], p['pi_c'] = p['pi_c'], p['pi_a']; json.dump(p, open('proof_t2.json', 'w'))
PY
reject "pi_a and pi_c exchanged" proof_t2.json public.json
# T3: proof made from a witness whose output entry 1 is changed (outputs no longer follow from inputs)
python3 -I "$HERE/tools/match-wtns-edit.py" w.wtns w_t3.wtns 1 1 > /dev/null
$SJ groth16 prove "$ZKEY" w_t3.wtns proof_t3.json public_t3.json > prove_t3.log 2>&1 && reject "proof from a witness with output #1 changed by +1 (own public signals)" proof_t3.json public_t3.json || { echo "T3: no proof produced"; fail=1; }
# T4: same proof T3, but checked against the honest public signals
reject "proof of the edited witness, honest public signals" proof_t3.json public.json
# T5: proof made from a witness with an internal entry changed (last entry)
N=$(python3 -I -c "
import struct;d=open('w.wtns','rb').read();print(struct.unpack('<I',d[12+12+4+32:12+12+4+32+4])[0]-1)")
python3 -I "$HERE/tools/match-wtns-edit.py" w.wtns w_t5.wtns "$N" 1 > /dev/null
$SJ groth16 prove "$ZKEY" w_t5.wtns proof_t5.json public_t5.json > prove_t5.log 2>&1 && reject "proof from a witness with internal entry $N changed by +1 (public signals unchanged)" proof_t5.json public_t5.json || { echo "T5: no proof produced"; fail=1; }
# T6: a valid proof for other inputs, presented with this proof's public signals
if [ -n "$IN2" ]; then
  if [ $WTNSMODE = 1 ]; then cp "$IN2" w2.wtns; else $SJ wtns calculate "$WASM" "$IN2" w2.wtns > calc2.log 2>&1; fi && $SJ groth16 prove "$ZKEY" w2.wtns proof2.json public2.json > prove2.log 2>&1 \
   && { r=$($SJ groth16 verify "$VKEY" public2.json proof2.json 2>&1 | strip | tail -1); echo "control: honest proof for the other input: $r"; [[ "$r" == *OK* ]] || fail=1; reject "valid proof of another input, public signals of the first" proof2.json public.json; } || { echo "T6: no proof produced"; fail=1; }
fi
[ $fail = 0 ] && echo "M5 RESULT: honest verified, all tampered cases rejected" || echo "M5 RESULT: FAILED"
exit $fail
