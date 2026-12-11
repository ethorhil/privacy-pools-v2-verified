#!/usr/bin/env bash
# One Transact size: name-pairing exact check (+ crossed-pair controls), planted one-row differences, step 4.
# usage: match-names-size.sh <circuit>   needs $W/names-<circuit>.txt (tools/match-join-names.py output); output $W/size-<circuit>/*.log
# W defaults to match/work; the deployed .r1cs is read from $W/data/<circuit>/, the deployed keys from $UPSTREAM.
set -uo pipefail
HERE=$(cd "$(dirname "$0")/.." && pwd); M=$HERE
W=${WORK:-$HERE/match/work}; C=$1
sha256sum() { command -v sha256sum >/dev/null && command sha256sum "$@" || shasum -a 256 "$@"; }
cd "$M"
B=${UPSTREAM:-$HERE/upstream}/privacy-pools-v2-monorepo/packages/circuits/build/$C; SJ=$M/match/work/deps/node_modules/.bin/snarkjs
O=${OUT_PREFIX:-$W/size-}$C; mkdir -p "$O"
export PP_PAIRING=$W/names-$C.txt PP_NOFILL=${PP_NOFILL:-1}   # names only: no value-based fill (final pass)
N=$(ls match/work/pilot-$C/ours*.wtns | wc -l)
WA=(); WB=(); for ((i=0;i<N;i++)); do WA+=(match/work/pilot-$C/ours$i.wtns); WB+=(match/work/inputs/$C/theirs$i.wtns); done
COPY=match/work/copy-$C/$C.r1cs; DEP=$W/data/$C/$C.r1cs
echo "witnesses: $N; copy $(sha256sum $COPY | cut -c1-16); deployed $(sha256sum $DEP | cut -c1-16); pairing $(sha256sum $PP_PAIRING | cut -c1-16); tool semantic $(sha256sum tools/match-r1cs-semantic.py | cut -c1-16) planted $(sha256sum tools/match-r1cs-semantic-planted.py | cut -c1-16) ourwitness $(sha256sum tools/match-pilot-ourwitness.py | cut -c1-16)" > "$O/header.txt"
( time PP_CONTROLS=${PP_CONTROLS:-12} python3 -I -u tools/match-r1cs-semantic.py $COPY $DEP --wit-a "${WA[@]}" --wit-b "${WB[@]}" ) > "$O/names.log" 2>&1
for k in drop-quad drop-lin; do
  python3 -I -u tools/match-r1cs-semantic-planted.py $k 1 $COPY $DEP --wit-a "${WA[@]}" --wit-b "${WB[@]}" > "$O/plant-$k.log" 2>&1
done
mkdir -p match/work/step4n-$C
( PP_NOCONTROL=1 python3 -I tools/match-pilot-ourwitness.py $COPY $DEP match/work/step4n-$C/projected0.wtns --wit-a "${WA[@]}" --wit-b "${WB[@]}"
  $SJ wtns check $DEP match/work/step4n-$C/projected0.wtns 2>&1 | sed 's/\x1b\[[0-9;]*m//g' | tail -1
  $SJ groth16 prove $B/groth16_pkey.zkey match/work/step4n-$C/projected0.wtns match/work/step4n-$C/proof.json match/work/step4n-$C/public.json > /dev/null 2>&1 && echo 'proof produced with the deployed groth16_pkey.zkey'
  echo "verify with deployed groth16_vkey.json: $($SJ groth16 verify $B/groth16_vkey.json match/work/step4n-$C/public.json match/work/step4n-$C/proof.json 2>&1 | sed 's/\x1b\[[0-9;]*m//g' | tail -1)" ) > "$O/step4.log" 2>&1
echo FIN > "$O/FIN"
