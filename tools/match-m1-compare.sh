#!/usr/bin/env bash
# M1: compare every rebuild in match/work/rebuild/* byte for byte with the committed build files.
# usage: match-m1-compare.sh [circuit ...] > match/results/m1-compare.txt
HERE=$(cd "$(dirname "$0")/.." && pwd)
W=$HERE/match/work
U=${UPSTREAM:-$HERE/upstream}/privacy-pools-v2-monorepo/packages/circuits/build
echo "committed files: packages/circuits/build at $(git -C "$U" rev-parse HEAD)"
CIRCUITS=("$@")
if [ ${#CIRCUITS[@]} -eq 0 ]; then
  CIRCUITS=(deposit ragequit); for n in 1 2 3 4 5; do for m in 1 2 3 4 5; do CIRCUITS+=(transact_${n}x${m}); done; done
fi
for c in "${CIRCUITS[@]}"; do
  echo "committed $c.r1cs sha256 $(shasum -a 256 "$U/$c/$c.r1cs" | cut -d' ' -f1)"
done
for d in "$W"/rebuild/*/; do
  for c in "${CIRCUITS[@]}"; do
    [ -d "$d$c" ] || continue
    out=""
    for pair in "r1cs:$c/$c.r1cs:$U/$c/$c.r1cs" "sym:$c/$c.sym:$U/$c/$c.sym" "wasm:$c/${c}_js/$c.wasm:$U/$c/${c}_js/$c.wasm"; do
      IFS=: read k mine theirs <<<"$pair"
      if [ ! -f "$d$mine" ]; then out="$out $k=missing"; elif cmp -s "$d$mine" "$theirs"; then out="$out $k=IDENTICAL"; else out="$out $k=differs($(wc -c <"$d$mine")B vs $(wc -c <"$theirs")B)"; fi
    done
    echo "$(basename "$d") $c:$out"
  done
done
