#!/usr/bin/env bash
# M2: snarkjs zkey verify of each circuit's ceremony key against its .r1cs and ppot_0080_18.ptau.
# Runs sequentially. Per circuit: <out>/<c>.log (full snarkjs output), and one
# summary line in <out>/summary.tsv: circuit, start, seconds, exit code, last "ZKey Ok!/INVALID" line.
#
# usage: match-m2-run.sh <data dir> <out dir> <snarkjs bin> <node bin dir> [circuit ...]
# <data dir> holds ppot_0080_18.ptau and <c>/<c>.r1cs, <c>/groth16_pkey.zkey
set -uo pipefail
DATA=$1; OUT=$2; SNARKJS=$3; export PATH=$4:$PATH; shift 4
mkdir -p "$OUT"
CIRCUITS=("$@")
if [ ${#CIRCUITS[@]} -eq 0 ]; then
  CIRCUITS=(deposit ragequit); for n in 1 2 3 4 5; do for m in 1 2 3 4 5; do CIRCUITS+=(transact_${n}x${m}); done; done
fi
for c in "${CIRCUITS[@]}"; do
  [ -s "$OUT/$c.done" ] && continue
  s=$(date +%s); st=$(date '+%F %T')
  "$SNARKJS" zkey verify "$DATA/$c/$c.r1cs" "$DATA/ppot_0080_18.ptau" "$DATA/$c/groth16_pkey.zkey" > "$OUT/$c.log" 2>&1
  rc=$?
  last=$(grep -E 'ZKey Ok!|INVALID|ERROR|Error' "$OUT/$c.log" | tail -1)
  printf '%s\t%s\t%s\t%s\t%s\n' "$c" "$st" "$(( $(date +%s) - s ))" "$rc" "$last" >> "$OUT/summary.tsv"
  [ $rc -eq 0 ] && echo ok > "$OUT/$c.done"
done
echo finished > "$OUT/FINISHED"
