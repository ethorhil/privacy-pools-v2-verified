#!/usr/bin/env bash
# M1: rebuild the deployed circuits' .r1cs from the pinned sources, the way circomkit 0.3.4 does
# (compileCircuit in circomkit/dist: `--sym --r1cs -p bn128 -o OUT -l <include>... --inspect --wasm --O<n>`),
# on the main files the release commits in packages/circuits/circuits/main/.
#
# usage: match-m1-rebuild.sh <circom-binary> <tag> <opt> [circuit ...]    opt: default | O0 | O1 | O2
# needs: match/work/deps/node_modules with circomlib@2.0.5 and @zk-kit/binary-merkle-root.circom@2.0.0
# output: match/work/rebuild/<tag>-<opt>/<circuit>/<circuit>.{r1cs,sym} (+ _js/) and <circuit>.log
set -euo pipefail
CIRCOM=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
TAG=$2
OPT=$3
shift 3
HERE=$(cd "$(dirname "$0")/.." && pwd)
WORK=$HERE/match/work
CIR=${UPSTREAM:-$HERE/upstream}/privacy-pools-v2-monorepo/packages/circuits
NM=$WORK/deps/node_modules
OUT=$WORK/rebuild/$TAG-$OPT
FLAG=""
[ "$OPT" != default ] && FLAG="--$OPT"
CIRCUITS=("$@")
if [ ${#CIRCUITS[@]} -eq 0 ]; then
  CIRCUITS=(deposit ragequit); for n in 1 2 3 4 5; do for m in 1 2 3 4 5; do CIRCUITS+=(transact_${n}x${m}); done; done
fi
for name in "${CIRCUITS[@]}"; do
  case $name in deposit|ragequit) main=circuits/main/$name.circom ;; *) main=circuits/main/transact/$name.circom ;; esac
  mkdir -p "$OUT/$name"
  ( cd "$CIR" && "$CIRCOM" --sym --r1cs -p bn128 -o "$OUT/$name" -l "$NM" -l "$NM/circomlib/circuits" \
      --inspect --wasm $FLAG "$main" ) > "$OUT/$name.log" 2>&1 || { echo "FAILED $name (see $OUT/$name.log)"; continue; }
  echo "built $name"
done
