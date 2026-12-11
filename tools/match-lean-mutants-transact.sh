#!/usr/bin/env bash
# Export the Transact mutants (match/Mutants/Transact.lean) with CLean's backend, using the circuit's built oleans plus the scratch module
# match/work/proof-scratch (PP.Mutants.TransactVC and TransactFlagsDefs compiled there).
# usage: match-lean-mutants-transact.sh <outdir> <N> <M> [names..]     default names: honest leaftag depth6 range128 inherit perlabel tokencons
set -uo pipefail
HERE=$(cd "$(dirname "$0")/.." && pwd); OUT=$1; N=$2; M=$3; shift 3
export PATH=$HOME/.elan/bin:$PATH
B=$HERE/match/work/proof-scratch/.lake/build/lib/lean
export LEAN_PATH="$B:$(cat "$HERE/match/work/proof-scratch/leanpath.txt")"
OUT=$(mkdir -p "$OUT" && cd "$OUT" && pwd); cd "$HERE"
for n in ${@:-honest leaftag depth6 range128 inherit perlabel tokencons}; do
  lean --run "$HERE/match/Mutants/Transact.lean" "$n" "$N" "$M" "$OUT/$n" 2>&1 | tail -1
done
