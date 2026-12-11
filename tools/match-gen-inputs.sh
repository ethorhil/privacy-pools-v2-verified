#!/usr/bin/env bash
# usage: match-gen-inputs.sh <circuit> <count> <seed> <outdir>   (see match-gen-inputs.ts)
set -euo pipefail
HERE=$(cd "$(dirname "$0")/.." && pwd)
G=$HERE/match/work/gen; mkdir -p "$G"
cp "${UPSTREAM:-$HERE/upstream}/privacy-pools-v2-monorepo/packages/circuits/test/common/index.ts" "$G/common.ts"
cp "$HERE/tools/match-gen-inputs.ts" "$G/gen.mts"
[ -e "$G/node_modules" ] || ln -s "$HERE/match/work/deps/node_modules" "$G/node_modules"
echo "{\"type\":\"module\"}" > "$G/package.json"
mkdir -p "$4"; OUT=$(cd "$4" && pwd)
cd "$G" && ./node_modules/.bin/tsx gen.mts "$1" "$2" "$3" "$OUT"
