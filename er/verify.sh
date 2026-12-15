#!/bin/sh
# Full verification by default. See README.md for the pinned upstream inputs.
set -eu
cd "$(dirname "$0")"
. ./external/workspace.sh
mode=${1:-full}
case "$mode" in
  local|full|rebuild) ;;
  *) echo "Usage: ./verify.sh [local|full|rebuild]" >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
ulimit -s 65520 || true
test "$(lean --short-version)" = 4.34.1
python3 external/source_audit.py
lake build
lake env lean -DautoImplicit=false Audit.lean
lake env leanchecker -v ER Statements
if [ "$mode" = local ]; then exit 0; fi
if [ "$mode" = rebuild ] || [ ! -s "$ER_LINK/ArithmeticReplay.olean" ]; then
  ./external/link.sh "$ER_WORK/UniformBombieriLangProved.solution.ndjson.zst" "$ER_LINK"
fi
./external/check_geometry.sh
./external/recheck.sh
