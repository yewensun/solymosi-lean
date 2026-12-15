#!/bin/sh
# Rebuild every local module. The full check also replays the proof closure
# in an initially empty environment using the Lean kernel.
set -eu
cd "$(dirname "$0")"
mode=${1:-full}
case "$mode" in
  full|build|modules) ;;
  *) echo "Usage: ./verify.sh [full|build|modules]" >&2; exit 2 ;;
esac
ulimit -s 65520 || true
test "$(lean --short-version)" = 4.34.1
python3 build.py
if [ "$mode" = build ]; then exit 0; fi
export LEAN_PATH="$PWD/.build:$(cat .build/lean_path)"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
leanchecker -v Solymosi Targets Audit
if [ "$mode" = full ]; then ./replay.sh; fi
