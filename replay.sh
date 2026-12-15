#!/bin/sh
set -eu
cd "$(dirname "$0")"
ulimit -s 65520 || true
export LEAN_PATH="$PWD/.build:$(cat .build/lean_path)"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
lean -R . -c .build/Recheck.c Recheck.lean
leanc -O3 -o .build/recheck .build/Recheck.c
.build/recheck --empty
