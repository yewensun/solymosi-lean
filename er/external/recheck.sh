#!/bin/sh
# The default mode checks the selected proof closure over an empty kernel.
set -eu
cd "$(dirname "$0")/.."
. ./external/workspace.sh
work="$ER_LINK"
gen="$PWD/.lake/geo"
test -s "$gen/ElekesRonyai.olean"
test -s "$gen/Expected.olean"
ulimit -s 65520 || true
export LEAN_PATH="$gen:$work:$(lake env printenv LEAN_PATH)"
lean -R external -c "$gen/Recheck.c" external/Recheck.lean
leanc -O3 -o "$gen/recheck" "$gen/Recheck.c"
"$gen/recheck" --empty
