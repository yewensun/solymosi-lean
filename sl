#!/bin/sh
# Compile individual modules after their imports have been built.
set -eu
cd "$(dirname "$0")"
here="$PWD"
if [ -d "$here/er" ]; then
  default_er="$here/er"
else
  default_er="$here/../elekes_20261214/formal"
fi
erroot=${ER_ROOT:-"$default_er"}
mkdir -p .build
if [ ! -s "$here/.build/lean_path" ] || [ "${1:-}" = "--refresh" ]; then
  (cd "$erroot"
   . ./external/workspace.sh
   test -s "$PWD/.lake/geo/ElekesRonyai.olean" || {
     echo "Build ElekesRonyai in $PWD first. See README.md." >&2
     exit 1
   }
   test -s "$ER_LINK/ArithmeticReplay.olean" || {
     echo "ArithmeticReplay.olean is missing. Check ER_WORK and ER_LINK." >&2
     exit 1
   }
   deps=$(lake env printenv LEAN_PATH)
   echo "$PWD/.lake/geo:$ER_LINK:$deps") > "$here/.build/path.$$"
  mv "$here/.build/path.$$" "$here/.build/lean_path"
fi
if [ "${1:-}" = "--refresh" ]; then exit 0; fi
export LEAN_PATH="$here/.build:$(cat "$here/.build/lean_path")"
ulimit -s 65520 || true
for path in "$@"; do
  mod="${path%.lean}"
  mkdir -p ".build/$(dirname "$mod")"
  lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -R . -o ".build/$mod.olean" "$mod.lean"
done
