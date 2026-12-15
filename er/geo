#!/bin/sh
# Compile the shared geometry and the final checked entry points.
set -eu
cd "$(dirname "$0")"
. ./external/workspace.sh
work="$ER_LINK"
gen="$PWD/.lake/geo"
mkdir -p "$gen"
export LEAN_PATH="$gen:$work:$(lake env printenv LEAN_PATH)"
ulimit -s 65520 || true
for m in "$@"; do
  case "$m" in
    GeoUltra|GeoIdeal|GeoLift|GeoLimit|GeoSpecial) src=$gen ;;
    *) src="$PWD/external" ;;
  esac
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 \
    -R "$src" -o "$gen/$m.olean" "$src/$m.lean"
done
