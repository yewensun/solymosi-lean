#!/bin/sh
# Verify the connections to the arithmetic replay and audit the complete theorem.
set -eu
cd "$(dirname "$0")/.."
. ./external/workspace.sh
work="$ER_WORK"
gen="$PWD/.lake/geo"
test -s "$ER_LINK/ArithmeticReplay.olean" || {
  echo "Missing ArithmeticReplay.olean. See external/link.sh." >&2
  exit 1
}
mkdir -p "$gen"
ulimit -s 65520 || true
python3 external/derive_geometry.py "$work/Arithmetic/project-04"
python3 external/source_audit.py --generated
mods='GeoUltra GeoIdeal GeoLift GeoLimit GeoSpecial Geometry Limit Absolute Strict Descent Fixed Cases NumberField Expected ElekesRonyai'
# These are literal module names, in dependency order.
./geo $mods > "$gen/compiled.log" 2>&1 || { cat "$gen/compiled.log"; exit 1; }
cat "$gen/compiled.log"
for t in w823025.w765667 ER.geometry ER.numberFieldMovingInput ER.numberFieldER \
    ER.elekes_ronyai ER.movingInput ER.integerER ER.integerER_via_moving; do
  grep -Fxq "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$gen/compiled.log"
done
export LEAN_PATH="$gen:$ER_LINK:$(lake env printenv LEAN_PATH)"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
leanchecker -v $mods > "$gen/checked.log" 2>&1 || { cat "$gen/checked.log"; exit 1; }
cat "$gen/checked.log"
