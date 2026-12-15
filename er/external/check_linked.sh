#!/bin/sh
# Use the ArithmeticReplay.olean just produced by external/link.sh.
set -eu
work=$(cd "${1:?provide the work directory of external/link.sh}" && pwd)
cd "$(dirname "$0")/.."
test -f "$work/ArithmeticReplay.olean"
ulimit -s 65520 || true
export LEAN_PATH="$(lake env printenv LEAN_PATH):$work"
lean -DautoImplicit=false -R external -o "$work/Linked.olean" external/Linked.lean > "$work/linked.log" || {
  cat "$work/linked.log"
  exit 1
}
cat "$work/linked.log"
for theorem in w823025.w765667 ER.integerER_of_familyInput ER.integerER_of_movingInput; do
  grep -Fxq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work/linked.log"
done
leanchecker -v Linked
