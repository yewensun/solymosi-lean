# Source this file from the project root.
if [ -z "${ER_WORK:-}" ]; then
  if [ -d "$PWD/../../../tmp/er_external/Arithmetic/project-04" ]; then
    ER_WORK=$(cd "$PWD/../../../tmp/er_external" && pwd)
  else
    ER_WORK="$PWD/.lake/upstream"
  fi
fi
export ER_WORK
export ER_LINK=${ER_LINK:-"$ER_WORK/link"}
