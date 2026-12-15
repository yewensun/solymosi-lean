#!/bin/sh
# Fetch only the pinned project-04 material. Existing archives are verified.
set -eu
cd "$(dirname "$0")/.."
. ./external/workspace.sh
dir="$ER_WORK"
mkdir -p "$dir"
dir=$(cd "$dir" && pwd)
base=https://math.mit.edu/~drew/alpoge-anon-claude
get_checked() {
  file="$dir/${1##*/}"
  if [ ! -e "$file" ]; then
    curl --proto '=https' --proto-redir '=https' -fL --retry 3 -o "$file" "$base/$1"
  fi
  python3 - "$file" "$2" <<'PY'
import hashlib
import pathlib
import sys
p = pathlib.Path(sys.argv[1])
h = hashlib.sha256()
with p.open('rb') as f:
    for b in iter(lambda: f.read(1048576), b''):
        h.update(b)
if h.hexdigest() != sys.argv[2]:
    raise SystemExit(f"Unexpected digest for {p}")
print(f"{h.hexdigest()}  {p.name}")
PY
}
get_checked source/Arithmetic_part5of14.tar.gz 4babb6295a00d8ff4cfefddf096520d65634ef1d2355ed2f6ebe92f8b182b61a
get_checked source/Arithmetic_part6of14.tar.gz a815d8d127bf509d214a280e3ea23ef8b2837ab097872fd6442f25d440bde2cb
get_checked exports/project-04/UniformBombieriLangProved.solution.ndjson.zst 3cefe9a7cff405ba83aaec0d6195a38a68ea755b9199863e532813396a0ddb77
if [ ! -e "$dir/Arithmetic/project-04" ]; then
  tar -xzf "$dir/Arithmetic_part5of14.tar.gz" -C "$dir" Arithmetic/project-04
  tar -xzf "$dir/Arithmetic_part6of14.tar.gz" -C "$dir" Arithmetic/project-04
fi
python3 - "$dir" <<'PY'
from pathlib import Path
import sys
sys.path.insert(0, str(Path("external").resolve()))
from check_project04 import check_sources
check_sources(Path(sys.argv[1]) / "Arithmetic" / "project-04")
PY
