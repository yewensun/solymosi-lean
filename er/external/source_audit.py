"""Audit the tracked source set. Kernel replay remains the proof check."""
from pathlib import Path
import re
import sys
import unicodedata

ROOT = Path(__file__).resolve().parents[1]
modules = {
    ".".join(p.relative_to(ROOT).with_suffix("").parts): p
    for p in sorted((ROOT / "ER").rglob("*.lean"))
}
modules["ER"] = ROOT / "ER.lean"
files = list(modules.values()) + [ROOT / "Audit.lean"]
files += sorted((ROOT / "Statements").rglob("*.lean"))
files += sorted((ROOT / "external").glob("*.lean"))
if "--generated" in sys.argv:
    files += [ROOT / ".lake" / "geo" / f"{m}.lean"
              for m in ["GeoUltra", "GeoIdeal", "GeoLift", "GeoLimit", "GeoSpecial"]]
sources = {f: f.read_text(encoding="utf-8") for f in files}
more = [*sorted((ROOT / "external").glob("*.py")), *sorted((ROOT / "external").glob("*.sh")),
        ROOT / "geo", ROOT / "runlake", ROOT / "verify.sh"]
for f in files + more:
    text = f.read_text(encoding="utf-8")
    if any("CJK" in unicodedata.name(c, "") or "IDEOGRAPHIC" in unicodedata.name(c, "")
           for c in set(text) if ord(c) > 127):
        raise SystemExit(f"Unexpected ideograph in {f}")
    if f.suffix == ".lean":
        code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.S)
        if re.search(r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool|ofReduceNat)\b", code):
            raise SystemExit(f"Unexpected placeholder or native decision in {f}")
        if re.search(r"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)*(?:axiom|axioms|unsafe)\b", text):
            raise SystemExit(f"Unexpected declaration in {f}")
seen = set()
pending = ["ER"]
while pending:
    m = pending.pop()
    if m in seen:
        continue
    seen.add(m)
    for name in re.findall(r"(?m)^import\s+(ER(?:\.\w+)+)", sources[modules[m]]):
        pending.append(name)
missing = sorted(set(modules) - seen)
if missing:
    raise SystemExit(f"Modules unreachable from ER.lean: {missing}")
print(f"All {len(modules)-1} ER submodules are reachable from ER.lean.")
print(f"Source scan passed for {len(files)} Lean files and {len(more)} verification scripts.")
