"""Compile the full Solymosi source tree in dependency order with Lean 4.34.1."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import os
import re
import subprocess

root = Path(__file__).resolve().parent
os.chdir(root)
files = [*sorted(Path("Solymosi").glob("*.lean")), Path("Solymosi.lean"),
         Path("Targets.lean"), Path("Audit.lean")]
modules = {".".join(p.with_suffix("").parts): p for p in files}
imports = {}
for mod, path in modules.items():
    src = path.read_text(encoding="utf-8")
    if re.search(r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool|ofReduceNat|unsafe|axiom)\b", src):
        raise SystemExit(f"Forbidden declaration, tactic or placeholder in {path}")
    if re.search(r"(?m)^\s*(?:private\s+|protected\s+|noncomputable\s+)*axioms\b", src):
        raise SystemExit(f"Unexpected axioms in {path}")
    deps = re.findall(r"(?m)^import\s+([.\w]+)", src)
    imports[mod] = {m for m in deps if m in modules}
    if mod == 'Targets' and deps != ['Mathlib']:
        raise SystemExit("The independent targets may import only Mathlib")
    for name in deps:
        if name.startswith("Solymosi") and name not in modules:
            raise SystemExit(f"Missing source for {name}")

stack, seen = ["Audit"], set()
while stack:
    m = stack.pop()
    if m not in seen:
        seen.add(m)
        stack.extend(imports[m])
if seen != set(modules):
    raise SystemExit(f"Unreachable modules: {sorted(set(modules)-seen)}")
print(f"Source check passed for {len(files)} files including the independent targets and audit.",flush=True)
subprocess.run(["./sl", "--refresh"], check=True)

def build(mod):
    proc = subprocess.run(["./sl", str(modules[mod])], stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True)
    if proc.returncode:
        raise SystemExit(f"{mod} failed\n{proc.stdout}")
    if mod == "Audit":
        roots = re.findall(r"(?m)^#print axioms (\S+)", modules[mod].read_text())
        if not roots:
            raise SystemExit("Empty axiom audit")
        for name in roots:
            expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if expected not in proc.stdout.splitlines():
                raise SystemExit(f"Axiom audit failed for {name}\n{proc.stdout}")
    return proc.stdout

done = set()
with ThreadPoolExecutor(max_workers=int(os.environ.get("JOBS", "3"))) as pool:
    while len(done) < len(modules):
        ready = sorted(m for m, deps in imports.items() if m not in done and deps <= done)
        if not ready:
            raise SystemExit("Cyclic imports")
        jobs = {pool.submit(build, m): m for m in ready}
        for job in as_completed(jobs):
            out = job.result()
            m = jobs[job]
            done.add(m)
            print(f"[{len(done)}/{len(modules)}] {m}", flush=True)
            if out:
                print(out,end="",flush=True)
