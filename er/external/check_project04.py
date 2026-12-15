"""Check the original project-04 interface, optionally linking its built proof."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile


FORMAL = Path(__file__).resolve().parents[1]
WORK = Path(os.environ.get("ER_WORK", FORMAL / "../../../tmp/er_external")).resolve()
DEFAULT_PROJECT = WORK / "Arithmetic" / "project-04"
SOURCE_DIGEST = "4fc6a256f96db1dae63009366436f6d0ba710fcde8662d84ca1acbde0206aa8c"
ARITHMETIC = "Statements/UniformBombieriLang"
PROOF = ARITHMETIC + "Proved"
EXPECTED = "w823025.w765667"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def revisions(root):
    manifest = json.loads((root / "lake-manifest.json").read_text())
    return {p["name"]: p["rev"] for p in manifest["packages"]}


def check_sources(project):
    # Computed from the project-04 subtree of the two SHA-checked MIT archives.
    entries = list(project.glob("src/**/*.lean"))
    entries.extend(project / name for name in ["lakefile.toml", "lake-manifest.json", "lean-toolchain"])
    digest = hashlib.sha256()
    for path in sorted(entries, key=lambda p: p.as_posix()):
        require(path.is_file(), f"Missing project source: {path}")
        digest.update(path.relative_to(project).as_posix().encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    require(digest.hexdigest() == SOURCE_DIGEST, "The project-04 source digest differs.")
    require(revisions(project) == revisions(FORMAL), "Dependency revisions differ.")
    require((project / "lean-toolchain").read_bytes() == (FORMAL / "lean-toolchain").read_bytes(),
            "Toolchain pins differ.")
    original = (project / "src" / (ARITHMETIC + ".lean")).read_bytes()
    local = (FORMAL / (ARITHMETIC + ".lean")).read_bytes()
    require(local == original, "Local statement is not byte-for-byte identical.")
    target = (project / "src" / (PROOF + ".lean")).read_text()
    require(f"theorem {EXPECTED} : UniformBombieriLang.Statement :=" in target,
            "Expected theorem missing from the original proof source.")
    print(f"Verified the digest of {len(entries)} source files, dependency pins and statement.",
          flush=True)


def check_lean(project, scratch, link, replay):
    require("LEAN_PATH" in os.environ, "Run this script with ./runlake env python3.")
    version = subprocess.check_output(["lean", "--short-version"], text=True).strip()
    require(version == "4.34.1", f"Unexpected Lean version: {version}")
    env = os.environ.copy()
    paths = [str(scratch)]
    if link:
        library = project / ".lake" / "build" / "lib" / "lean"
        require((library / "P" / "M99965.olean").is_file(),
                "Build +Statements.UniformBombieriLangProved:olean in project-04 first.")
        paths.append(str(library))
    # Exclude the local project build directory so old statement and client
    # artifacts cannot satisfy the imports in this check.
    old_build = FORMAL / ".lake" / "build" / "lib" / "lean"
    paths.extend(p for p in env["LEAN_PATH"].split(os.pathsep)
                 if p and Path(p).resolve() != old_build)
    env["LEAN_PATH"] = os.pathsep.join(paths)

    def compile_module(root, module, *options):
        output = scratch / (module + ".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        cmd = ["lean", "-R", str(root), "-DautoImplicit=false", *options,
               "-o", str(output), str(root / (module + ".lean"))]
        result = subprocess.run(cmd, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        return result.stdout

    # Compile the statement and both clients afresh in the same module environment.
    options = ("-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3")
    compile_module(project / "src", ARITHMETIC, *options)
    compile_module(FORMAL, "ER/Cover")
    compile_module(FORMAL, "ER/Boundary")
    if link:
        # The original entry module imports P.M99965 from the prior external build.
        compile_module(project / "src", PROOF, *options)
    header = "import ER.Boundary\n"
    binder = "(u : UniformBombieriLang.Statement)"
    theorem = "ER.conditional_boundary"
    argument = "u"
    if link:
        header += "import Statements.UniformBombieriLangProved\n"
        header += f"#check ({EXPECTED} : UniformBombieriLang.Statement)\n#print axioms {EXPECTED}\n"
        binder, theorem, argument = "", "ER.linked_boundary", EXPECTED
    application = f"@ER.count_boundary T β inst {argument}"
    client = header + f"""
theorem {theorem} {binder} {{T β : Type}} [inst : DecidableEq β] :
    type_of% ({application}) := {application}
#print axioms {theorem}
"""
    (scratch / "AuditProject04.lean").write_text(client)
    log = compile_module(scratch, "AuditProject04")
    for name in [theorem] + ([EXPECTED] if link else []):
        expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        require(expected in log.splitlines(), f"Unexpected axiom report for {name}.")
    if replay:
        subprocess.run(["leanchecker", "--fresh", "AuditProject04"], env=env, check=True)
        print("Fresh kernel replay of the linked module completed.")
    elif link:
        print("Linked project-04 via its compiled dependencies. No fresh kernel replay.")
    else:
        print("Checked the conditional client only. The external proof was not compiled or replayed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", nargs="?", type=Path, default=DEFAULT_PROJECT)
    parser.add_argument("--link", action="store_true", help="use a built project-04")
    parser.add_argument("--fresh", action="store_true", help="link and replay all dependencies")
    args = parser.parse_args()
    project = args.project.resolve()
    check_sources(project)
    with tempfile.TemporaryDirectory(prefix="er-check-") as directory:
        check_lean(project, Path(directory), args.link or args.fresh, args.fresh)


if __name__ == "__main__":
    main()
