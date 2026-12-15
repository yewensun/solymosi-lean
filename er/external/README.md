# Upstream source and arithmetic interface checks

For the full number-field proof use the [project instructions](../README.md).
The checks below are optional ways to inspect the arithmetic component in isolation.
The [main module](ElekesRonyai.lean) also uses the adapted geometry modules.


Run these commands from `research/elekes_20261214/formal`. The ordinary ER build keeps
`u : UniformBombieriLang.Statement` explicit. This check uses the original arithmetic
project in a separate directory and never changes ER or arithmetic source files.

## Interface check

```sh
./runlake env python3 external/check_project04.py
```

The default source directory is `../../../tmp/er_external/Arithmetic/project-04`.
An optional positional argument selects another unpacked copy. The script checks
the source digest, dependency revisions, statement and declaration name. It compiles
the archive's original `Statements.UniformBombieriLang`, then the local `ER.Cover`
and `ER.Boundary`, with the ordinary ER build directory excluded from the Lean
search path. The last module checks the conditional application of
`ER.count_boundary` and its Lean axiom report. Outputs live
in the system temporary directory.

This interface check passed locally with Lean 4.34.1. Its `ER.conditional_boundary`
has an explicit arithmetic hypothesis. The reported axiom dependencies were
`propext`, `Classical.choice` and `Quot.sound`. This check does not verify the
proof of the hypothesis or establish the geometric hypotheses of the count.

## Full source linkage

Building the arithmetic proof is a separate, substantial operation. Use a trusted
copy of the checked sources and an isolated build environment. For the default
layout, the following commands build the upstream target and run the link check.

```sh
(
  cd ../../../tmp/er_external/Arithmetic/project-04 &&
  lake build +Statements.UniformBombieriLangProved:olean
) &&
./runlake env python3 external/check_project04.py --link
```

The link check compiles the original proof entry module against the freshly
compiled statement and the upstream build's imported proof modules. It checks
`w823025.w765667 : UniformBombieriLang.Statement`, specializes `ER.count_boundary`
with that theorem, and checks the axiom reports for both the theorem and
`ER.linked_boundary`. This step relies on the imported compiled dependencies.

For a fresh kernel replay of the entire linked module including those dependencies,
run the following after the same upstream build.

```sh
./runlake env python3 external/check_project04.py --fresh
```

This invokes `leanchecker --fresh AuditProject04` on the compiled Lean module.
The [MIT verification report](https://math.mit.edu/~drew/alpoge-anon-claude/project-04/index.html#UniformBombieriLangProved)
records 6,043 arithmetic modules for the target and describes the stack requirements
for its own checks. The installed Lean 4.34.1 checker takes compiled modules.
MIT used Lean 4.36.0 for the separate NDJSON export check. Full source linkage and the --fresh option are separate from the export workflow described in the project README.

## Source provenance

Only archives [5](https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part5of14.tar.gz)
and [6](https://math.mit.edu/~drew/alpoge-anon-claude/source/Arithmetic_part6of14.tar.gz)
contain project-04. Both were checked against the [MIT SHA-256 list](https://math.mit.edu/~drew/alpoge-anon-claude/source/tarballs.sha256).
To reproduce the extraction, put the two archives in a fresh directory and run
the following there.

```sh
shasum -a 256 -c - <<'END' &&
4babb6295a00d8ff4cfefddf096520d65634ef1d2355ed2f6ebe92f8b182b61a  Arithmetic_part5of14.tar.gz
a815d8d127bf509d214a280e3ea23ef8b2837ab097872fd6442f25d440bde2cb  Arithmetic_part6of14.tar.gz
END
tar -xzf Arithmetic_part5of14.tar.gz Arithmetic/project-04 &&
tar -xzf Arithmetic_part6of14.tar.gz Arithmetic/project-04
```

The script's aggregate digest is computed locally from the extracted project.
It hashes the sorted relative paths of all Lean files under `src`, the Lake
manifest, Lake configuration and toolchain pin, each followed by a zero byte
and the file's raw SHA-256 digest. It excludes build products. The local statement
is checked for byte-for-byte equality with the original.
