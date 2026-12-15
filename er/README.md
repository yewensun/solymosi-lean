# Elekes–Rónyai over number fields

The main result is Theorem 1.1 of `Elekes-Ronyai.tex`. Read the expanded
[Lean theorem](external/ElekesRonyai.lean) or the
[standalone target](external/Expected.lean), which imports only Mathlib.

For positive integers $d,\ell$ and real $\varepsilon>0$, there is a
$c=c(d,\ell,\varepsilon)>0$ such that

$$
  |F(A,B)| \ge c\, n^{2-\varepsilon}.
$$

Here $F\in\mathbb C[x,y]$ has total degree at most $d$. It has neither
form $P(U(x)+V(y))$ nor $P(U(x)V(y))$, where all three univariate
polynomials are over $\mathbb C$ and constants are allowed. The sets
$A,B$ both have size $n\ge1$ and lie in one field
$K\subset\mathbb C$ of degree at most $\ell$ over $\mathbb Q$.
The coefficient field of $F$ need not be $K$. There are no height
bounds. Both $F$ and $K$ are quantified after the choice of $c$.

The positive-size convention makes the expression meaningful for the
entire range of $\varepsilon$, including $\varepsilon=2$. The
[sharpness result](ER/Sharp.lean) uses $F=x(x+y)$ and integer sets to
rule out a uniform positive multiple of $n^2$.

## Entry points

| Declaration | Content |
| --- | --- |
| `ER.elekes_ronyai` | Full statement with both exceptional representations expanded |
| `ER.numberFieldER : ER.NumberFieldER` | The same theorem via the [named proposition](ER/NF/Statement.lean) |
| `ER.numberFieldMovingInput : ER.NF.MovingInput` | Moving complex coefficient families |
| `ER.movingInput : ER.MovingInput` | Original moving-family target |
| `ER.integerER : ER.IntegerER` | Integer sets, real polynomial and real exceptional forms |
| `ER.integerER_via_moving` | A second derivation of the integer corollary through the original moving-family target |

All six proofs are in [external/ElekesRonyai.lean](external/ElekesRonyai.lean).
The arithmetic and geometric inputs are supplied there. The
[ordinary Lake entry point](ER.lean) imports all local modules. It
keeps the arithmetic export separate so that incremental development
does not require loading that large file. The external compilation
step is needed to check the final declarations.

## Reproduce the checks

Use a new directory with the supplied Lake manifest. The build needs
elan, Lean 4.34.1, the Lean 4.36.0 export reader, Python 3, Git, curl,
tar, zstd and a C compiler. The reader source from Lean 4.36.0 is compiled
with Lean 4.34.1. All theorem checks use Lean 4.34.1. Allow several GB
for the arithmetic files in addition to the Lake dependencies, substantial
RAM and a long run for kernel replay. Run from this directory.

```sh
export ER_WORK="$PWD/.lake/upstream"
elan toolchain install leanprover/lean4:v4.34.1
elan toolchain install leanprover/lean4:v4.36.0
lake exe cache get
./external/fetch.sh
./verify.sh rebuild
```

The fetch step retrieves two source archives and the compressed proof
export, checks all three hashes, and verifies the extracted source tree,
toolchain, dependency revisions and statement. To work offline with
these inputs already available, set `ER_WORK` to the directory containing
`Arithmetic/project-04` and `UniformBombieriLangProved.solution.ndjson.zst`.
Set `ER_LINK` to change the replay directory from `$ER_WORK/link`.

- `./verify.sh local` builds the local development, audits its declarations
  and runs Lean's module checker on `ER` and `Statements`.
- `./verify.sh` additionally builds the external proof and runs the final
  kernel check. It reuses a local arithmetic replay if available.
- `./verify.sh rebuild` reconstructs even the arithmetic replay. It needs
  a writable scratch directory and can overwrite prior build products.
- `./external/recheck.sh` repeats the last step on compiled modules.
  It replays the transitive dependencies of the listed theorems and the
  standalone target from an empty kernel environment, then checks both
  main proof terms against that target.
- After the full build, `./geo ElekesRonyai` prints the expanded statement
  and the axiom reports again.

## Proof map

| Manuscript | Main Lean files |
| --- | --- |
| Section 1, exceptions, composition and field | [Statement](ER/NF/Statement.lean), [Outer](ER/NF/Outer.lean), [Descent](ER/Descent.lean), [Integer](ER/NF/Integer.lean) |
| Section 2, bounded-degree field points | [Cover](ER/NF/Cover.lean), [Boundary](ER/NF/Boundary.lean), [Dominates](ER/Dominates.lean) |
| Section 3, uniform families, networks and specialization | [Families](ER/NF/Families.lean), [Uniform](ER/NF/Uniform.lean), [Network](ER/NF/Network.lean), [Fixed](ER/NF/Fixed.lean), [SeriesBoundary](ER/SeriesBoundary.lean), [VertexSpecialization](ER/VertexSpecialization.lean) |
| Section 4, alternating critical points | [AltFamily](ER/AltFamily.lean), [AltLayout](ER/AltLayout.lean), [AltMinor](ER/AltMinor.lean), [AltEstimate](ER/AltEstimate.lean), [AltGeometry](ER/AltGeometry.lean) |
| Section 5, row collisions and classification | [SeparatedDirections](ER/SeparatedDirections.lean), [GeometricRows](ER/GeometricRows.lean), [RowCollision](ER/RowCollision.lean), [PlaneMatching](ER/PlaneMatching.lean) |
| Section 6, single binomial | [BinomialCharge](ER/BinomialCharge.lean), [RectBinomial](ER/RectBinomial.lean) |
| Section 7, two binomials | [DoubleWeights](ER/DoubleWeights.lean), [DoubleGrid](ER/DoubleGrid.lean), [LevelGenerators](ER/LevelGenerators.lean) |
| Section 8, degeneration and conclusion | [FormIGrid](ER/FormIGrid.lean), [FormIILimit](ER/FormIILimit.lean), [ShapeGrid](ER/ShapeGrid.lean), [ElekesRonyai](external/ElekesRonyai.lean) |

The formal proof follows the mathematical alternatives of the manuscript.
It replaces analytic volume estimates by determinant and discrete valuation
inequalities. For row collisions it obtains forms on a suitable component
by interpolation and transfers the result to the original field. A formal
power series lift at a nonzero minor implements the specialization step.
These are proofs of the stated result and do not assert every intermediate
claim in the manuscript in its original form.

## Arithmetic source and verification scope

Levent Alpöge, Anonymous and Claude supplied the Uniform Bombieri–Lang
development in project 04. The counting proof uses the Lang cover
component of `UniformBombieriLang.Statement`. It sets the transcendence
set to the empty set and uses the field-degree bound for the two input
sets. The proof also uses project-04 geometric results. Five auxiliary
source modules are generated locally from the pinned project by
[derive_geometry.py](external/derive_geometry.py), including a
generalization to other ultrafilter index types.

The statement in [Statements](Statements/UniformBombieriLang.lean)
is byte-identical to the upstream file. The large exports and source
archives are kept outside this source bundle. See the
[MIT project-04 verification report](https://math.mit.edu/~drew/alpoge-anon-claude/project-04/index.html#UniformBombieriLangProved)
and [provenance details](external/README.md). The upstream report concerns
the arithmetic project. Checks of this Elekes–Rónyai proof are local.

The trusted checker here is Lean's kernel. The module checker, arithmetic
export replay and [dependency replay](external/Recheck.lean) all use that
kernel. The expected axiom set is `propext`, `Classical.choice` and
`Quot.sound`. The last replay concerns the declarations used in the
selected proof terms, including their Lean and Mathlib dependencies.
It does not enumerate every unused Mathlib theorem.

## Checking correspondence to the manuscript

The reference file is identified by [its SHA-256 digest](audit/manuscript.sha256).
Theorem 1.1 is stated at lines 100–110 of that version, with the
exceptions defined just above it. The Lean statement takes $n$ to
be the cardinality of $A$ and equates it to the cardinality of $B$.
The intermediate field is a subfield of the complex numbers equipped
with its inclusion of the rationals. Its vector space dimension over
the rationals gives the field degree.

For a convenient review, start with [the printed theorem](audit/theorem.log).
The last two checks in the empty-environment replay ask Lean to use
`ER.elekes_ronyai` and `ER.numberFieldER` directly as proofs of the
[independently typed statement](external/Expected.lean). In particular,
an outstanding arithmetic or geometric premise on either theorem would
make this check fail.

## Local verification record

- [Input integrity](audit/inputs.log) and [the arithmetic kernel replay](audit/arith.log).
- [Local declaration audit](audit/proofs.log), [module-by-module replay](audit/replay.log)
  and [source scan](audit/source.log).
- [Expanded final theorem and axiom reports](audit/theorem.log).
- [Empty-kernel dependency replay](audit/empty-kernel.log), including both checks against
  `ExpectedNumberFieldBound`. The recorded run checked 216,015 declarations.
- [Clean source build](audit/build.log) and [external module replay](audit/external-replay.log).
  The clean build starts from the packaged ER sources with the pinned Lake
  dependency cache and the previously replayed arithmetic module available.

The archive includes a SHA-256 manifest of its contents. To check it in
the extracted project, run `shasum -a 256 -c MANIFEST.sha256`.
