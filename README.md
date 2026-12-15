# Near-quadratic polynomial expansion on a single set

This package proves the statements in Section 1 of the [accompanying paper](paper/Solymosi-near-quadratic-lean.pdf) in Lean 4.34.1. The [expanded theorem](Solymosi.lean) quantifies over complex polynomials. Its positive constant is chosen before the polynomial, the number field and the input set.

For every pair of positive integers $d,\ell$ and every real $\varepsilon>0$, the bound is

$$
|F(A,A)| \ge c(d,\ell,\varepsilon)\, |A|^{2-\varepsilon}.
$$

The set $A$ is a nonempty finite subset of a number field in $\mathbb C$ of degree at most $\ell$. The total degree of $F$ is at most $d$. The two excluded families are $P(aX+bY)$ and $P((X+a)^r(Y+b)^s)$ with $r,s$ positive integers. The coefficients may be arbitrary complex numbers. For polynomials over the input field, both representations descend individually.

## What to read

| Claim | Public theorem | Independent target |
| --- | --- | --- |
| Theorem 1.1 on one set | `Solymosi.solymosi` | `Targets.Diagonal` |
| Descent of both families | `Solymosi.descent`, `Solymosi.linear_map_iff`, `Solymosi.shifted_map_iff` | `Descent`, `LinearForm`, `ShiftedPowers` |
| Rational coefficients and inputs | `Solymosi.rational` | `Rational` |
| Theorem 1.2 for two nonlinear summands | `Solymosi.sums` | `Sums` |
| Theorem 1.2 for products, either factor having two distinct roots | `Solymosi.products` | `Products` |
| Sums and differences of squares in bounded-degree fields | `Solymosi.ruzsa` | `Squares` |
| Sums and differences of integer squares | `Solymosi.integerRuzsa` | `IntegerSquares` |
| Proposition 1.3 for $X^2+Y$ | `Solymosi.Counter.arbitrarily_large`, `degree`, `notExceptional` | `Obstruction`, `DegreeTwo`, `Nonexceptional` |

[Targets.lean](Targets.lean) imports only Mathlib. [Audit.lean](Audit.lean) checks these types and prints the axiom reports. Additional results include `Solymosi.Counter.all_sizes` with constant 8320 for every positive size, and `Solymosi.Counter.no_two_set_bound`, which negates the claimed analogue for independently chosen inputs.

## Proof map

1. [Reduction](Solymosi/Reduction.lean) applies the [number-field Elekes–Rónyai theorem](er/external/ElekesRonyai.lean) outside the two broad separated families. It then bounds the degree losses from the univariate constituents, handles the linear changes of coordinates, and combines the three sharper estimates. This step uses the checked ER result from [Hexagon 2612.02292v2](https://hexagonmath.org/2612.02292v2). Sections 5 and 6 of the paper give a separate mathematical argument. The formal development does not certify that independent route.
2. [Uniform](Solymosi/Uniform.lean) turns estimates on generic histories into uniform number-field estimates. The transfer for sums and products is in [SumModel](Solymosi/SumModel.lean) and [ProductModel](Solymosi/ProductModel.lean).
3. [DoubleSum](Solymosi/DoubleSum.lean) treats two nonlinear summands. [LinearGT](Solymosi/LinearGT.lean) and [Flip](Solymosi/Flip.lean) use the freedom to swap the two roles when the input sets coincide.
4. [Layers](Solymosi/Layers.lean) and [ProductGT](Solymosi/ProductGT.lean) keep both original coordinates throughout. The calculation uses the gate $u(x)v(y)$, so it needs no restriction on the number field of the transformed values. [TwoSet](Solymosi/TwoSet.lean) obtains both estimates and proves symmetry in the product case.
5. [Descent](Solymosi/Descent.lean) and [Forms](Solymosi/Forms.lean) descend the exceptions. [Corollaries](Solymosi/Corollaries.lean) supplies the rational and square-set results. [Counter](Solymosi/Counter.lean) gives the integer obstruction.

The entry point [Solymosi.lean](Solymosi.lean) supplies the proved geometric inputs and the checked arithmetic theorem `w823025.w765667`. The final theorems have no additional conjectural hypotheses. The proof replay checks the entire dependency closure of the selected declarations with Lean's own kernel, starting from an empty environment.

## Reproduction

The source archive contains the ER development, its pinned Lake manifest, acquisition scripts and verification logs. Large external arithmetic proof exports, Mathlib dependencies and compiled build products are excluded. A full rebuild needs the software, disk and memory described in the [ER instructions](er/README.md), including elan, Python 3, Git, curl, tar, zstd and a C compiler. The 4.36.0 toolchain supplies an export reader. Lean 4.34.1 checks the proofs.

Run from the unpacked project root in a fresh directory.

```sh
elan toolchain install leanprover/lean4:v4.34.1
elan toolchain install leanprover/lean4:v4.36.0
export ER_WORK="$PWD/er/.lake/upstream"
(
  cd er
  lake exe cache get
  ./external/fetch.sh
  ./verify.sh rebuild
)
./verify.sh
```

The fetch script checks the source archives, dependencies and arithmetic export against their pinned digests. If a compiled copy of the bundled ER project is already available, set `ER_ROOT` to its absolute path and `ER_WORK` to the directory containing the arithmetic replay under `link/`. Set `ER_LINK` as well if the replay is stored elsewhere. Then run `./verify.sh`. The recorded run reused the matching compiled ER files and arithmetic export. It rebuilt every local proof file from source in a clean directory.

| Command | Check |
| --- | --- |
| `./verify.sh build` | Source checks, dependency-ordered compilation of all local modules, independent statements and axiom audit |
| `./verify.sh modules` | Also run Lean's module checker on every local module |
| `./verify.sh` | Also replay the selected proofs from an empty kernel environment and check the public terms against the independent types |
| `./replay.sh` | Repeat the last step using the already compiled files |
| `./sl Solymosi/TwoSet` | Recompile an individual module after its dependencies have been built |

Set `JOBS=1` for sequential compilation. Set `LEAN_NUM_THREADS` to limit the number of threads for checking. This is a substantial verification run. The default verification scripts stop on the first failed stage.

## Audit records

- [Compilation and axiom reports](audit/build.log)
- [Module replay](audit/modules.log)
- [Empty kernel replay and type comparisons](audit/empty-kernel.log)
- [Upstream input hashes](er/audit/inputs.log) and [arithmetic replay](er/audit/arith.log)
- [Verification source](Recheck.lean) and [source manifest](MANIFEST.sha256)

The allowed axiom names are `propext`, `Classical.choice` and `Quot.sound`. The replay rejects unsafe and partial declarations, missing dependencies and any other axiom in the selected closure. It then checks each paired proof and target by asking the kernel to add a theorem whose body is the proof term and whose type is the corresponding independent target. The module check separately covers the rest of the local development.

