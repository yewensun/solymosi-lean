import ER.SeparatedMotion

/-!
# Multiplicity above a transcendental parameter

Over a transcendental first coordinate, an irreducible polynomial meeting
the fiber cuts it simply. The irreducible polynomial does not divide its
nonzero Y-derivative. The generic-point test then makes that derivative
nonzero at the selected root. Multiplicity in an arbitrary product is
therefore exactly the exponent of this irreducible factor.
-/

namespace ER.Separated

open Polynomial
open MvPolynomial (pderiv)

variable {K L : Type} [Field K] [Field L] [Algebra K L]

@[simp] theorem specializeY_zero (x : L) : specializeY (0 : Biv K) x = 0 := by
  simp [specializeY]

@[simp] theorem specializeY_one (x : L) : specializeY (1 : Biv K) x = 1 := by
  simp [specializeY]

@[simp] theorem specializeY_C (c : K) (x : L) :
    specializeY (MvPolynomial.C c) x = C (algebraMap K L c) := by
  simp [specializeY]

@[simp] theorem specializeY_sub (P Q : Biv K) (x : L) :
    specializeY (P - Q) x = specializeY P x - specializeY Q x := by
  simp [specializeY]

@[simp] theorem specializeY_mul (P Q : Biv K) (x : L) :
    specializeY (P * Q) x = specializeY P x * specializeY Q x := by
  simp [specializeY]

@[simp] theorem specializeY_pow (P : Biv K) (n : ℕ) (x : L) :
    specializeY (P ^ n) x = specializeY P x ^ n := by
  simp [specializeY]

variable [CharZero K] {P F A : Biv K} {x y : L} {n : ℕ}

theorem specializeY_ne_zero (hx : Transcendental K x) (hp : P ≠ 0) :
    specializeY P x ≠ 0 := by
  intro h
  exact hp (specializeY_injective hx (h.trans (specializeY_zero x).symm))

/-- At every point over transcendental x, a vanishing irreducible factor
has a nonzero partial derivative in the other variable. -/
theorem generic_derivative_ne (hx : Transcendental K x) (hp : Irreducible P)
    (hz : MvPolynomial.aeval ![x,y] P = 0) :
    (derivative (specializeY P x)).eval y ≠ 0 := by
  rw [derivative_specializeY, eval_specializeY]
  intro he
  obtain ⟨Q,hQ⟩ := (generic_point hx hp hz _).mp he
  have hn := y_partial_ne hx hp.ne_zero hz
  have hd := pderiv_degree_lt 1 hn
  rw [hQ] at hn
  rw [hQ, MvPolynomial.degreeOf_mul_eq hp.ne_zero (right_ne_zero_of_mul hn)] at hd
  omega

theorem generic_simple (hx : Transcendental K x) (hp : Irreducible P)
    (hz : MvPolynomial.aeval ![x,y] P = 0) :
    rootMultiplicity y (specializeY P x) = 1 := by
  have hne := specializeY_ne_zero hx hp.ne_zero
  have hr : (specializeY P x).IsRoot y := by rw [IsRoot.def, eval_specializeY, hz]
  have hpos := (rootMultiplicity_pos hne).mpr hr
  have hle : ¬ 1 < rootMultiplicity y (specializeY P x) := by
    intro h
    exact generic_derivative_ne hx hp hz ((one_lt_rootMultiplicity_iff_isRoot hne).mp h).2
  omega

/-- The residual factor is nonvanishing and the selected irreducible
factor contributes one to the root multiplicity per copy. -/
theorem generic_multiplicity (hx : Transcendental K x) (hp : Irreducible P)
    (hz : MvPolynomial.aeval ![x,y] P = 0) (ha : ¬ P ∣ A) (he : F = P^n * A) :
    Polynomial.rootMultiplicity y (specializeY F x) = n := by
  have hav : ¬ (specializeY A x).IsRoot y := by
    rw [IsRoot.def, eval_specializeY, generic_point hx hp hz A]
    exact ha
  have hA : A ≠ 0 := by intro h; apply ha; rw [h]; exact dvd_zero _
  have hAn := specializeY_ne_zero hx hA
  have hPn := specializeY_ne_zero hx hp.ne_zero
  have hpow (k : ℕ) : rootMultiplicity y (specializeY P x ^ k) = k := by
    induction k with
    | zero => rw [pow_zero, ← C_1, rootMultiplicity_C]
    | succ k ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hPn) hPn), ih,
        generic_simple hx hp hz]
  rw [he, specializeY_mul, specializeY_pow,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hPn) hAn), hpow,
    rootMultiplicity_eq_zero hav, add_zero]

end ER.Separated
