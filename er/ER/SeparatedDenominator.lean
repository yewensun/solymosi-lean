import ER.SeparatedReduction

/-!
# Descent for a row with two distinguished roots

Suppose the two roots are gamma + u P/D and gamma + w P/D with P,D
coprime. Evaluating the row at gamma proves that D to the full row degree
divides the leading coefficient. This clears all denominators at once.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {G : Biv K} {x α β : L} {γ u w : K} {P B : K[X]} {n m : ℕ}

/-- A fixed argument of the row is a polynomial in the parameter. -/
theorem eval_at_constant (G : Biv K) (γ : K) (x : L) :
    (specializeY G x).eval (algebraMap K L γ) =
      aeval x (MvPolynomial.aeval ![X,C γ] G) := by
  rw [eval_specializeY]
  induction G using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_eq]
  | add P Q hp hq => simp [hp,hq]
  | mul_X P i hp => fin_cases i <;> simp [hp]

/-- Write the common parameter as a fraction in lowest terms. -/
theorem reduce_fraction {t : L} (ht : ∃ A B : K[X],
    aeval x B ≠ 0 ∧ t * aeval x B = aeval x A) :
    ∃ P B : K[X], IsCoprime B P ∧ aeval x B ≠ 0 ∧ t * aeval x B = aeval x P := by
  obtain ⟨A,D,hD,he⟩ := ht
  let := UniqueFactorizationMonoid.toGCDMonoid K[X]
  obtain ⟨B,P,hB,hP,hU⟩ := extract_gcd D A
  have hbp : IsRelPrime B P := fun _ h₁ h₂ =>
    isUnit_of_dvd_one ((dvd_gcd h₁ h₂).trans hU.dvd)
  rw [hB,map_mul] at hD
  refine ⟨P,B,isRelPrime_iff_isCoprime.mp hbp,right_ne_zero_of_mul hD,?_⟩
  conv_rhs at he => rw [hP, map_mul]
  conv_lhs at he => rw [hB, map_mul]
  apply mul_left_cancel₀ (left_ne_zero_of_mul hD)
  rw [← he]
  ring

/-- A linear factor in the original coefficient ring. -/
noncomputable def lineFactor (γ u : K) (B P : K[X]) : Biv K :=
  xp B * (MvPolynomial.X 1 - MvPolynomial.C γ) - MvPolynomial.C u * xp P

theorem specialize_lineFactor
    (ha : aeval x B * (α - algebraMap K L γ) = algebraMap K L u * aeval x P) :
    specializeY (lineFactor γ u B P) x = C (aeval x B) * (X - C α) := by
  have hX : specializeY (MvPolynomial.X 1 : Biv K) x = X := by simp [specializeY]
  rw [lineFactor, specializeY_sub, specializeY_mul, specializeY_sub, specializeY_mul,
    specializeY_C, specializeY_C, specializeY_xp_base, specializeY_xp_base, hX]
  have h := congrArg C ha
  rw [map_mul,map_mul,map_sub] at h
  linear_combination h

theorem shifted_power (d p α γ u : L) (n : ℕ) (ha : d * (α - γ) = u * p) :
    d ^ n * (γ - α) ^ n = (-u) ^ n * p ^ n := by
  rw [← mul_pow, ← mul_pow]
  congr 1
  linear_combination -ha

variable [CharZero K]

omit [CharZero K] in
theorem denominator_dvd (hx : Transcendental K x) (hu : u ≠ 0) (hw : w ≠ 0)
    (hbp : IsCoprime B P)
    (ha : aeval x B * (α - algebraMap K L γ) = algebraMap K L u * aeval x P)
    (hb : aeval x B * (β - algebraMap K L γ) = algebraMap K L w * aeval x P)
    {A : K[X]} (he : specializeY G x = C (aeval x A) * (X-C α)^n * (X-C β)^m) :
    B^(n+m) ∣ A := by
  let T := MvPolynomial.aeval ![X,C γ] G
  have hh : B^(n+m) * T = A * (C (-u)^n * C (-w)^m) * P^(n+m) := by
    apply transcendental_iff_injective.mp hx
    unfold T
    rw [map_mul, map_pow, ← eval_at_constant, he, eval_mul, eval_mul, eval_C,
      eval_pow, eval_pow, eval_sub, eval_sub, eval_X, eval_C, eval_C,
      map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, aeval_C, aeval_C,
      map_neg, map_neg, pow_add, pow_add]
    calc
      _ = aeval x A * ((aeval x B)^n * (algebraMap K L γ - α)^n) *
            ((aeval x B)^m * (algebraMap K L γ - β)^m) := by ring
      _ = _ := by rw [shifted_power _ _ _ _ _ n ha, shifted_power _ _ _ _ _ m hb]; ring
  have hunit : IsUnit (C (-u)^n * C (-w)^m) :=
    ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hu))).pow n).mul
      ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hw))).pow m)
  apply hunit.dvd_mul_right.mp
  apply (hbp.pow (m := n+m) (n := n+m)).dvd_of_dvd_mul_right
  exact ⟨T,hh.symm⟩

theorem descend_two_factors (hx : Transcendental K x) (hu : u ≠ 0) (hw : w ≠ 0)
    (hbp : IsCoprime B P)
    (ha : aeval x B * (α - algebraMap K L γ) = algebraMap K L u * aeval x P)
    (hb : aeval x B * (β - algebraMap K L γ) = algebraMap K L w * aeval x P)
    {r : L} (he : specializeY G x = C r * (X-C α)^n * (X-C β)^m) :
    ∃ R : K[X], G = xp R * lineFactor γ u B P ^ n * lineFactor γ w B P ^ m := by
  let A := top (flip G)
  have hr : aeval x A = r := by
    have hi : Function.Injective (aeval x : K[X] →ₐ[K] L).toRingHom :=
      transcendental_iff_injective.mp hx
    have ht : (specializeY G x).leadingCoeff = aeval x A :=
      leadingCoeff_map_of_injective hi _
    rw [← ht,he,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_pow,
      leadingCoeff_X_sub_C,leadingCoeff_X_sub_C,leadingCoeff_C,one_pow,one_pow,mul_one,mul_one]
  rw [← hr] at he
  obtain ⟨R,hR⟩ := denominator_dvd hx hu hw hbp ha hb he
  refine ⟨R,specializeY_injective hx ?_⟩
  change specializeY G x = specializeY (_ * _ * _) x
  rw [he,hR,map_mul,map_pow,specializeY_mul,specializeY_mul,specializeY_pow,
    specializeY_pow,specializeY_xp_base,specialize_lineFactor ha,specialize_lineFactor hb,
    map_mul,map_pow,pow_add,mul_pow,mul_pow]
  ring

end ER.Separated
