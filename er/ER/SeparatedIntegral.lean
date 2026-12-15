import ER.SeparatedRoot

/-!
# Descent of a compositional decomposition of a generic row

Over the rational function field K(x), a polynomial R(Y) has a common
denominator in K[x]. If p(R) is in K[x,Y] for a nonconstant p over K,
then R is integral over K[x,Y]. Integral closedness removes the denominator
and descends the composition to a bivariate polynomial identity.
-/

namespace ER.Separated

open Polynomial

section Integral

variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
  [Algebra A B]

/-- A fraction of elements of an integrally closed domain that is integral
over that domain belongs to it, even when viewed in a larger domain. -/
private theorem descend_fraction [IsIntegrallyClosed A]
    (hi : Function.Injective (algebraMap A B)) {z : B} (hz : IsIntegral A z)
    {a b : A} (hb : algebraMap A B b ≠ 0) (he : z * algebraMap A B b = algebraMap A B a) :
    ∃ g : A, algebraMap A B g = z := by
  let j := algebraMap B (FractionRing B)
  have hj : Function.Injective j := IsFractionRing.injective B _
  have hj' : Function.Injective (Algebra.ofId A (FractionRing B)) := by
    intro r s hrs
    simp only [Algebra.ofId_apply, IsScalarTower.algebraMap_apply A B (FractionRing B)] at hrs
    exact hi (hj hrs)
  let e : FractionRing A →ₐ[A] FractionRing B := IsFractionRing.liftAlgHom hj'
  let t := algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b
  have et : e t = j z := by
    unfold t
    rw [map_div₀, e.commutes, e.commutes, IsScalarTower.algebraMap_apply A B (FractionRing B),
      IsScalarTower.algebraMap_apply A B (FractionRing B), ← he, map_mul, mul_div_cancel_right₀]
    exact (map_ne_zero_iff j hj).mpr hb
  have ht : IsIntegral A t := by
    apply (isIntegral_algHom_iff e e.injective).mp
    rw [et]
    exact hz.map (IsScalarTower.toAlgHom A B (FractionRing B))
  obtain ⟨g,hg⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht
  refine ⟨g, hj ?_⟩
  rw [← et, ← hg, e.commutes, IsScalarTower.algebraMap_apply A B]
  rfl

omit [IsDomain B] in
/-- Normalize the outer polynomial over the ground field to a monic
polynomial. Its value lies in the smaller ring, giving integrality. -/
private theorem integral_of_outer {K : Type} [Field K]
    [Algebra K A] [Algebra K B] [IsScalarTower K A B]
    {p : K[X]} (hp : p.natDegree ≠ 0) {F : A} {z : B}
    (he : algebraMap A B F = aeval z p) : IsIntegral A z := by
  have hp' : p ≠ 0 := by intro h; simp [h] at hp
  apply IsIntegral.of_aeval_monic ((monic_mul_leadingCoeff_inv hp').map (algebraMap K A))
  · rw [natDegree_map, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hp'))]
    exact hp
  · rw [aeval_map_algebraMap, map_mul, aeval_C, ← he, IsScalarTower.algebraMap_apply K A B]
    exact isIntegral_algebraMap.mul isIntegral_algebraMap

end Integral

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : L}

noncomputable def rowMap (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]
    (x : L) : Biv K →ₐ[K] L[X] := MvPolynomial.aeval ![C x, X]

theorem rowMap_eq (F : Biv K) (x : L) : rowMap K x F = specializeY F x := by
  unfold rowMap specializeY
  induction F using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add P Q hP hQ => simp only [map_add, Polynomial.map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.map_mul, hP]
    fin_cases i <;> simp

theorem rowMap_xp (p : K[X]) (x : L) : rowMap K x (xp p) = C (aeval x p) := by
  rw [rowMap_eq, specializeY, flip_xp, row_yp, Polynomial.map_C]
  rfl

theorem rowMap_y (K : Type) [Field K] {L : Type} [Field L] [Algebra K L] (x : L) :
    rowMap K x (MvPolynomial.X 1) = X := by simp [rowMap]

/-- Clear denominators without requiring a choice of coprime numerator
and denominator for the coefficients. -/
theorem row_clear_denominators
    (hgen : ∀ z : L, ∃ a b : K[X], aeval x b ≠ 0 ∧ z * aeval x b = aeval x a)
    (R : L[X]) :
    ∃ A : Biv K, ∃ b : K[X], aeval x b ≠ 0 ∧ R * C (aeval x b) = rowMap K x A := by
  induction R using Polynomial.induction_on' with
  | monomial n z =>
    obtain ⟨a,b,hb,he⟩ := hgen z
    refine ⟨xp a * MvPolynomial.X 1 ^ n, b, hb, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, map_mul, rowMap_xp, map_pow, rowMap_y, ← he, map_mul]
    ring
  | add P Q hP hQ =>
    obtain ⟨A,b,hb,hA⟩ := hP
    obtain ⟨D,c,hc,hD⟩ := hQ
    refine ⟨A * xp c + D * xp b, b * c, ?_, ?_⟩
    · rw [map_mul]
      exact mul_ne_zero hb hc
    · rw [map_add, map_mul, map_mul, map_mul, map_mul, rowMap_xp, rowMap_xp, ← hA, ← hD]
      ring


variable [CharZero K] {F : Biv K}

/-- A nonconstant outer polynomial over K cannot hide denominators in
the inner polynomial over the rational function field K(x). -/
theorem row_inner_polynomial (hx : Transcendental K x)
    (hgen : ∀ z : L, ∃ a b : K[X], aeval x b ≠ 0 ∧ z * aeval x b = aeval x a)
    {p : K[X]} {R : L[X]} (hp : p.natDegree ≠ 0)
    (he : specializeY F x = aeval R p) :
    ∃ G : Biv K, specializeY G x = R := by
  let : Algebra (Biv K) L[X] := (rowMap K x).toRingHom.toAlgebra
  have : IsScalarTower K (Biv K) L[X] :=
    .of_algebraMap_eq (fun c ↦ ((rowMap K x).commutes c).symm)
  have hrow (A : Biv K) : algebraMap (Biv K) L[X] A = specializeY A x := rowMap_eq A x
  have hi : Function.Injective (algebraMap (Biv K) L[X]) := by
    intro A B hAB
    rw [hrow, hrow] at hAB
    exact specializeY_injective hx hAB
  have hint : IsIntegral (Biv K) R := integral_of_outer hp ((hrow F).trans he)
  obtain ⟨A,b,hb,hA⟩ := row_clear_denominators hgen R
  have he' : algebraMap (Biv K) L[X] (xp b) = C (aeval x b) := rowMap_xp b x
  obtain ⟨G,hG⟩ := descend_fraction hi hint (a := A) (b := xp b)
    (by rw [he']; exact C_ne_zero.mpr hb) (by rw [he']; exact hA)
  exact ⟨G, (hrow G).symm.trans hG⟩

/-- Indecomposability of the bivariate polynomial rules out decomposition
of a generic row by a nonlinear outer polynomial over the constant field. -/
theorem indecomp_row (hi : ER.IndecompOver F) (hx : Transcendental K x)
    (hgen : ∀ z : L, ∃ a b : K[X], aeval x b ≠ 0 ∧ z * aeval x b = aeval x a)
    {p : K[X]} {R : L[X]} (he : specializeY F x = aeval R p) :
    p.natDegree ≤ 1 := by
  by_contra! hp
  obtain ⟨G,hG⟩ := row_inner_polynomial hx hgen (by omega : p.natDegree ≠ 0) he
  refine hi ⟨G,p,hp,specializeY_injective hx ?_⟩
  change specializeY F x = specializeY (aeval G p) x
  rw [he, ← hG, ← rowMap_eq, ← rowMap_eq, aeval_algHom_apply]

end ER.Separated
