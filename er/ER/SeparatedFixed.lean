import ER.SeparatedMotion

/-!
# A row with fixed critical points is affine in a univariate polynomial

At a transcendental first coordinate, every mixed irreducible factor
of the second partial would give a transcendental critical point. Hence
algebraicity of all critical points forces the partial to factor as
U(x) B(y). Integrating in y gives F(x,y) = U(x) Q(y) + V(x) over the
original coefficient field.
-/

namespace ER.Separated

open MvPolynomial (pderiv)
open Polynomial

variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
  {F : Biv K} {x : L}

/-- If the second partial vanishes, only the first variable occurs. -/
theorem xp_of_y_partial_zero (h : pderiv 1 F = 0) :
    ∃ V : K[X], F = xp V := by
  have hd : derivative (row (flip F)) = 0 := by
    rw [← row_dx, flip_Xderiv, h, map_zero, map_zero]
  refine ⟨(row (flip F)).coeff 0, flip_injective (row_injective ?_)⟩
  rw [flip_xp, row_yp]
  exact eq_C_of_derivative_eq_zero hd

/-- The product decomposition of the partial integrates over K itself. -/
theorem affine_of_no_mixed_partial (h : ¬ HasMixed (pderiv 1 F)) :
    ∃ U Q V : K[X], F = xp U * yp Q + xp V := by
  obtain ⟨U,B,hB⟩ := product_of_no_mixed h
  obtain ⟨Q,hQ⟩ := additive_primitive B
  have hd : pderiv 1 (F - xp U * yp Q) = 0 := by
    rw [map_sub, MvPolynomial.pderiv_mul, hB]
    simp [xp, yp, hQ, MvPolynomial.pderiv_X_of_ne zero_ne_one]
  obtain ⟨V,hV⟩ := xp_of_y_partial_zero hd
  exact ⟨U,Q,V, by rw [← hV, add_sub_cancel]⟩

/-- A mixed factor of the second partial supplies a transcendental critical
point, whether or not its critical value is transcendental. -/
theorem no_mixed_of_algebraic_critical [IsAlgClosed L] (hx : Transcendental K x)
    (h : ∀ y : L, (derivative (specializeY F x)).IsRoot y → IsAlgebraic K y) :
    ¬ HasMixed (pderiv 1 F) := by
  rintro ⟨P,hp,hm,hd⟩
  obtain ⟨y,hz⟩ := exists_y hm hx
  have hgen := generic_point hx hp hz
  apply y_transcendental hm (fun R => (hgen R).mp)
  apply h y
  rw [derivative_specializeY, Polynomial.IsRoot, eval_specializeY]
  exact (hgen _).mpr hd

/-- Algebraicity of all critical points at just one transcendental
parameter gives an affine representation of the whole family. -/
theorem affine_of_algebraic_critical [IsAlgClosed L] (hx : Transcendental K x)
    (h : ∀ y : L, (derivative (specializeY F x)).IsRoot y → IsAlgebraic K y) :
    ∃ U Q V : K[X], F = xp U * yp Q + xp V :=
  affine_of_no_mixed_partial (no_mixed_of_algebraic_critical hx h)

/-- In particular this holds if all critical points are in the base field. -/
theorem affine_of_fixed_critical [IsAlgClosed L] (hx : Transcendental K x)
    (h : ∀ y : L, (derivative (specializeY F x)).IsRoot y →
      y ∈ Set.range (algebraMap K L)) :
    ∃ U Q V : K[X], F = xp U * yp Q + xp V := by
  apply affine_of_algebraic_critical hx
  intro y hy
  obtain ⟨c,rfl⟩ := h y hy
  exact isAlgebraic_algebraMap c

end ER.Separated
