import ER.SeparatedRoot

/-!
# Fibers over transcendental elements

A root of P(Y) − t over a transcendental value t is transcendental over
the coefficient field. It cannot be a root of the nonzero derivative of P.
The argument tests common roots in an algebraic closure of the ambient field.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {P : K[X]} {t w : L}

/-- Nonconstant polynomials preserve transcendence. -/
theorem value_transcendental_poly (hw : Transcendental K w) (hp : P.natDegree ≠ 0) :
    Transcendental K (aeval w P) := by
  apply hw.aeval P hp
  rw [mem_nonZeroDivisors_iff_ne_zero, leadingCoeff_ne_zero]
  exact fun h => hp (by rw [h, natDegree_zero])

/-- The polynomial over a transcendental value is separable whenever
the derivative of the original polynomial is nonzero. -/
theorem fiber_separable_of_derivative (hd : derivative P ≠ 0) (ht : Transcendental K t) :
    (P.map (algebraMap K L) - C t).Separable := by
  rw [Polynomial.Separable, isCoprime_iff_aeval_ne_zero_of_isAlgClosed L (AlgebraicClosure L)]
  intro z
  rw [derivative_sub, derivative_C, sub_zero, derivative_map, map_sub,
    aeval_C, aeval_map_algebraMap, aeval_map_algebraMap]
  by_cases he : aeval z P = algebraMap L (AlgebraicClosure L) t
  · have hv : Transcendental K (aeval z P) := by
      rw [he]
      exact fun h => ht ((isAlgebraic_algebraMap_iff
        (algebraMap L (AlgebraicClosure L)).injective).mp h)
    have hz := (transcendental_aeval_iff.mp hv).1
    exact Or.inr fun h => hz ⟨derivative P,hd,h⟩
  · exact Or.inl (sub_ne_zero.mpr he)

/-- Every fiber over a transcendental value is separable in characteristic zero. -/
theorem fiber_separable [CharZero K] (hp : P.natDegree ≠ 0) (ht : Transcendental K t) :
    (P.map (algebraMap K L) - C t).Separable :=
  fiber_separable_of_derivative (derivative_ne_zero.mpr hp) ht

end ER.Separated
