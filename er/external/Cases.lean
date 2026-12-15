import Fixed
import Descent
import Strict
import ER.GeometricRows

/-!
The strict ramification branch is unconditional. Remaining hypotheses
are statements about the function field of one polynomial, after the
two families already handled by the crossed determinant argument.
-/
namespace ER.Project04
open Program Separated

theorem largeRowGT {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {H : MvPolynomial (Fin 2) k} (hn : ¬ SpecialOver H) (hi : IndecompOver H)
    (h : LargeRow H) : RowGT H :=
  h.rowGT strictAbsoluteGT restrictGT descendGT hn hi

theorem mixedLeading {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {H U V : MvPolynomial (Fin 2) k} (hn : ¬ SpecialOver H)
    (h : MixedPair H U V) (hu : Leading U 1) (hv : Leading V 0) : FixedGeometry H :=
  .of_leading strictAbsoluteGT hn h hu hv

theorem moving_of_cases
    (mixed : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F U V : MvPolynomial (Fin 2) k),
      ¬ SpecialOver F → IndecompOver F → MixedPair F U V →
        ¬ (Leading U 1 ∧ Leading V 0) → FixedGeometry F)
    (shape : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : MvPolynomial (Fin 2) k),
      ¬ SpecialOver F → IndecompOver F → RowShape F → FixedGeometry F) :
    MovingInput := by
  apply moving_of_fixed
  intro k _ _ _ F hn hi
  exact fixedGeometry_of_remaining strictAbsoluteGT restrictGT descendGT
    (mixed k) (shape k) hn hi

#print axioms largeRowGT
#print axioms mixedLeading
#print axioms moving_of_cases

end ER.Project04
