import Cases
import ER.NF.Fixed
import ER.NF.Integer

/-!
# Number-field expansion from the geometric alternatives

The arithmetic theorem, descent and limit operations are linked here.
Both remaining hypotheses concern one polynomial over an algebraically
closed field. No bounds for points on that polynomial are assumed.
-/
namespace ER.Project04
open Program Separated

theorem numberField_of_fixed
    (fixed : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      (H : MvPolynomial (Fin 2) K), ¬ SpecialOver H → IndecompOver H → FixedGeometry H) :
    NumberFieldER :=
  NF.numberFieldER_of_fixed w823025.w765667 limitGT restrictGT towerGT fixed

theorem numberField_of_cases
    (mixed : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F U V : MvPolynomial (Fin 2) k),
      ¬ SpecialOver F → IndecompOver F → MixedPair F U V →
        ¬ (Leading U 1 ∧ Leading V 0) → FixedGeometry F)
    (shape : ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (F : MvPolynomial (Fin 2) k),
      ¬ SpecialOver F → IndecompOver F → RowShape F → FixedGeometry F) :
    NumberFieldER := by
  apply numberField_of_fixed
  intro k _ _ _ F hn hi
  exact fixedGeometry_of_remaining strictAbsoluteGT restrictGT descendGT
    (mixed k) (shape k) hn hi

#print axioms NF.numberFieldER_of_moving
#print axioms NF.movingInput_of_fixed
#print axioms numberField_of_fixed
#print axioms numberField_of_cases
#print axioms NumberFieldER.integer

end ER.Project04
