import Limit
import ER.FixedGeometry

/-! All four field-theoretic tools come from the replay and its adaptations.
The hypothesis remaining here concerns only a single polynomial. -/
namespace ER.Project04

theorem moving_of_fixed
    (fixed : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      (H : MvPolynomial (Fin 2) K), ¬ SpecialOver H → IndecompOver H → FixedGeometry H) :
    MovingInput :=
  movingInput_of_fixed limitGT restrictGT towerGT fixed

theorem integer_of_fixed
    (fixed : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      (H : MvPolynomial (Fin 2) K), ¬ SpecialOver H → IndecompOver H → FixedGeometry H) :
    IntegerER :=
  integerER_of_moving w823025.w765667 (moving_of_fixed fixed)

#print axioms moving_of_fixed
#print axioms integer_of_fixed
#print axioms specialGT

end ER.Project04
