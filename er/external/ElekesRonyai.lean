import NumberField
import ER.AltGeometry

/-!
# Elekes-Ronyai over number fields

Theorem 1.1 of Elekes-Ronyai.tex. The arithmetic and geometric inputs
are discharged using the checked project-04 export and the specializations
in this directory. There are no additional hypotheses on a number field,
a polynomial, or its critical curves.
-/

namespace ER

theorem geometry (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (F : MvPolynomial (Fin 2) k) (hn : ¬ SpecialOver F) (hi : IndecompOver F) :
    FixedGeometry F :=
  fixedGeometry Project04.strictAbsoluteGT Project04.restrictGT
    Project04.descendGT Project04.specialGT hn hi

theorem numberFieldMovingInput : NF.MovingInput :=
  NF.movingInput_of_fixed Project04.limitGT Project04.restrictGT Project04.towerGT geometry

theorem numberFieldER : NumberFieldER :=
  NF.numberFieldER_of_moving w823025.w765667 numberFieldMovingInput

theorem elekes_ronyai (d l : ℕ) (hd : 0 < d) (hl : 0 < l) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
    ∀ F : MvPolynomial (Fin 2) ℂ, F.totalDegree ≤ d →
      ¬ ((∃ P U V : Polynomial ℂ, ∀ x y : ℂ,
        MvPolynomial.eval ![x,y] F = P.eval (U.eval x + V.eval y)) ∨
        (∃ P U V : Polynomial ℂ, ∀ x y : ℂ,
        MvPolynomial.eval ![x,y] F = P.eval (U.eval x * V.eval y))) →
      ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ l →
      ∀ A B : Finset ℂ, (∀ a ∈ A, a ∈ K) → (∀ b ∈ B, b ∈ K) →
        0 < A.card → A.card = B.card →
        c * (A.card : ℝ) ^ (2 - ε) ≤
          (((A ×ˢ B).image (fun z => MvPolynomial.eval ![z.1,z.2] F)).card : ℝ) :=
  numberFieldER d l hd hl ε hε

theorem movingInput : MovingInput := Project04.moving_of_fixed geometry

theorem integerER : IntegerER := numberFieldER.integer

theorem integerER_via_moving : IntegerER :=
  integerER_of_moving w823025.w765667 movingInput

end ER

#print ER.elekes_ronyai
#print axioms w823025.w765667
#print axioms ER.geometry
#print axioms ER.numberFieldMovingInput
#print axioms ER.numberFieldER
#print axioms ER.elekes_ronyai
#print axioms ER.movingInput
#print axioms ER.integerER
#print axioms ER.integerER_via_moving
