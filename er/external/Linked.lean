import ER
import ArithmeticReplay

/-! Apply the replayed theorem directly. The geometric input is still explicit. -/

#check (w823025.w765667 : UniformBombieriLang.Statement)
#print axioms w823025.w765667

theorem ER.integerER_of_familyInput (input : ER.FamilyInput) : ER.IntegerER :=
  ER.integerER_of_families w823025.w765667 input

theorem ER.integerER_of_movingInput (input : ER.MovingInput) : ER.IntegerER :=
  ER.integerER_of_moving w823025.w765667 input

#check ER.integerER_of_familyInput
#check ER.integerER_of_movingInput
#print axioms ER.integerER_of_familyInput
#print axioms ER.integerER_of_movingInput
