import ER.RectHistory
import ER.BinomialModel

/-!
# Poles of the chosen generators in a rectangle

For negative slope the horizontal edges are the chosen generators. For
positive slope the vertical edges play the same role.
-/

namespace ER.Rect

open ER.DiscreteOrder

variable {n : ℕ} [NeZero n] {E : Type} [Field E]

def HasPole (O : ValuationSubring E) [IsDiscreteValuationRing O] (s : ℤ)
    (z : Fin (Size n) → E) : Prop :=
  if s < 0 then ∃ i j, 0 < w O (X z i j) else ∃ i j, 0 < w O (Y z i j)

end ER.Rect
