import ER.AltWiring
import ER.DiscreteOrder

/-!
# Vertex values on the padded alternating grid

Extend the values by one away from the vertex labels. The corresponding
integer weights are zero at every unused position.
-/

noncomputable section
namespace ER.Alternating.Grid.Layout

open Program DiscreteOrder

variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)
  {E : Type} [Field E]

def extend (x : Vertex a b m → E) (p : Raw s) : E :=
  Function.extend D.v x (fun _ => 1) p

@[simp] theorem extend_v (x : Vertex a b m → E) (v : Vertex a b m) :
    D.extend x (D.v v) = x v := D.inj.extend_apply x (fun _ => 1) v

variable (O : ValuationSubring E) [IsDiscreteValuationRing O]

def weight (x : Vertex a b m → E) (p : Raw s) : ℤ := w O (D.extend x p)

@[simp] theorem weight_v (x : Vertex a b m → E) (v : Vertex a b m) :
    D.weight O x (D.v v) = w O (x v) := by rw [weight, D.extend_v]

theorem weight_zero (x : Vertex a b m → E) {p : Raw s} (hp : ¬ ∃ v, D.v v = p) :
    D.weight O x p = 0 := by
  rw [weight, extend, Function.extend_apply' _ _ _ hp, w_one]

end ER.Alternating.Grid.Layout
