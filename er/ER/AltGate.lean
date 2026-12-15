import ER.AltPowers
import ER.AltWeight
import ER.VertexSystem

/-!
# The order condition at an alternating gate

A common level may vanish. The ultrametric inequality still bounds
each of the four weights by the other three together with zero.
-/

noncomputable section
namespace ER.Alternating.Grid.Layout

open Program DiscreteOrder MvPolynomial

variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)
  {k E : Type} [Field k] [Field E] [Algebra k E]
  {O : ValuationSubring E} [IsDiscreteValuationRing O]
  {x : Vertex a b m → E} {r : ℕ → ℕ}

theorem extend_ne_zero (hn : ∀ v, x v ≠ 0) (p : Raw s) : D.extend x p ≠ 0 := by
  by_cases hp : ∃ v, D.v v = p
  · obtain ⟨v,rfl⟩ := hp
    rw [D.extend_v]
    exact hn _
  rw [extend, Function.extend_apply' _ _ _ hp]
  exact one_ne_zero

private theorem weight_of_sum (O : ValuationSubring E) [IsDiscreteValuationRing O]
    {A U B V : E} (h : A + U = B + V) (ha : A ≠ 0) :
    w O A ≤ max 0 (max (w O U) (max (w O B) (w O V))) := by
  have hs := w_le_max_add O ha U
  rw [h] at hs
  by_cases he : B + V = 0
  · rw [he,w_zero] at hs
    omega
  have := w_add_le O he
  omega

private theorem four_weights (O : ValuationSubring E) [IsDiscreteValuationRing O]
    {A U B V : E} {d : ℕ} (h : A + U^d = B + V^d)
    (ha : A ≠ 0) (hu : U ≠ 0) (hb : B ≠ 0) (hv : V ≠ 0) :
    NoUniquePole (w O A) ((d:ℤ) * w O U) (w O B) ((d:ℤ) * w O V) := by
  rw [← w_pow, ← w_pow]
  exact ⟨weight_of_sum O h ha,
    weight_of_sum O ((add_comm _ _).trans h) (pow_ne_zero _ hu),
    weight_of_sum O h.symm hb,
    weight_of_sum O ((add_comm _ _).trans h.symm) (pow_ne_zero _ hv)⟩

theorem power_equation (hx : ∀ i, aeval x (D.g.vertexPoly (D.powers k r) i) = 0)
    (g : Gate K L s) :
    let i := g.val.1.2
    D.extend x (left K g.val,i) + D.extend x (left K g.val,i+1) ^ r i =
      D.extend x (right K g.val,i) + D.extend x (right K g.val,i+1) ^ r i := by
  obtain ⟨j,rfl⟩ := D.e.surjective g
  have he := hx j
  rw [aeval_vertexPoly, sub_eq_zero, ← D.extend_v x (D.g.inX j),
    ← D.extend_v x (D.g.inY j), ← D.extend_v x (outX j), ← D.extend_v x (outY j),
    D.xIn, D.yIn, D.xOut, D.yOut] at he
  by_cases hp : (D.e j).val.1.2 % 2 = 0 <;>
    simpa [powers, Grid.xIn, Grid.yIn, Grid.xOut, Grid.yOut, hp] using he

theorem valued_gate (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (hx : ∀ i, aeval x (D.g.vertexPoly (D.powers k r) i) = 0)
    (hn : ∀ v, x v ≠ 0) (g : Gate K L s) :
    let i := g.val.1.2
    NoUniquePole (D.weight O x (left K g.val,i)) ((r i:ℤ) * D.weight O x (left K g.val,i+1))
      (D.weight O x (right K g.val,i)) ((r i:ℤ) * D.weight O x (right K g.val,i+1)) :=
  four_weights O (D.power_equation hx g) (D.extend_ne_zero hn _) (D.extend_ne_zero hn _)
    (D.extend_ne_zero hn _) (D.extend_ne_zero hn _)

end ER.Alternating.Grid.Layout
