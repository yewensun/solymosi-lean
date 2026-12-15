import ER.AltGate
import ER.AltCost
import ER.AltInternal

/-!
# Valuation bounds on an alternating history

The nonzero orders of the extended assignment can occur only at
interior positions, because the start and finish vertices carry units.
The gate equations then imply the two loss bounds.
-/

noncomputable section
namespace ER.Alternating.Grid.Layout

open Program DiscreteOrder MvPolynomial

variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)
  {k E : Type} [Field k] [Field E] [Algebra k E]
  {O : ValuationSubring E} [IsDiscreteValuationRing O]
  {x : Vertex a b m → E} {r : ℕ → ℕ}
  (hs : L < s) (hr : ∀ i < L, 2 ≤ r i)
  (hx : ∀ i, aeval x (D.g.vertexPoly (D.powers k r) i) = 0)
  (hn : ∀ v, x v ≠ 0) (hw : ∀ j, w O (x (D.g.pin j)) = 0)

include hw

theorem weight_interior (p : Index s) (i : ℕ) (h : D.weight O x (p,i) ≠ 0) :
    0 < p.1.1 ∧ p.1.1 < K ∧ p.1.2 = 0 ∧ 0 < i ∧ i < L := by
  have he : ∃ v, D.v v = (p,i) := by
    by_contra hp
    exact h (D.weight_zero O x hp)
  obtain ⟨v,hv⟩ := he
  have hnp : ∀ j, v ≠ D.g.pin j := by
    intro j hj
    exact h (by rw [← hv, D.weight_v, hj, hw])
  have hi := D.internal_of_not_pin v hnp
  rw [hv] at hi
  exact hi

include hs hr hx hn

theorem valued_le (h : ∃ j, w O (x j) ≠ 0) : D.loss r (D.weight O x) ≤ -2 := by
  obtain ⟨j,hj⟩ := h
  refine D.loss_le hs hr (D.weight_interior hw) (D.valued_gate O hx hn) ?_
  exact ⟨(D.v j).1,(D.v j).2, by simpa only [Prod.mk.eta,D.weight_v] using hj⟩

theorem valued_lt (h : ∃ j, 0 < w O (x j)) : D.loss r (D.weight O x) < -2 := by
  obtain ⟨j,hj⟩ := h
  refine D.loss_lt hs hr (D.weight_interior hw) (D.valued_gate O hx hn) ?_
  exact ⟨(D.v j).1,(D.v j).2, by simpa only [Prod.mk.eta,D.weight_v] using hj⟩

end ER.Alternating.Grid.Layout
