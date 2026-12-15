import ER.RectWeights
import ER.BinomialCharge
import ER.RectCharge

/-!
# From rectangular slot costs to the binomial boundary theorem

Pairing the two sweeps shows that the sum of slot costs is even. Thus
positive cost gives at least two units of charge. A generator pole gives
strictly more than two, and zero cost gives regularity in every slot.
-/

namespace ER.OneRoot

open Finset ER.Program ER.Rect ER.DiscreteOrder

/-- The raw decay is even once all horizontal and vertical endpoint
weights cancel. This upgrades a strictly positive total to at least two. -/
theorem Rectangle.even_total {m n : ℕ} {r e B s : ℤ} (R : Rectangle m n r e B s)
    (he : 0 < e) : ∃ a : ℤ, R.total = 2*a := by
  have hc : ∑ ij ∈ cells m n, (e*R.X ij.1 ij.2 + B*R.V ij.1 ij.2) =
      ∑ ij ∈ cells m n, (e*R.X ij.1 (ij.2+1) + B*R.V (ij.1+1) ij.2) := by
    rw [cells, sum_product, sum_product]
    exact rectangle_balance m n e B R.X R.V
      (fun i => by simp [Rectangle.X,R.left,R.right])
      (fun j => by simp [R.top,R.bottom])
  refine ⟨∑ ij ∈ cells m n, (R.M ij.1 ij.2 + R.d ij.1 ij.2 + R.f ij.1 ij.2 -
    (e*R.X ij.1 (ij.2+1) + B*R.V (ij.1+1) ij.2) -
    (e-1)*(R.P ij.1 ij.2 - R.d ij.1 ij.2)), ?_⟩
  rw [← R.decay_eq_total he]
  unfold Rectangle.rawDecay decay
  simp only [sum_neg_distrib, sum_add_distrib, sum_sub_distrib, ← mul_sum] at hc ⊢
  rw [hc]
  ring

variable {k : Type} [Field k] [CharZero k]
  {H : MvPolynomial (Fin 2) k} {e : ℕ} {B s : ℤ} {c : k}

/-- A single one-root model pays for the two directed sweeps, with a
strict surplus whenever a generator of the selected orientation has a pole. -/
theorem Model.sufficient (h : Model H e B s c) {n : ℕ} [NeZero n]
    {E : Type} [Field E] [Algebra k E] {z : Fin (Size n) → E}
    (hc : (program n).CutCompatible H z)
    (hp : AlgebraicIndependent k ((program n).cutProjection z))
    (O : ValuationSubring E) [IsDiscreteValuationRing O] (ho : OverPins k z O)
    (u : Fin (n^2) → Bool → Rate)
    (hu : ∀ i t, FullRate O H ((program n).pairAt z i t) (u i t)) :
    (program n).PartialSufficient O (binomialMultiplier e B s c) 1 z u (HasPole O s z) := by
  have hk : ∀ a : k, algebraMap k E a ∈ O :=
    fun a => ho _ (IntermediateField.algebraMap_mem _ a)
  let R := collision h hc hp O ho
  have hcost : R.rectangle.total ≤
      ∑ i, (program n).gridCharge O (binomialMultiplier e B s c) 1 z u i := by
    rw [show R = _ from rfl, collision_total h hc hp O ho]
    exact sum_le_sum fun i _ => h.gridCharge_le hk hu i
  rcases le_or_gt R.rectangle.total 0 with h₀ | h₀
  · obtain ⟨hz,hslot⟩ := collision_units h hc hp O ho (R.all_units h₀)
    refine .inr ⟨hz,fun i => .inl ?_⟩
    obtain ⟨h₁,h₂,hz'⟩ := hslot i false
    exact h.partial_unit hk (hu i false) h₁ h₂ hz'
  · obtain ⟨d,hd⟩ := R.rectangle.even_total R.he
    refine .inl ⟨?_,?_⟩
    · omega
    · intro hP
      have h₃ := R.cost_of_pole ((collision_pole_iff h hc hp O ho).mpr hP)
      omega

theorem Model.charged (h : Model H e B s c) (n : ℕ) [NeZero n] :
    ER.Rect.Charged H (binomialMultiplier e B s c) 1 n s := by
  intro E _ _ z hc hp O _ ho u hu
  exact h.sufficient hc hp O ho u hu

/-- The collision history of a single-binomial polynomial is of general
type over the field of its boundary coordinates. -/
theorem Model.boundaryGT (h : Model H e B s c) (ag : StrictAbsoluteGT)
    (n : ℕ) [NeZero n] : (program n).BoundaryGT H :=
  (h.charged n).boundary ag h.degree h.multiplier_ne_zero one_pos

end ER.OneRoot
