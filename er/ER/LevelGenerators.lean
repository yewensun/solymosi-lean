import ER.LevelAlgebraicity
import ER.ChronoWeights

/-!
# Testing a fixed section using the gate levels

At each valuation the crossed sweeps, the two chronological sweeps, or the
integral chart can certify the same section. Only the poles of the gate
levels require strict vanishing. The rectangular level reconstruction
supplies the required algebraicity over the exterior field.
-/

namespace ER.Program

open DiscreteOrder LogOrder
open IntermediateField (adjoin)

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {a b m : ℕ} {g : Program a b m}
variable {H M : MvPolynomial (Fin 2) k} {z : Fin (size a b m) → E}
variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
variable {u : Fin m → Bool → Rate}

omit [IsDiscreteValuationRing O] in
theorem levels_mem (g : Program a b m) (H : MvPolynomial (Fin 2) k)
    (hb : OverPins k z O) (hz : ∀ j, z j ∈ O) (i : Fin m) : g.levels H z i ∈ O := by
  have hk : ∀ c : k, algebraMap k E c ∈ O := fun c =>
    hb _ ((boundaryField k z).algebraMap_mem c)
  let := SlotResidue.constants hk
  have := SlotResidue.tower hk
  have hi (j : Fin 2) : g.pairAt z i true j ∈ O := by
    fin_cases j <;> exact g.value_mem hz _
  exact SlotResidue.aeval_mem hi H

/-- The first alternative includes the integral smooth chart. The second
uses the two chronological orders with a logarithmic factor at each gate. -/
def LevelSufficient (g : Program a b m) (H M : MvPolynomial (Fin 2) k)
    (z : Fin (size a b m) → E) (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (u : Fin m → Bool → Rate) : Prop :=
  g.GeneratorCharge O M 1 z u (g.levels H z) ∨
    ∃ C : Fin m → Bool → ℤ,
      (∀ i dir, g.ChronoAttained H z O dir i (C i dir)) ∧
      let total := (∑ i, (C i true + C i false)) - w O (g.multiplier M z)
      2 ≤ total ∧ ((∃ i, 0 < w O (g.levels H z i)) → 2 < total)

theorem LevelSufficient.integral (hb : OverPins k z O) (hz : ∀ j, z j ∈ O)
    (ho : ∀ i, (u i false).A = 0 ∨ (u i false).B = 0) :
    g.LevelSufficient H M z O u :=
  .inl (.inr ⟨hz,ho,g.levels_mem H hb hz⟩)

theorem LevelSufficient.estimate {D : Fin (dim a b m) → Derivation k E E} {d : ℤ}
    (hs : g.LevelSufficient H M z O u) (hM : M ≠ 0)
    (hord : ∀ dir, ∃ p, g.Ordered dir p) (hc : g.CutCompatible H z)
    (hD : (Matrix.of fun i j => D i (g.frame z j)) = 1)
    (hd : Maximum O D d) (hb : OverPins k z O)
    (hu : ∀ i t, FullRate O H (g.pairAt z i t) (u i t)) :
    let W := w O (g.multiplier M z) - 2 * w O (g.normalizer H z)
    W ≤ 2*d ∧ ((∃ i, 0 < w O (g.levels H z i)) → W < 2*d) := by
  rcases hs with h | ⟨C,hC,hl,he⟩
  · simpa only [Nat.cast_one,mul_one] using h.estimate hM hord hc hD hd hb hu
  · have ht := chrono_sum_le (C := fun i => C i true) hc hD hd hb (fun i => hC i true)
    have hf := chrono_sum_le (C := fun i => C i false) hc hD hd hb (fun i => hC i false)
    rw [Finset.sum_add_distrib] at hl he
    dsimp only
    exact ⟨by linarith only [ht,hf,hl],fun hp => by linarith only [ht,hf,he hp]⟩

/-- The choice of estimate is local to each valuation. -/
def LevelCharged (g : Program a b m) (H M : MvPolynomial (Fin 2) k) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (x : Fin (size a b m) → K),
    g.CutCompatible H x → AlgebraicIndependent k (g.cutProjection x) →
    ∀ (V : ValuationSubring K) [IsDiscreteValuationRing V], OverPins k x V →
      ∀ u : Fin m → Bool → Rate, (∀ i t, FullRate V H (g.pairAt x i t) (u i t)) →
        g.LevelSufficient H M x V u

theorem LevelCharged.boundary [CharZero k] (h : g.LevelCharged H M)
    (strict : StrictAbsoluteGT) (hord : ∀ dir, ∃ p, g.Ordered dir p)
    (hH : ∀ i, H.degreeOf i ≠ 0) (hM : M ≠ 0)
    (halg : ∀ (K : Type) [Field K] [Algebra k K] (x : Fin (size a b m) → K),
      g.CutCompatible H x → AlgebraicIndependent k (g.cutProjection x) →
      adjoin k (Set.range x) = ⊤ →
      Algebra.IsAlgebraic (adjoin (boundaryField k x) (Set.range (g.levels H x))) K) :
    g.BoundaryGT H := by
  apply BoundedGenerators.boundary (ι := Fin m) _ strict hH hM one_pos
  intro K _ _ x hc hp ht
  refine ⟨g.levels H x, halg K x hc hp ht,?_⟩
  intro V _ hb u hu D hD d hd
  simpa only [Nat.cast_one,mul_one] using
    (h K x hc hp V hb u hu).estimate hM hord hc hD hd hb hu

end ER.Program

namespace ER.Rect

theorem boundary_of_level_charged {k : Type} [Field k] [CharZero k] {n : ℕ} [NeZero n]
    {H M : MvPolynomial (Fin 2) k} (strict : StrictAbsoluteGT)
    (hH : ∀ i, H.degreeOf i ≠ 0) (hM : M ≠ 0) (h : (program n).LevelCharged H M) :
    (program n).BoundaryGT H :=
  h.boundary strict (ordered n) hH hM
    (fun _ _ _ _ hc hp ht => algebraic_over_levels hH hc hp ht)

end ER.Rect
