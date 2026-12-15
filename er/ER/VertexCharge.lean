import ER.VertexProjection
import ER.ChronoWeights

/-!
# A valuation test for a trajectory with varying gate equations

The two chronological sweeps use the same sampling determinant. At each
valuation either their combined weight pays for the multiplier, with a
strict gain at a pole, or all coordinates, the multiplier and the outgoing
vertical partials have weight zero.
-/

namespace ER.Program

open MvPolynomial DiscreteOrder LogOrder IntermediateField

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {a b m : ℕ} (g : Program a b m)

def VertexSufficient (F : Fin m → MvPolynomial (Fin 2) k) (x : Vertex a b m → E)
    (O : ValuationSubring E) [IsDiscreteValuationRing O] (M : E) : Prop :=
  (∃ C : Fin m → Bool → ℤ,
    (∀ i t, g.ChronoAttained (F i) (g.trajectory x) O t i (C i t)) ∧
    let total := (∑ i, (C i true + C i false)) - w O M
    2 ≤ total ∧ ((∃ j, 0 < w O (x j)) → 2 < total)) ∨
  ((∀ j, w O (x j) = 0) ∧ w O M = 0 ∧
    ∀ i, w O (aeval ![x (outX i),x (outY i)] (pderiv 1 (F i))) = 0)

omit [Field E] in
theorem pairAt_trajectory_true (x : Vertex a b m → E) (i : Fin m) :
    g.pairAt (g.trajectory x) i true = ![x (g.inX i), x (g.inY i)] := by
  rw [pairAt, value_trajectory]
  rfl

omit [Field E] in
theorem pairAt_trajectory_false (x : Vertex a b m → E) (i : Fin m) :
    g.pairAt (g.trajectory x) i false = ![x (outX i), x (outY i)] := by
  rw [pairAt, value_trajectory]
  rfl

omit [Field E] in
theorem frame_trajectory (x : Vertex a b m → E) :
    g.frame (g.trajectory x) = x ∘ Sum.inr := by
  rw [frame, ← g.value_inr, g.value_trajectory]

variable {F : Fin m → MvPolynomial (Fin 2) k} {x : Vertex a b m → E}

theorem vertex_frame_basis (hx : ∀ i, aeval x (g.vertexPoly F i) = 0)
    (hy : ∀ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (F i)) ≠ 0)
    (gen : adjoin k (Set.range x) = ⊤)
    (hp : AlgebraicIndependent k (g.cutProjection (g.trajectory x))) :
    IsTranscendenceBasis k (g.frame (g.trajectory x)) := by
  apply IsTranscendenceBasis.comp_equiv
  apply isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
  refine ⟨hp, ?_⟩
  let L := adjoin k (Set.range (g.cutProjection (g.trajectory x)))
  have hs : adjoin k (Set.range x) ≤ (algebraicClosure L E).restrictScalars k := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨v,rfl⟩
    exact mem_algebraicClosure_iff.mpr (g.vertex_algebraic hx hy v)
  rw [gen] at hs
  exact IntermediateField.isAlgebraic_adjoin_iff_top.mp
    ⟨fun z => mem_algebraicClosure_iff.mp (hs (mem_top (x := z)))⟩

theorem vertex_levels (hx : ∀ i, aeval x (g.vertexPoly F i) = 0) (i : Fin m) :
    aeval (g.pairAt (g.trajectory x) i false) (F i) =
      aeval (g.pairAt (g.trajectory x) i true) (F i) := by
  have h := hx i
  rw [aeval_vertexPoly, sub_eq_zero] at h
  rw [pairAt_trajectory_true, pairAt_trajectory_false]
  exact h.symm

variable {O : ValuationSubring E} [IsDiscreteValuationRing O] {d : ℤ}
variable {D : Fin (dim a b m) → Derivation k E E}

theorem vertex_sum_le (hx : ∀ i, aeval x (g.vertexPoly F i) = 0)
    (hD : (Matrix.of fun i j => D i (g.frame (g.trajectory x) j)) = 1)
    (hd : Maximum O D d) (hb : OverPins k (g.trajectory x) O)
    {C : Fin m → Bool → ℤ} (hC : ∀ i t, g.ChronoAttained (F i) (g.trajectory x) O t i (C i t)) :
    (∑ i, (C i true + C i false)) ≤ 2 * (w O (g.normalizerAt F (g.trajectory x)) + d + 1) := by
  have hf (j) : g.value (g.trajectory x) (g.finish j) =
      cut (g.trajectory x) (Fin.last m) j := by
    rw [value_trajectory, cut_trajectory]
    rfl
  have h (t : Bool) : (∑ i, C i t) ≤ w O (g.normalizerAt F (g.trajectory x)) + d + 1 :=
    chrono_sum_le_at (g.vertex_levels hx) hf hD hd hb (C := fun i => C i t) (fun i => hC i t)
  rw [Finset.sum_add_distrib, two_mul]
  exact add_le_add (h true) (h false)

/-- In the integral case the frame itself is a witness of determinant one. -/
theorem vertex_maximum_nonneg (hD : (Matrix.of fun i j => D i (g.frame (g.trajectory x) j)) = 1)
    (hd : Maximum O D d) (hx : ∀ j, w O (x j) = 0) : 0 ≤ d := by
  have hmem (j) : g.frame (g.trajectory x) j ∈ O := by
    rw [frame_trajectory, Function.comp_apply, ← w_nonpos_iff, hx]
  let u : Fin (dim a b m) → O := fun j => ⟨_, hmem j⟩
  have he : J D u = 1 := by
    change (Matrix.of fun i j => D i (g.frame (g.trajectory x) j)).det = 1
    rw [hD, Matrix.det_one]
  simpa only [he, w_one] using hd.dominates u (he.symm ▸ one_ne_zero)

end ER.Program
