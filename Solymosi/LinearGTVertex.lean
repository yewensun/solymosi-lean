import ER.VertexGT

/-!
# Vertex criterion when regular inputs can vanish

The second alternative of the two-sweep test uses a regular frame.
The frame entries need only belong to the valuation ring. The weight of the
multiplier must be bounded by twice that of the sampling normalizer.
-/
namespace ER.Program

open Matrix MvPolynomial DiscreteOrder LogOrder IntermediateField
open UniformBombieriLang.BirationalTypes (GeneralType)

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {a b m : ℕ} {g : Program a b m}
variable {F : Fin m → MvPolynomial (Fin 2) k} {x : Vertex a b m → E} {M : E}
variable {O : ValuationSubring E} [IsDiscreteValuationRing O] {d : ℤ}
variable {D : Fin (dim a b m) → Derivation k E E}

/-- Either the two sweeps suffice, or the coordinates are regular and the
multiplier and all outgoing derivative factors have weight zero. -/
def VertexNonpos (g : Program a b m) (F : Fin m → MvPolynomial (Fin 2) k) (x : Vertex a b m → E)
    (O : ValuationSubring E) [IsDiscreteValuationRing O] (M : E) : Prop :=
  (∃ C : Fin m → Bool → ℤ,
    (∀ i t, g.ChronoAttained (F i) (g.trajectory x) O t i (C i t)) ∧
    let total := (∑ i, (C i true + C i false)) - w O M
    2 ≤ total ∧ ((∃ j, 0 < w O (x j)) → 2 < total)) ∨
  ((∀ j, w O (x j) ≤ 0) ∧ w O M = 0 ∧
    ∀ i, w O (aeval ![x (outX i),x (outY i)] (pderiv 1 (F i))) = 0)

/-- For regular coordinates only the weight of the normalized multiplier
matters. Its numerator and denominator can vanish at the same place. -/
def VertexWeak (g : Program a b m) (F : Fin m → MvPolynomial (Fin 2) k) (x : Vertex a b m → E)
    (O : ValuationSubring E) [IsDiscreteValuationRing O] (M : E) : Prop :=
  (∃ C : Fin m → Bool → ℤ,
    (∀ i t, g.ChronoAttained (F i) (g.trajectory x) O t i (C i t)) ∧
    let total := (∑ i, (C i true + C i false)) - w O M
    2 ≤ total ∧ ((∃ j, 0 < w O (x j)) → 2 < total)) ∨
  ((∀ j, w O (x j) ≤ 0) ∧ w O M ≤ 2 * w O (g.normalizerAt F (g.trajectory x)))

theorem vertex_nonpos_maximum (hD : (Matrix.of fun i j => D i (g.frame (g.trajectory x) j)) = 1)
    (hd : Maximum O D d) (hx : ∀ j, w O (x j) ≤ 0) : 0 ≤ d := by
  have hmem (j) : g.frame (g.trajectory x) j ∈ O := by
    rw [frame_trajectory, Function.comp_apply, ← w_nonpos_iff]
    exact hx _
  let u : Fin (dim a b m) → O := fun j => ⟨_, hmem j⟩
  have he : J D u = 1 := by
    change (Matrix.of fun i j => D i (g.frame (g.trajectory x) j)).det = 1
    rw [hD, Matrix.det_one]
  simpa only [he, w_one] using hd.dominates u (he.symm ▸ one_ne_zero)

theorem VertexWeak.estimate (hs : g.VertexWeak F x O M)
    (hx : ∀ i, aeval x (g.vertexPoly F i) = 0)
    (hD : (Matrix.of fun i j => D i (g.frame (g.trajectory x) j)) = 1)
    (hd : Maximum O D d) (hb : OverPins k (g.trajectory x) O) :
    w O M - 2 * w O (g.normalizerAt F (g.trajectory x)) ≤ 2 * d ∧
      ((∃ j, 0 < w O (g.trajectory x j)) →
        w O M - 2 * w O (g.normalizerAt F (g.trajectory x)) < 2 * d) := by
  have pole : (∃ j, 0 < w O (g.trajectory x j)) → ∃ j, 0 < w O (x j) := by
    rintro ⟨j,hj⟩
    have h : g.trajectory x j ∈ Set.range x := by
      rw [← g.range_trajectory_eq x]
      exact Set.mem_range_self _
    obtain ⟨v,hv⟩ := h
    exact ⟨v, by rwa [hv]⟩
  rcases hs with ⟨C,hC,hs⟩ | ⟨hu,hm⟩
  · have h := g.vertex_sum_le hx hD hd hb hC
    dsimp only at hs
    refine ⟨by omega, ?_⟩
    intro hp
    have := hs.2 (pole hp)
    omega
  · have h := g.vertex_nonpos_maximum hD hd hu
    refine ⟨by omega, ?_⟩
    intro hp
    obtain ⟨j,hj⟩ := pole hp
    exact (not_lt_of_ge (hu j) hj).elim

theorem VertexNonpos.weak (hs : g.VertexNonpos F x O M)
    (hy : ∀ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (F i)) ≠ 0) :
    g.VertexWeak F x O M := by
  rcases hs with hs | ⟨hu,hm,hw⟩
  · exact .inl hs
  · exact .inr ⟨hu,by rw [hm, g.vertex_normalizer_unit hy hw]; omega⟩

variable [CharZero k] (g : Program a b m)

/-- It suffices to check valuations with a maximum integral Jacobian
in the dual sampling frame. -/
theorem vertex_gt_weak_of_maximum (strict : StrictAbsoluteGT)
    (hx : ∀ i, aeval x (g.vertexPoly F i) = 0)
    (hy : ∀ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (F i)) ≠ 0)
    (gen : adjoin k (Set.range x) = ⊤)
    (hp : AlgebraicIndependent k (g.cutProjection (g.trajectory x)))
    (hM : M ≠ 0)
    (hs : ∀ D : Fin (dim a b m) → Derivation k E E,
      (Matrix.of fun i j => D i (g.frame (g.trajectory x) j)) = 1 →
      ∀ (O : ValuationSubring E) [IsDiscreteValuationRing O], OverPins k (g.trajectory x) O →
      ∀ d, Maximum O D d → g.VertexWeak F x O M) :
    GeneralType (boundaryField k (g.trajectory x)) E := by
  have hfr := g.vertex_frame_basis hx hy gen hp
  obtain ⟨D,hD⟩ := FormFrame.exists_dual hfr
  let z := g.trajectory x
  let A := boundaryField k z
  have hgen : adjoin k (Set.range z) = ⊤ := by
    rw [show z = g.trajectory x from rfl, g.range_trajectory_eq, gen]
  have hN := pow_ne_zero 2 (g.vertex_normalizer_ne_zero hy)
  have hG := div_ne_zero hM hN
  refine strict k E A _ _ 2 _ D z _ ?_ hfr hD ?_ (by decide) hG ?_
  · rw [← gen]
    exact fg_adjoin_of_finite (Set.finite_range x)
  · rw [adjoin_eq_top_of_adjoin_eq_top k hgen]
    constructor
    intro t
    exact isAlgebraic_algebraMap (⟨t,mem_top⟩ : (⊤ : IntermediateField A E))
  intro O hO hA _
  have hb : OverPins k z O := fun t ht => hA ⟨t,ht⟩
  have hj : (FormFrame.jacobian D (g.frame z)).det ≠ 0 := by
    change (FormFrame.jacobian D (g.frame (g.trajectory x))).det ≠ 0
    rw [hD, det_one]
    exact one_ne_zero
  apply strictBound_of_maximum O D hj (by decide) hG z
  intro d hd
  rw [w_div O hM hN, w_pow]
  push_cast
  exact (hs D hD O hb d hd).estimate hx hD hd hb

/-- The criterion stated entirely in terms of the vertex values and the
polynomials at each gate. -/
theorem vertex_gt_weak (strict : StrictAbsoluteGT)
    (hx : ∀ i, aeval x (g.vertexPoly F i) = 0)
    (hy : ∀ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (F i)) ≠ 0)
    (gen : adjoin k (Set.range x) = ⊤)
    (hp : AlgebraicIndependent k (g.cutProjection (g.trajectory x)))
    (hM : M ≠ 0)
    (hs : ∀ (O : ValuationSubring E) [IsDiscreteValuationRing O],
      OverPins k (g.trajectory x) O → g.VertexWeak F x O M) :
    GeneralType (boundaryField k (g.trajectory x)) E := by
  apply g.vertex_gt_weak_of_maximum strict hx hy gen hp hM
  intro _ _ O _ hb _ _
  exact hs O hb

/-- It suffices to check valuations with a maximum integral Jacobian
in the dual sampling frame. -/
theorem vertex_gt_nonpos_of_maximum (strict : StrictAbsoluteGT)
    (hx : ∀ i, aeval x (g.vertexPoly F i) = 0)
    (hy : ∀ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (F i)) ≠ 0)
    (gen : adjoin k (Set.range x) = ⊤)
    (hp : AlgebraicIndependent k (g.cutProjection (g.trajectory x)))
    (hM : M ≠ 0)
    (hs : ∀ D : Fin (dim a b m) → Derivation k E E,
      (Matrix.of fun i j => D i (g.frame (g.trajectory x) j)) = 1 →
      ∀ (O : ValuationSubring E) [IsDiscreteValuationRing O], OverPins k (g.trajectory x) O →
      ∀ d, Maximum O D d → g.VertexNonpos F x O M) :
    GeneralType (boundaryField k (g.trajectory x)) E := by
  apply g.vertex_gt_weak_of_maximum strict hx hy gen hp hM
  exact fun D hD O _ hb d hd => (hs D hD O hb d hd).weak hy

/-- The criterion stated entirely in terms of the vertex values and the
polynomials at each gate. -/
theorem vertex_gt_nonpos (strict : StrictAbsoluteGT)
    (hx : ∀ i, aeval x (g.vertexPoly F i) = 0)
    (hy : ∀ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (F i)) ≠ 0)
    (gen : adjoin k (Set.range x) = ⊤)
    (hp : AlgebraicIndependent k (g.cutProjection (g.trajectory x)))
    (hM : M ≠ 0)
    (hs : ∀ (O : ValuationSubring E) [IsDiscreteValuationRing O],
      OverPins k (g.trajectory x) O → g.VertexNonpos F x O M) :
    GeneralType (boundaryField k (g.trajectory x)) E := by
  apply g.vertex_gt_nonpos_of_maximum strict hx hy gen hp hM
  intro _ _ O _ hb _ _
  exact hs O hb

end ER.Program
