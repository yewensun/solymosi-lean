import ER.ChargeForms

/-!
# Testing strict vanishing on a family of generators

The chosen functions need only generate the history field up to an algebraic
extension of the field of pins. A generator may have a pole even at an
integral history. The smooth alternative therefore requires regularity of
the generators, which is automatic for a selection of history coordinates.
-/

namespace ER.Program

open Matrix MvPolynomial DiscreteOrder LogOrder AbsoluteFrame
open IntermediateField (adjoin subset_adjoin adjoin_le_iff)
open UniformBombieriLang.BirationalTypes (GeneralType)

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {a b m r : ℕ} {g : Program a b m}
variable {H M : MvPolynomial (Fin 2) k} {z : Fin (size a b m) → E}
variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
variable {D : Fin (dim a b m) → Derivation k E E} {d : ℤ}
variable {ι : Type}

/-- The charge condition when a generator pole forces a history pole. -/
def PartialSufficient (g : Program a b m) (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (M : MvPolynomial (Fin 2) k) (r : ℕ) (z : Fin (size a b m) → E)
    (u : Fin m → Bool → Rate) (pole : Prop) : Prop :=
  let total := ∑ i, g.gridCharge O M r z u i
  (2 * (r : ℤ) ≤ total ∧ (pole → 2 * (r : ℤ) < total)) ∨
  ((∀ j, z j ∈ O) ∧ (∀ i, (u i false).A = 0 ∨ (u i false).B = 0))

/-- The version for arbitrary rational generators. -/
def GeneratorCharge (g : Program a b m) (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (M : MvPolynomial (Fin 2) k) (r : ℕ) (z : Fin (size a b m) → E)
    (u : Fin m → Bool → Rate) (y : ι → E) : Prop :=
  let total := ∑ i, g.gridCharge O M r z u i
  (2 * (r : ℤ) ≤ total ∧ ((∃ j, 0 < w O (y j)) → 2 * (r : ℤ) < total)) ∨
  ((∀ j, z j ∈ O) ∧ (∀ i, (u i false).A = 0 ∨ (u i false).B = 0) ∧ ∀ j, y j ∈ O)

theorem PartialSufficient.generators {u : Fin m → Bool → Rate} {pole : Prop}
    (h : g.PartialSufficient O M r z u pole) {y : ι → E}
    (he : (∃ i, 0 < w O (y i)) → pole) (hi : (∀ j, z j ∈ O) → ∀ j, y j ∈ O) :
    g.GeneratorCharge O M r z u y := by
  rcases h with ⟨hl,hs⟩ | ⟨hz,ho⟩
  · exact .inl ⟨hl,fun h => hs (he h)⟩
  · exact .inr ⟨hz,ho,hi hz⟩

theorem GeneratorCharge.estimate {u : Fin m → Bool → Rate} {y : ι → E}
    (hs : g.GeneratorCharge O M r z u y) (hM : M ≠ 0)
    (hord : ∀ dir, ∃ p, g.Ordered dir p) (hc : g.CutCompatible H z)
    (hD : (Matrix.of fun i j => D i (g.frame z j)) = 1)
    (hd : Maximum O D d) (hb : OverPins k z O)
    (hu : ∀ i t, FullRate O H (g.pairAt z i t) (u i t)) :
    let m := w O (g.multiplier M z)
    let N := w O (g.normalizer H z)
    m - 2*r*N ≤ 2*r*d ∧ ((∃ j, 0 < w O (y j)) → m - 2*r*N < 2*r*d) := by
  rcases hs with ⟨hl,he⟩ | ⟨hz,ho,hy⟩
  · have hsum := cost_sum_le hord hc hD hd hb (fun i t => (hu i t).toRealized)
    rw [sum_charge hM (fun i t => (hu i t).hi)] at hl he
    have hh := mul_le_mul_of_nonneg_left hsum (Int.natCast_nonneg r)
    dsimp only
    exact ⟨by linarith only [hl,hh], fun hp => by linarith only [he hp,hh]⟩
  · have hs : g.Sufficient O M r z u := .inr ⟨hz,ho⟩
    refine ⟨(hs.estimate hM hord hc hD hd hb hu).1,?_⟩
    rintro ⟨j,hj⟩
    exact (not_lt_of_ge ((w_nonpos_iff O _).mpr (hy j)) hj).elim

/-- One finite family may be chosen for each generated history. Its choice
is independent of the valuation testing the pluricanonical section. -/
def PartialCharged (g : Program a b m) (H M : MvPolynomial (Fin 2) k)
    (r : ℕ) (ι : Type) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (x : Fin (size a b m) → K),
    g.CutCompatible H x → AlgebraicIndependent k (g.cutProjection x) →
    adjoin k (Set.range x) = ⊤ →
    ∃ y : ι → K, Algebra.IsAlgebraic (adjoin (boundaryField k x) (Set.range y)) K ∧
      ∀ (V : ValuationSubring K) [IsDiscreteValuationRing V], OverPins k x V →
      ∀ u : Fin m → Bool → Rate, (∀ i t, FullRate V H (g.pairAt x i t) (u i t)) →
        g.GeneratorCharge V M r x u y

/-- A local estimate may use different sweeps at different valuations.
The multiplier and the family of generators are fixed before making this choice. -/
def BoundedGenerators (g : Program a b m) (H M : MvPolynomial (Fin 2) k)
    (r : ℕ) (ι : Type) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (x : Fin (size a b m) → K),
    g.CutCompatible H x → AlgebraicIndependent k (g.cutProjection x) →
    adjoin k (Set.range x) = ⊤ →
    ∃ y : ι → K, Algebra.IsAlgebraic (adjoin (boundaryField k x) (Set.range y)) K ∧
      ∀ (V : ValuationSubring K) [IsDiscreteValuationRing V], OverPins k x V →
      ∀ u : Fin m → Bool → Rate, (∀ i t, FullRate V H (g.pairAt x i t) (u i t)) →
      ∀ D : Fin (dim a b m) → Derivation k K K,
        (Matrix.of fun i j => D i (g.frame x j)) = 1 →
        ∀ d, Maximum V D d →
          let W := w V (g.multiplier M x) - 2*r*w V (g.normalizer H x)
          W ≤ 2*r*d ∧ ((∃ j, 0 < w V (y j)) → W < 2*r*d)

private theorem enlarge_pins (z : Fin (size a b m) → E) (y : ι → E)
    (L : Type) [Field L] [Algebra k L] [Algebra L E] [IsScalarTower k L E]
    (hb : ∀ x ∈ boundaryField k z, x ∈ Set.range (algebraMap L E))
    (ha : Algebra.IsAlgebraic (adjoin (boundaryField k z) (Set.range y)) E) :
    Algebra.IsAlgebraic (adjoin L (Set.range y)) E := by
  let T := adjoin (boundaryField k z) (Set.range y)
  let U := adjoin L (Set.range y)
  have hle : T.restrictScalars k ≤ U.restrictScalars k := by
    unfold T boundaryField
    rw [IntermediateField.adjoin_adjoin_left]
    apply adjoin_le_iff.mpr
    rintro x (hx | hy)
    · obtain ⟨a,rfl⟩ := hb x (subset_adjoin k _ hx)
      exact U.algebraMap_mem a
    · exact subset_adjoin L _ hy
  have hs : (T.restrictScalars k).toSubalgebra ≤ (U.restrictScalars k).toSubalgebra := hle
  exact ⟨fun x => IsAlgebraic.tower_top_of_subalgebra_le hs (ha.isAlgebraic x)⟩

private theorem BoundedGenerators.generated [CharZero k] [Finite ι]
    (h : g.BoundedGenerators H M r ι) (strict : StrictAbsoluteGT)
    (hH : ∀ i, H.degreeOf i ≠ 0)
    (hM : M ≠ 0) (hr : 0 < r) (hc : g.CutCompatible H z)
    (hp : AlgebraicIndependent k (g.cutProjection z)) (ht : adjoin k (Set.range z) = ⊤)
    (L : Type) [Field L] [Algebra k L] [Algebra L E] [IsScalarTower k L E]
    (hl : ∀ x ∈ boundaryField k z, x ∈ Set.range (algebraMap L E)) :
    GeneralType L E := by
  have hz := g.frame_basis (hH 1) hc hp ht
  obtain ⟨D,hD⟩ := FormFrame.exists_dual hz
  obtain ⟨y,ha,hy⟩ := h E z hc hp ht
  let := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  have he : Set.range (y ∘ e) = Set.range y := by
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
  have hi := g.pairAt_independent (hH 1) hc hp
  have hm := multiplier_ne_zero hM hi
  have hN := pow_ne_zero (2*r) (g.normalizer_ne_zero hH hc hp)
  have hr' : 0 < 2*r := by omega
  refine strict k E L _ _ (2*r) _ D (y ∘ e) (g.multiplier M z / g.normalizer H z ^ (2*r))
    ?_ hz hD ?_ hr' (div_ne_zero hm hN) ?_
  · rw [← ht]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  · rw [he]
    exact enlarge_pins z y L hl ha
  intro O hO hL _
  have hb : OverPins k z O := by
    intro x hx
    obtain ⟨a,rfl⟩ := hl x hx
    exact hL a
  have hj : (FormFrame.jacobian D (g.frame z)).det ≠ 0 := by
    rw [hD,det_one]
    exact one_ne_zero
  apply strictBound_of_maximum O D hj hr' (div_ne_zero hm hN) (y ∘ e)
  intro d hd
  choose u hu using fun i t => exists_fullRate hd hz hH (hi i t)
  rw [w_div O hm hN, w_pow]
  push_cast
  have hest := hy O hb u hu D hD d hd
  exact ⟨hest.1,fun ⟨i,hi⟩ => hest.2 ⟨e i,hi⟩⟩

/-- Apply the strict criterion inside the field generated by the history,
even when the ambient field of the original coordinates is larger. -/
theorem BoundedGenerators.boundary [CharZero k] [Finite ι]
    (h : g.BoundedGenerators H M r ι) (strict : StrictAbsoluteGT)
    (hH : ∀ i, H.degreeOf i ≠ 0)
    (hM : M ≠ 0) (hr : 0 < r) : g.BoundaryGT H := by
  intro K _ _ x hc hp
  let A := boundaryField k x
  let T := adjoin A (Set.range x)
  let z : Fin (size a b m) → T := fun i => ⟨x i, subset_adjoin A _ (Set.mem_range_self i)⟩
  let f : T →ₐ[k] K := T.val.restrictScalars k
  have he (a b : T) : f (aeval ![a,b] H) = aeval ![f a,f b] H := by
    have he' : f.comp (aeval ![a,b]) = aeval ![f a,f b] := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      fin_cases i <;> rfl
    exact DFunLike.congr_fun he' H
  have hcomp : g.CutCompatible H z := by
    intro i
    refine ⟨fun j h₁ h₂ => Subtype.ext ((hc i).1 j h₁ h₂), ?_⟩
    apply (show Function.Injective f from f.injective)
    rw [he, he]
    exact (hc i).2
  have hind : AlgebraicIndependent k (g.cutProjection z) := by
    apply AlgebraicIndependent.of_comp f
    have hw : f ∘ g.cutProjection z = g.cutProjection x := by
      funext i
      cases i <;> rfl
    rwa [hw]
  have ht : adjoin k (Set.range z) = ⊤ := by
    apply IntermediateField.lift_injective (T.restrictScalars k)
    erw [IntermediateField.lift_adjoin k (T.restrictScalars k), IntermediateField.lift_top,
      ← Set.range_comp]
    change adjoin k (Set.range x) = (adjoin (boundaryField k x) (Set.range x)).restrictScalars k
    unfold boundaryField
    rw [IntermediateField.adjoin_adjoin_left, Set.union_eq_self_of_subset_left]
    rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩) <;> exact Set.mem_range_self _
  apply h.generated strict hH hM hr hcomp hind ht A
  let e := IsScalarTower.toAlgHom k A T
  suffices boundaryField k z ≤ e.fieldRange from fun _ hx => this hx
  apply adjoin_le_iff.mpr
  rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
  · exact ⟨⟨cut x 0 j, subset_adjoin k _ (.inl (Set.mem_range_self j))⟩,rfl⟩
  · exact ⟨⟨cut x (Fin.last m) j, subset_adjoin k _ (.inr (Set.mem_range_self j))⟩,rfl⟩

/-- Crossed sweeps supply the estimate at all valuations in this case. -/
theorem PartialCharged.boundary [CharZero k] [Finite ι]
    (h : g.PartialCharged H M r ι) (strict : StrictAbsoluteGT)
    (hord : ∀ dir, ∃ p, g.Ordered dir p) (hH : ∀ i, H.degreeOf i ≠ 0)
    (hM : M ≠ 0) (hr : 0 < r) : g.BoundaryGT H := by
  apply BoundedGenerators.boundary (ι := ι) _ strict hH hM hr
  intro K _ _ x hc hp ht
  obtain ⟨y,ha,hy⟩ := h K x hc hp ht
  refine ⟨y,ha,?_⟩
  intro V _ hb u hu D hD d hd
  exact (hy V hb u hu).estimate hM hord hc hD hd hb hu

end ER.Program
