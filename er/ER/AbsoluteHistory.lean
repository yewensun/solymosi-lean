import ER.StrictAbsoluteGT
import ER.BoundaryGT

/-!
# Testing a pinned network by an absolute pluricanonical form

Every valuation trivial on the actual boundary field is trivial on each
of its coordinates. The chosen dual frame is the one from sampling order.
-/
namespace ER.Program

open IntermediateField MvPolynomial AbsoluteFrame

variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {a b m : ℕ} {H : MvPolynomial (Fin 2) k} {z : Fin (size a b m) → K}

abbrev dim (a b m : ℕ) := width a b + m

def frame (g : Program a b m) (z : Fin (size a b m) → K) : Fin (dim a b m) → K :=
  g.cutProjection z ∘ finSumFinEquiv.symm

theorem frame_basis (g : Program a b m) (hH : H.degreeOf 1 ≠ 0)
    (hc : g.CutCompatible H z) (hp : AlgebraicIndependent k (g.cutProjection z))
    (ht : adjoin k (Set.range z) = ⊤) : IsTranscendenceBasis k (g.frame z) := by
  apply IsTranscendenceBasis.comp_equiv
  apply isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
  refine ⟨hp,?_⟩
  let L := adjoin k (Set.range (g.cutProjection z))
  have htop : adjoin L (Set.range z) = ⊤ := adjoin_eq_top_of_adjoin_eq_top k ht
  have hd : FiniteDimensional L (adjoin L (Set.range z)) := g.history_finite hH hc hp
  constructor
  intro x
  have hx : x ∈ adjoin L (Set.range z) := by rw [htop]; exact mem_top
  apply IntermediateField.isAlgebraic_adjoin_iff.mp
  exact (isAlgebraic_iff_isIntegral.mp (Algebra.IsAlgebraic.isAlgebraic
    (R := L) (⟨x,hx⟩ : adjoin L (Set.range z)))).map
      (adjoin L (Set.range z)).val |>.isAlgebraic

/-- Use the valuation's actual restriction to the field of pins. -/
def OverPins (k : Type) [Field k] [Algebra k K] (z : Fin (size a b m) → K)
    (O : ValuationSubring K) : Prop :=
  ∀ x ∈ boundaryField k z, x ∈ O

/-- Existence of a differential form for each generated history. -/
def AbsoluteForms (g : Program a b m) (H : MvPolynomial (Fin 2) k) : Prop :=
  ∀ (E : Type) [Field E] [Algebra k E] (w : Fin (size a b m) → E),
    g.CutCompatible H w → AlgebraicIndependent k (g.cutProjection w) →
    adjoin k (Set.range w) = ⊤ →
    ∀ D : Fin (dim a b m) → Derivation k E E,
      (Matrix.of fun i j => D i (g.frame w j)) = 1 →
      ∃ (r : ℕ) (G : E), 0 < r ∧ G ≠ 0 ∧
        ∀ O : ValuationSubring E, IsDiscreteValuationRing O →
          OverPins k w O → Divisorial k (dim a b m) O → StrictBound O D r G w

theorem boundary_of_absolute [CharZero k] (g : Program a b m) (ag : StrictAbsoluteGT)
    (hH : H.degreeOf 1 ≠ 0) (h : g.AbsoluteForms H) : g.BoundaryGT H := by
  intro E _ _ z hc hp
  let A := boundaryField k z
  let M := adjoin A (Set.range z)
  let w : Fin (size a b m) → M := fun i => ⟨z i, subset_adjoin A _ (Set.mem_range_self i)⟩
  let ι : M →ₐ[k] E := (M.val).restrictScalars k
  have he (x y : M) : ι (aeval ![x,y] H) = aeval ![ι x,ι y] H := by
    have he' : ι.comp (aeval ![x,y]) = aeval ![ι x,ι y] := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      fin_cases i <;> rfl
    exact DFunLike.congr_fun he' H
  have hcomp : g.CutCompatible H w := by
    intro i
    refine ⟨fun j h₁ h₂ => Subtype.ext ((hc i).1 j h₁ h₂), ?_⟩
    apply (show Function.Injective ι from ι.injective)
    rw [he, he]
    exact (hc i).2
  have hind : AlgebraicIndependent k (g.cutProjection w) := by
    apply AlgebraicIndependent.of_comp ι
    have hw : ι ∘ g.cutProjection w = g.cutProjection z := by
      funext i
      cases i <;> rfl
    rwa [hw]
  have ht : adjoin k (Set.range w) = ⊤ := by
    apply lift_injective (M.restrictScalars k)
    erw [lift_adjoin k (M.restrictScalars k), lift_top, ← Set.range_comp]
    change adjoin k (Set.range z) = (adjoin (boundaryField k z) (Set.range z)).restrictScalars k
    unfold boundaryField
    rw [adjoin_adjoin_left, Set.union_eq_self_of_subset_left]
    rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩) <;> exact Set.mem_range_self _
  have hfr := g.frame_basis hH hcomp hind ht
  obtain ⟨D,hD⟩ := FormFrame.exists_dual hfr
  obtain ⟨r,G,hr,hG,hb⟩ := h M w hcomp hind ht D hD
  refine ag k M A _ _ r _ D w G ?_ hfr hD ?_ hr hG ?_
  · rw [← ht]
    exact fg_adjoin_of_finite (Set.finite_range _)
  · rw [adjoin_eq_top_of_adjoin_eq_top k ht]
    constructor
    intro x
    exact isAlgebraic_algebraMap (⟨x,mem_top⟩ : (⊤ : IntermediateField A M))
  intro O hO hA div
  apply hb O hO _ div
  let e := IsScalarTower.toAlgHom k A M
  have le : boundaryField k w ≤ e.fieldRange := by
    apply adjoin_le_iff.mpr
    rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨⟨cut z 0 j, subset_adjoin k _ (.inl (Set.mem_range_self j))⟩,rfl⟩
    · exact ⟨⟨cut z (Fin.last m) j, subset_adjoin k _ (.inr (Set.mem_range_self j))⟩,rfl⟩
  intro x hx
  obtain ⟨a,rfl⟩ := le hx
  exact hA a

end ER.Program
