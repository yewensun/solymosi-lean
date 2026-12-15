import ER.VertexProjection

/-!
# From general type on vertices to the boundary criterion

A compatible trajectory and its values on the program vertices generate
the same field. We compute the vertex statement inside the field generated
by the trajectory, and compare the two embeddings of the boundary field.
-/

namespace Solymosi
open ER.Program MvPolynomial IntermediateField UniformBombieriLang.BirationalTypes

theorem boundary_of_vertices {k : Type} [Field k] [CharZero k] {a b m : ℕ}
    (g : ER.Program a b m) {H : MvPolynomial (Fin 2) k}
    (restrict : ER.RestrictGT) (h1 : H.degreeOf 1 ≠ 0)
    (h : ∀ (E : Type) [Field E] [Algebra k E] (x : Vertex a b m → E),
      (∀ i, aeval x (g.vertexPoly (fun _ => H) i) = 0) →
      (∀ j, Transcendental k (x j)) →
      adjoin k (Set.range x) = ⊤ →
      AlgebraicIndependent k (g.cutProjection (g.trajectory x)) →
      GeneralType (boundaryField k (g.trajectory x)) E) :
    g.BoundaryGT H := by
  intro E _ _ z hc hp
  let A := boundaryField k z
  let M := adjoin A (Set.range z)
  let w : Fin (size a b m) → M := fun i => ⟨z i, subset_adjoin A _ (Set.mem_range_self i)⟩
  let ι : M →ₐ[k] E := M.val.restrictScalars k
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
  have hw : g.trajectory (g.value w) = w := by
    funext l
    obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv (m := m+1) (n := width a b)).surjective l
    change cut (g.trajectory (g.value w)) i j = cut w i j
    rw [cut_trajectory, g.value_live hcomp]
  have hpoly : ∀ i, aeval (g.value w) (g.vertexPoly (fun _ => H) i) = 0 := by
    intro i
    rw [aeval_vertexPoly, sub_eq_zero, g.value_inX hcomp, g.value_inY hcomp,
      value_outX, value_outY]
    exact (hcomp i).2
  have htrans : ∀ j, Transcendental k (g.value w j) := by
    intro v
    rcases vertex_cases v with ⟨j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · rw [value_start]
      exact (g.cut_independent h1 hcomp hind 0).transcendental j
    · rw [value_outX]
      exact (g.cut_independent h1 hcomp hind i.succ).transcendental _
    · rw [value_outY]
      exact (g.cut_independent h1 hcomp hind i.succ).transcendental _
  have hgen : adjoin k (Set.range (g.value w)) = ⊤ := by
    rw [← g.range_trajectory_eq (g.value w), hw]
    exact ht
  have hgt := h M (g.value w) hpoly htrans hgen (by rw [hw]; exact hind)
  rw [hw] at hgt
  -- The pin coordinates in M are precisely the images of the original pins.
  let T := boundaryField k w
  let e := IsScalarTower.toAlgHom k A M
  have hle : T ≤ e.fieldRange := by
    apply adjoin_le_iff.mpr
    rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨⟨cut z 0 j, subset_adjoin k _ (.inl (Set.mem_range_self j))⟩,rfl⟩
    · exact ⟨⟨cut z (Fin.last m) j, subset_adjoin k _ (.inr (Set.mem_range_self j))⟩,rfl⟩
  let ρ := (AlgEquiv.ofInjectiveField e).symm.toAlgHom.comp (inclusion hle)
  have hρ (t : T) : algebraMap A M (ρ t) = (t : M) := by
    exact congrArg Subtype.val ((AlgEquiv.ofInjectiveField e).apply_symm_apply (inclusion hle t))
  let : Algebra T A := ρ.toRingHom.toAlgebra
  let : IsScalarTower T A M := IsScalarTower.of_algebraMap_eq (fun t => (hρ t).symm)
  let : CharZero M := Algebra.charZero_of_charZero k M
  have hfg : (⊤ : IntermediateField A M).FG :=
    fg_top_iff.mpr (essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range z)))
  refine restrict T A M M (AlgHom.id T M) hgt hfg ?_
  have hj : adjoin A (Set.range (AlgHom.id T M)) = ⊤ := by
    apply top_unique
    exact fun x _ => subset_adjoin A _ ⟨x,rfl⟩
  rw [hj]
  constructor
  intro x
  exact isAlgebraic_algebraMap (⟨x,mem_top⟩ : (⊤ : IntermediateField A M))

end Solymosi
