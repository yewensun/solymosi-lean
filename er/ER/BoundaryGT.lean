import ER.MovingGridGT

/-!
# The intrinsic field of the exterior vertices
The projection can have a non-dominant image. We use the actual values in
the given field to define its field of rational functions.
-/
namespace ER.Program
open IntermediateField MvPolynomial UniformBombieriLang.BirationalTypes

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {a b m : ℕ}

/-- The field of the boundary image, including any relations among its coordinates. -/
noncomputable abbrev boundaryField (k : Type) [Field k] [Algebra k E]
    (z : Fin (size a b m) → E) : IntermediateField k E :=
  adjoin k (Set.range (cut z 0) ∪ Set.range (cut z (Fin.last m)))

/-- The generic fiber of the map to the boundary image. -/
def BoundaryGT (g : Program a b m) (H : MvPolynomial (Fin 2) k) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (z : Fin (size a b m) → K),
    g.CutCompatible H z → AlgebraicIndependent k (g.cutProjection z) →
    GeneralType (boundaryField k z) (adjoin (boundaryField k z) (Set.range z))

theorem restrict_adjoin_top [CharZero k] (restrict : RestrictGT)
    (L : Type) [Field L] [Algebra k L] [Algebra L E] [IsScalarTower k L E]
    (T : IntermediateField k E) (S : Set E) (hs : S.Finite)
    (hT : ∀ x ∈ T, x ∈ Set.range (algebraMap L E))
    (h : GeneralType T (adjoin T S)) (gen : adjoin L S = ⊤) : GeneralType L E := by
  let M := adjoin L S
  have hM : GeneralType L M := restrict_adjoin_gt restrict L T S hs hT h
  have hj : adjoin L (Set.range M.val) = ⊤ := by
    apply top_unique
    intro x _
    have hx : x ∈ M := by unfold M; rw [gen]; exact mem_top
    exact subset_adjoin L _ ⟨⟨x,hx⟩,rfl⟩
  have ha : Algebra.IsAlgebraic (adjoin L (Set.range M.val)) E := by
    rw [hj]
    constructor
    intro x
    exact isAlgebraic_algebraMap (⟨x,mem_top⟩ : (⊤ : IntermediateField L E))
  have fg : (⊤ : IntermediateField L E).FG := by
    rw [← gen]
    exact fg_adjoin_of_finite hs
  have : CharZero L := Algebra.charZero_of_charZero k L
  exact restrict L L E M M.val hM fg ha

theorem pinned_of_boundary [CharZero k] (restrict : RestrictGT)
    (g : Program a b m) {H : MvPolynomial (Fin 2) k} (h : g.BoundaryGT H) :
    g.PinnedGT H := by
  intro L K _ _ _ _ _ _ _ _ z hz hc hp hl hr
  refine restrict_adjoin_top restrict L (boundaryField k z) _ (Set.finite_range z)
    ?_ (h K z hc hp) hz
  let e := IsScalarTower.toAlgHom k L K
  suffices boundaryField k z ≤ e.fieldRange from fun _ hx => this hx
  apply adjoin_le_iff.mpr
  rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact hl j
  · exact hr j

end ER.Program
