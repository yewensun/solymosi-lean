import ER.HistoryTransport
import ER.BoundaryGT
import ER.RowWitness

/-!
# Descent from a single generic history

Both cuts are ordered lists, even if some of the values coincide. When
one witness has independent exterior coordinates, history transport gives
the same independence in every generic history. The expected relative
dimension then follows by taking transcendence degrees in a tower.
-/

namespace ER.Program

open IntermediateField MvPolynomial UniformBombieriLang.BirationalTypes PlaneTransport

variable {k E K : Type} [Field k] [Field E] [Field K] [Algebra k E] [Algebra k K]
variable {a b m : ℕ} {H : MvPolynomial (Fin 2) k}
variable {z : Fin (size a b m) → E} {v : Fin (size a b m) → K}

/-- The ordered pair of cuts whose entries generate the boundary field. -/
def boundaryValues (v : Fin (size a b m) → K) :
    Fin (width a b) ⊕ Fin (width a b) → K :=
  Sum.elim (cut v 0) (cut v (Fin.last m))

theorem boundaryField_eq (k : Type) [Field k] [Algebra k K]
    (v : Fin (size a b m) → K) :
    boundaryField k v = adjoin k (Set.range (boundaryValues v)) := by
  rw [boundaryValues, Set.Sum.elim_range]

omit [Field K] in
theorem boundary_subset (v : Fin (size a b m) → K) :
    Set.range (boundaryValues v) ⊆ Set.range v := by
  rintro _ ⟨i,rfl⟩
  cases i <;> exact Set.mem_range_self _

theorem trdeg_independent_adjoin {ι : Type} {x : ι → K} (hx : AlgebraicIndependent k x) :
    Algebra.trdeg k (adjoin k (Set.range x)) = Cardinal.mk ι := by
  let A := adjoin k (Set.range x)
  let y : ι → A := fun i => ⟨x i, subset_adjoin _ _ (Set.mem_range_self i)⟩
  have hy : AlgebraicIndependent k y := AlgebraicIndependent.of_comp A.val hx
  have hg : adjoin k (Set.range y) = ⊤ := by
    apply lift_injective A
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have hb : IsTranscendenceBasis k y := by
    apply isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
    refine ⟨hy, ⟨fun a => isAlgebraic_adjoin_iff.mp ?_⟩⟩
    rw [hg]
    exact isAlgebraic_algebraMap (⟨a,mem_top⟩ : (⊤ : IntermediateField k A))
  exact hb.cardinalMk_eq_trdeg.symm

theorem boundary_trdeg (hb : AlgebraicIndependent k (boundaryValues v)) :
    Algebra.trdeg k (boundaryField k v) = ↑(width a b + width a b) := by
  rw [boundaryField_eq, trdeg_independent_adjoin hb, Cardinal.mk_fintype]
  simp

theorem field_trdeg_add (k A M : Type) [Field k] [Field A] [Field M]
    [Algebra k A] [Algebra A M] [Algebra k M] [IsScalarTower k A M] :
    Algebra.trdeg k A + Algebra.trdeg A M = Algebra.trdeg k M :=
  trdeg_add_eq k A

theorem history_trdeg (g : Program a b m) (hd : H.degreeOf 1 ≠ 0)
    (hc : g.CutCompatible H v) (hp : AlgebraicIndependent k (g.cutProjection v)) :
    Algebra.trdeg k (adjoin k (Set.range v)) = ↑(width a b + m) := by
  let A := adjoin k (Set.range (g.cutProjection v))
  let M := adjoin A (Set.range v)
  have hM : M.restrictScalars k = adjoin k (Set.range v) := by
    unfold M A
    rw [adjoin_adjoin_left, Set.union_eq_self_of_subset_left]
    rintro _ ⟨i,rfl⟩
    cases i <;> exact Set.mem_range_self _
  have hfin : FiniteDimensional A M := g.history_finite hd hc hp
  have ha : Algebra.trdeg k A = ↑(width a b + m) := by
    rw [trdeg_independent_adjoin hp, Cardinal.mk_fintype]
    simp
  rw [← hM]
  change Algebra.trdeg k M = _
  rw [← field_trdeg_add k A M, trdeg_eq_zero (R := A) (A := M), add_zero, ha]

private theorem card_sub {c : Cardinal} {r s : ℕ} (h : ↑r + c = ↑s) : c = ↑(s - r) := by
  have hc : c < Cardinal.aleph0 := by
    apply lt_of_le_of_lt (le_add_self (a := c) (b := (r : Cardinal)))
    rw [h]
    exact Cardinal.natCast_lt_aleph0
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hc
  rw [← Nat.cast_add, Nat.cast_inj] at h
  rw [show s - r = n by omega]

theorem history_restrict (k : Type) [Field k] [Algebra k E]
    (z : Fin (size a b m) → E) :
    (adjoin (boundaryField k z) (Set.range z)).restrictScalars k = adjoin k (Set.range z) := by
  rw [boundaryField_eq, adjoin_adjoin_left,
    Set.union_eq_self_of_subset_left (boundary_subset z)]

theorem relative_history_trdeg (g : Program a b m) (hd : H.degreeOf 1 ≠ 0)
    (hc : g.CutCompatible H v) (hp : AlgebraicIndependent k (g.cutProjection v))
    (hb : AlgebraicIndependent k (boundaryValues v)) :
    Algebra.trdeg (boundaryField k v) (adjoin (boundaryField k v) (Set.range v)) =
      ↑(m - width a b) := by
  let B := boundaryField k v
  let M := adjoin B (Set.range v)
  have hm : Algebra.trdeg k M = ↑(width a b + m) := by
    change Algebra.trdeg k (M.restrictScalars k) = _
    rw [history_restrict]
    exact g.history_trdeg hd hc hp
  have he := field_trdeg_add k B M
  rw [hm, boundary_trdeg hb] at he
  simpa only [Nat.add_sub_add_left] using card_sub he

private theorem independent_of_tracks {ι : Type} {x : ι → E} {y : ι → K}
    {A : IntermediateField k E} {φ : A →ₐ[k] K}
    (h : ∀ i, Tracks φ (x i) (y i)) (hy : AlgebraicIndependent k y) :
    AlgebraicIndependent k x := by
  apply algebraicIndependent_iff.mpr
  intro P hP
  obtain ⟨a, ha, ha'⟩ := tracks_aeval h P
  have haz : a = 0 := Subtype.ext (ha.trans hP)
  apply algebraicIndependent_iff.mp hy P
  rw [← ha', haz, map_zero]

private theorem maps_adjoin {ι : Type} {x : ι → E} {F : IntermediateField k K}
    (j : adjoin k (Set.range x) →ₐ[k] K)
    (hx : ∀ i, j ⟨x i, subset_adjoin _ _ (Set.mem_range_self i)⟩ ∈ F) :
    ∀ c, j c ∈ F := by
  let A := adjoin k (Set.range x)
  let y : ι → A := fun i => ⟨x i, subset_adjoin _ _ (Set.mem_range_self i)⟩
  have hg : adjoin k (Set.range y) = ⊤ := by
    apply lift_injective A
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have he : adjoin k (Set.range y) ≤ comap j F := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact hx i
  rw [hg] at he
  exact fun c => he (mem_top (x := c))

private theorem maps_adjoin_of_eq {ι : Type} {x : ι → E} {F : IntermediateField k K}
    {B : IntermediateField k E} (he : B = adjoin k (Set.range x)) (j : B →ₐ[k] K)
    (hx : ∀ i, ∀ hi : x i ∈ B, j ⟨x i, hi⟩ ∈ F) :
    ∀ c, j c ∈ F := by
  subst B
  exact maps_adjoin j (fun i => hx i _)

private theorem descend_along [CharZero k] (desc : DescendGT)
    {B M : Type} [Field B] [Field M] [Algebra k B] [Algebra k M] [Algebra B M]
    [IsScalarTower k B M] (F : IntermediateField k K) (j : M →ₐ[k] K)
    (hb : ∀ x : B, j (algebraMap B M x) ∈ F)
    (hfg : (⊤ : IntermediateField B M).FG) (hg : adjoin F (Set.range j) = ⊤)
    (htr : Algebra.trdeg F K = Algebra.trdeg B M) (hgt : GeneralType F K) :
    GeneralType B M := by
  let ψ := j.comp (IsScalarTower.toAlgHom k B M)
  let f : B →ₐ[k] F := ψ.codRestrict F.toSubalgebra hb
  let : Algebra B F := f.toRingHom.toAlgebra
  let : Algebra B K := ψ.toRingHom.toAlgebra
  have : IsScalarTower B F K := .of_algebraMap_eq (fun _ => rfl)
  have : CharZero B := Algebra.charZero_of_charZero k B
  let l : M →ₐ[B] K := { j.toRingHom with commutes' := fun _ => rfl }
  exact desc B F K M l hfg hg htr hgt

variable [CharZero k] [IsAlgClosed k]

/-- It suffices to construct one generic history with independent exterior
coordinates. The witness may be defined over a larger coefficient field
provided the dimension over that field is the expected one. -/
theorem boundary_of_generic (desc : DescendGT) (g : Program a b m)
    (hH : IndecompOver H) (hd : H.degreeOf 1 ≠ 0)
    (hc : g.CutCompatible H v) (hp : AlgebraicIndependent k (g.cutProjection v))
    (hb : AlgebraicIndependent k (boundaryValues v)) (F : IntermediateField k K)
    (hF : boundaryField k v ≤ F) (gen : adjoin F (Set.range v) = ⊤)
    (htr : Algebra.trdeg F K = ↑(m - width a b)) (hgt : GeneralType F K) :
    g.BoundaryGT H := by
  intro L _ _ z hc' hp'
  obtain ⟨φ,hφ⟩ := g.history_transport hH hd hc' hp' hc hp
  let B := boundaryField k z
  let M := adjoin B (Set.range z)
  let j : M →ₐ[k] K := φ.comp (inclusion (history_restrict k z).le)
  have hj (i) : j ⟨z i, subset_adjoin _ _ (Set.mem_range_self i)⟩ = v i := hφ i
  have hs (i) : Tracks φ (boundaryValues z i) (boundaryValues v i) := by
    cases i with
    | inl l => exact ⟨_,rfl,hφ (cell 0 l)⟩
    | inr l => exact ⟨_,rfl,hφ (cell (Fin.last m) l)⟩
  have hb' := independent_of_tracks hs hb
  have hbase : ∀ x : B, j (algebraMap B M x) ∈ F := by
    let ψ := j.comp (IsScalarTower.toAlgHom k B M)
    change ∀ x : B, ψ x ∈ F
    apply maps_adjoin_of_eq (boundaryField_eq k z) ψ
    intro i hi
    have hh : ψ ⟨boundaryValues z i,hi⟩ = boundaryValues v i := by
      cases i with
      | inl l => exact hφ (cell 0 l)
      | inr l => exact hφ (cell (Fin.last m) l)
    rw [hh]
    apply hF
    rw [boundaryField_eq]
    exact subset_adjoin k _ (Set.mem_range_self _)
  have hg : adjoin F (Set.range j) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply adjoin.mono
    rintro _ ⟨i,rfl⟩
    exact ⟨_,hj i⟩
  have hfg : (⊤ : IntermediateField B M).FG :=
    fg_top_iff.mpr (essFiniteType_iff.mpr (fg_adjoin_of_finite (Set.finite_range z)))
  exact descend_along (B := B) (M := M) desc F j hbase hfg hg
    (htr.trans (g.relative_history_trdeg hd hc' hp' hb').symm) hgt

end ER.Program
