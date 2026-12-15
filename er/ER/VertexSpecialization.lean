import ER.VertexProjection
import ER.VertexDeformed
import ER.SeriesBoundary

/-!
# Specialization of a vertex system with fixed boundary

The special equations may differ from gate to gate. On the generic
fiber an affine change at each vertex takes their common solution into
the given constant program. Scaling coefficients may vary by vertex.
-/

namespace ER.Program

open IntermediateField UniformBombieriLang.BirationalTypes
open MvPolynomial (aeval)

variable {a b m : ℕ} {k K S T : Type} [Field k] [Field K] [Field S] [Field T]

section Scale

variable [Algebra k K] {I : Type} {α c : I → k} {r : I → ℕ}
variable {t : K} {u v : I → K}

private theorem vertex_recovery (hc : ∀ i, c i ≠ 0) (ht : t ≠ 0)
    (hv : ∀ i, v i = algebraMap k K (α i) + algebraMap k K (c i) * t ^ r i * u i)
    {F : IntermediateField k K} (hm : t ∈ F) (i : I) (hi : v i ∈ F) : u i ∈ F := by
  have hn := mul_ne_zero ((map_ne_zero_iff _ (algebraMap k K).injective).mpr (hc i))
    (pow_ne_zero (r i) ht)
  have h := F.div_mem (F.sub_mem hi (F.algebraMap_mem (α i)))
    (F.mul_mem (F.algebraMap_mem (c i)) (F.pow_mem hm (r i)))
  rwa [hv, add_sub_cancel_left, zpow_natCast, mul_div_cancel_left₀ _ hn] at h

private theorem vertex_residue_independent [Algebra k S] {O : ValuationSubring K}
    {J : Type} [Finite J] {x : I → S}
    (φ : O →+* S) (hloc : IsLocalHom φ)
    (hconst : ∀ b : k, ∃ h, φ ⟨algebraMap k K b,h⟩ = algebraMap k S b)
    (hred : ∀ i, ∃ h, φ ⟨u i,h⟩ = x i) (hn : t⁻¹ ∉ O)
    (hc : ∀ i, c i ≠ 0) (ht : t ≠ 0)
    (hv : ∀ i, v i = algebraMap k K (α i) + algebraMap k K (c i) * t ^ r i * u i)
    (j : J → I) (hx : AlgebraicIndependent k (x ∘ j)) :
    AlgebraicIndependent k (v ∘ j) := by
  apply independent_of_reduction_parameter (y := u ∘ j) φ hloc hconst
    (fun l => hred (j l)) hx hn
  intro l
  exact vertex_recovery hc ht hv (subset_adjoin k _ (.inr rfl)) (j l)
    (subset_adjoin k _ (.inl (Set.mem_range_self l)))

variable [Algebra k T] [Algebra T K] [IsScalarTower k T K]

private theorem vertex_generation {J : Type} {β : J → T} (j : J → I)
    (hβ : adjoin k (Set.range β) = ⊤) (hpin : ∀ p, u (j p) = algebraMap T K (β p))
    (gen : adjoin T (Set.range u ∪ {t}) = ⊤) (hc : ∀ i, c i ≠ 0) (ht : t ≠ 0)
    (hv : ∀ i, v i = algebraMap k K (α i) + algebraMap k K (c i) * t ^ r i * u i) :
    adjoin k (Set.range v ∪ {t}) = ⊤ := by
  let F := adjoin k (Set.range v ∪ {t})
  have hm : t ∈ F := subset_adjoin k _ (.inr rfl)
  have hu (i) : u i ∈ F :=
    vertex_recovery hc ht hv hm i (subset_adjoin k _ (.inl (Set.mem_range_self i)))
  let e := IsScalarTower.toAlgHom k T K
  have hT : adjoin k (Set.range β) ≤ comap e F := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    change algebraMap T K (β i) ∈ F
    rw [← hpin]
    exact hu _
  rw [hβ] at hT
  apply top_unique
  intro x h₀
  clear h₀
  change x ∈ F
  have hx : x ∈ adjoin T (Set.range u ∪ {t}) := by rw [gen]; exact mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x h =>
    rcases h with ⟨i,rfl⟩|h
    · exact hu i
    · rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ hm
  | algebraMap c => exact hT (mem_top (x := c))
  | add _ _ _ _ ha hb => exact F.add_mem ha hb
  | mul _ _ _ _ ha hb => exact F.mul_mem ha hb
  | inv _ _ ha => exact F.inv_mem ha

end Scale

section Place

variable [Algebra k S]

private theorem vertex_dimension (g : Program a b m)
    {x : Vertex a b m → S} (hb : AlgebraicIndependent k (x ∘ g.pin))
    (hp : AlgebraicIndependent k (g.cutProjection (g.trajectory x))) :
    ↑(m - width a b) ≤ Algebra.trdeg (boundaryField k (g.trajectory x)) S := by
  let B := boundaryField k (g.trajectory x)
  have ht : Algebra.trdeg k B = ↑(width a b + width a b) :=
    boundary_trdeg (by rw [g.boundary_trajectory]; exact hb)
  have hm : ↑(width a b + m) ≤ Algebra.trdeg k S := by
    simpa [Cardinal.mk_fintype] using hp.cardinalMk_le_trdeg
  rw [← field_trdeg_add k B S, ht] at hm
  by_cases hf : Algebra.trdeg B S < Cardinal.aleph0
  · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hf
    rw [hn, ← Nat.cast_add, Nat.cast_le] at hm
    change _ ≤ Algebra.trdeg B S
    rw [hn,Nat.cast_le]
    omega
  exact Cardinal.natCast_lt_aleph0.le.trans (not_lt.mp hf)

variable [CharZero k] [IsAlgClosed k] [Algebra k K]

private theorem boundary_of_vertex_place (g : Program a b m)
    (desc : DescendGT) (spec : SpecialGT)
    {H : MvPolynomial (Fin 2) k} (hH : IndecompOver H) (hd : H.degreeOf 1 ≠ 0)
    (x : Vertex a b m → S) (hb : AlgebraicIndependent k (x ∘ g.pin))
    (hp : AlgebraicIndependent k (g.cutProjection (g.trajectory x)))
    (hgt : GeneralType (boundaryField k (g.trajectory x)) S)
    [Algebra (boundaryField k (g.trajectory x)) K]
    [IsScalarTower k (boundaryField k (g.trajectory x)) K]
    (β : Fin (width a b) ⊕ Fin (width a b) → boundaryField k (g.trajectory x))
    (hβ : adjoin k (Set.range β) = ⊤)
    (t : K) (u v : Vertex a b m → K) (ht : t ≠ 0)
    (hpin : ∀ j, u (g.pin j) = algebraMap (boundaryField k (g.trajectory x)) K (β j))
    (gen : adjoin (boundaryField k (g.trajectory x)) (Set.range u ∪ {t}) = ⊤)
    (O : ValuationSubring K) (φ : O →+* S) (hsurj : Function.Surjective φ)
    (hloc : IsLocalHom φ)
    (hconst : ∀ c : boundaryField k (g.trajectory x),
      ∃ h, φ ⟨algebraMap (boundaryField k (g.trajectory x)) K c,h⟩ = (c : S))
    (hred : ∀ i, ∃ h, φ ⟨u i,h⟩ = x i) (hn : t⁻¹ ∉ O)
    {α c : Vertex a b m → k} {r : Vertex a b m → ℕ}
    (hc : ∀ i, c i ≠ 0)
    (hv : ∀ i, v i = algebraMap k K (α i) + algebraMap k K (c i) * t ^ r i * u i)
    (he : ∀ i, aeval v (g.vertexPoly (fun _ => H) i) = 0) : g.BoundaryGT H := by
  let B := boundaryField k (g.trajectory x)
  have hk (d : k) : ∃ h, φ ⟨algebraMap k K d,h⟩ = algebraMap k S d := by
    rw [IsScalarTower.algebraMap_apply k B K]
    exact hconst _
  have hpi : AlgebraicIndependent k (g.cutProjection (g.trajectory v)) := by
    rw [g.cutProjection_trajectory]
    rw [g.cutProjection_trajectory] at hp
    exact vertex_residue_independent φ hloc hk hred hn hc ht hv _ hp
  have hbi : AlgebraicIndependent k (boundaryValues (g.trajectory v)) := by
    rw [g.boundary_trajectory]
    exact vertex_residue_independent φ hloc hk hred hn hc ht hv _ hb
  have hB : Algebra.trdeg k B = ↑(width a b + width a b) :=
    boundary_trdeg (by rw [g.boundary_trajectory]; exact hb)
  refine g.boundary_of_place_field desc spec hH hd (g.trajectory_compatible he) hpi hbi
    B t ?_ ?_ hB.ge O S φ hsurj hloc hconst hn (g.vertex_dimension hb hp) hgt
  · rw [boundaryField_eq,g.boundary_trajectory]
    apply adjoin_le_iff.mpr
    rintro _ ⟨j,rfl⟩
    let F := (adjoin B ({t} : Set K)).restrictScalars k
    have hm : t ∈ F := mem_adjoin_simple_self B t
    rw [Function.comp_apply,hv,hpin]
    exact F.add_mem (F.algebraMap_mem _)
      (F.mul_mem (F.mul_mem (F.algebraMap_mem _)
        (by simpa only [zpow_natCast] using F.pow_mem hm (r (g.pin j))))
        ((adjoin B ({t} : Set K)).algebraMap_mem (β j)))
  · rw [g.range_trajectory_eq]
    exact vertex_generation g.pin hβ hpin gen hc ht hv

end Place

section Specialization

variable [Algebra k S]

private theorem vertex_boundary_constants (g : Program a b m) (k : Type)
    [Field k] [Algebra k S] (x : Vertex a b m → S) (hpin : Function.Injective g.pin) :
    ∃ d : Vertex a b m → boundaryField k (g.trajectory x),
      (∀ j, x (g.pin j) = algebraMap (boundaryField k (g.trajectory x)) S (d (g.pin j))) ∧
      adjoin k (Set.range (d ∘ g.pin)) = ⊤ := by
  let B := boundaryField k (g.trajectory x)
  have hB : B = adjoin k (Set.range (x ∘ g.pin)) := by
    rw [show B = boundaryField k (g.trajectory x) from rfl, boundaryField_eq,
      g.boundary_trajectory]
  let β : Fin (width a b) ⊕ Fin (width a b) → B :=
    fun j => ⟨x (g.pin j), by rw [hB]; exact subset_adjoin k _ (Set.mem_range_self j)⟩
  let d := Function.extend g.pin β (fun _ => 0)
  have he (j) : d (g.pin j) = β j := hpin.extend_apply _ _ _
  refine ⟨d,fun j => by rw [he]; rfl,?_⟩
  rw [show d ∘ g.pin = β from funext he]
  apply lift_injective B
  rw [lift_adjoin, lift_top, ← Set.range_comp]
  exact hB.symm

private theorem vertex_internal_generation (g : Program a b m) [Algebra k T] [Algebra T S]
    [IsScalarTower k T S] (x : Vertex a b m → S) (d : Vertex a b m → T)
    (hd : ∀ j, x (g.pin j) = algebraMap T S (d (g.pin j)))
    (gen : adjoin k (Set.range x) = ⊤) :
    adjoin T (Set.range (x ∘ (Subtype.val : g.Internal → Vertex a b m))) = ⊤ := by
  apply top_unique
  rw [← adjoin_eq_top_of_adjoin_eq_top k gen]
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  by_cases h : ∀ j, i ≠ g.pin j
  · exact subset_adjoin T _ (Set.mem_range_self (⟨i,h⟩ : g.Internal))
  push Not at h
  obtain ⟨j,rfl⟩ := h
  rw [hd]
  exact (adjoin T _).algebraMap_mem _

private theorem vertex_full_generation (g : Program a b m) [Algebra T K]
    (d : Vertex a b m → T) (w : g.Internal → K) (t : K)
    (gen : adjoin T (Set.range w ∪ {t}) = ⊤) :
    adjoin T (Set.range (g.fillVertex d w) ∪ {t}) = ⊤ := by
  apply top_unique
  rw [← gen]
  apply adjoin.mono
  apply Set.union_subset_union_left
  rintro _ ⟨i,rfl⟩
  exact ⟨i.val,g.fillVertex_internal d w i⟩

variable [CharZero k] [IsAlgClosed k]

/-- A smooth pinned special vertex solution with independent projections
and general-type residue field transfers to the original program. Each
gate may carry a different deformation of its collision equation. -/
theorem boundary_of_vertex_minor (g : Program a b m) (desc : DescendGT) (spec : SpecialGT)
    {H : MvPolynomial (Fin 2) k} (hH : IndecompOver H) (hd : H.degreeOf 1 ≠ 0)
    (P : Fin m → MvPolynomial (Fin 2) (Polynomial k)) (x : Vertex a b m → S)
    (he : ∀ i, aeval x (g.vertexPoly
      (fun j => MvPolynomial.map (Polynomial.evalRingHom (0 : k)) (P j)) i) = 0)
    (hpin : Function.Injective g.pin) (hb : AlgebraicIndependent k (x ∘ g.pin))
    (hp : AlgebraicIndependent k (g.cutProjection (g.trajectory x)))
    (gen : adjoin k (Set.range x) = ⊤)
    (hgt : GeneralType (boundaryField k (g.trajectory x)) S)
    (p : Fin m → Vertex a b m) (hsep : ∀ i j, p i ≠ g.pin j)
    (hdet : ((g.vertexJacobian
      (fun j => MvPolynomial.map (Polynomial.evalRingHom (0 : k)) (P j)) x).submatrix id p).det ≠ 0)
    (α c : Vertex a b m → k) (r : Vertex a b m → ℕ) (hc : ∀ i, c i ≠ 0)
    (hscale : ∀ (E : Type) [Field E] [Algebra k E] (t : E) (v : Vertex a b m → E), t ≠ 0 →
      (∀ i, MvPolynomial.eval v (g.vertexPoly
        (fun j => MvPolynomial.map (Polynomial.aeval t).toRingHom (P j)) i) = 0) →
      ∀ i, aeval (fun j => algebraMap k E (α j) + algebraMap k E (c j) * t ^ r j * v j)
        (g.vertexPoly (fun _ => H) i) = 0) : g.BoundaryGT H := by
  let B := boundaryField k (g.trajectory x)
  obtain ⟨d,hx,hβ⟩ := g.vertex_boundary_constants k x hpin
  let y : g.Internal → S := x ∘ Subtype.val
  let q : Fin m → g.Internal := fun i => ⟨p i,hsep i⟩
  have hxy : g.fillVertex d y = x := g.fillVertex_restrict d x hx
  have hz (i) : aeval (fun j => Option.elim j 0 y) (g.deformedVertex P d i) = 0 := by
    rw [g.deformedVertex_zero,hxy]
    exact he i
  have hm : ((SeriesLift.jacobian (g.deformedVertex P d) y).submatrix id q).det ≠ 0 := by
    rw [g.deformedVertex_jacobian,hxy]
    exact hdet
  have hg : adjoin B (Set.range y) = ⊤ := g.vertex_internal_generation x d hx gen
  obtain ⟨L,fL,aL,t,w,O,φ,ht,hgen,hsol,hsurj,hloc,hconst,hw,hn⟩ :=
    lift_with_place (g.deformedVertex P d) y hz q hm hg
  let : Algebra k L := ((algebraMap B L).comp (algebraMap k B)).toAlgebra
  have : IsScalarTower k B L := .of_algebraMap_eq (fun _ => rfl)
  let u := g.fillVertex d w
  let v (j) := algebraMap k L (α j) + algebraMap k L (c j) * t ^ r j * u j
  have hred (i) : ∃ h, φ ⟨u i,h⟩ = x i := by
    by_cases hi : ∀ j, i ≠ g.pin j
    · have h := hw ⟨i,hi⟩
      simpa only [u,fillVertex,dite_eq_left hi,y,Function.comp_apply] using h
    push Not at hi
    obtain ⟨j,rfl⟩ := hi
    rw [hx]
    simpa only [u,fillVertex_pin] using hconst (d (g.pin j))
  refine g.boundary_of_vertex_place desc spec hH hd x hb hp hgt (d ∘ g.pin) hβ t u v ht
    (g.fillVertex_pin d w) (g.vertex_full_generation d w t hgen) O φ hsurj hloc hconst hred hn
    (α := α) (r := r) hc (fun _ => rfl) (hscale L t u ht ?_)
  intro i
  have h := hsol i
  rw [g.deformedVertex_eval,MvPolynomial.aeval_eq_eval] at h
  exact h

end Specialization

end ER.Program
