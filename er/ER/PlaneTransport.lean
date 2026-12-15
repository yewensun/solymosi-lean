import Mathlib

/-!
# Transporting matched generators to their generated fields

When an algebra embeds in two fields, the two assignments extend to its
field of fractions. We apply this both to polynomial rings and to the
tensor product of the two planes over their common level.
-/

namespace ER.PlaneTransport

open IntermediateField MvPolynomial

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra k M]

/-- A matched pair of elements in two ambient fields. -/
def Tracks {F : IntermediateField k E} (φ : F →ₐ[k] M) (x : E) (y : M) : Prop :=
  ∃ a : F, (a : E) = x ∧ φ a = y

theorem Tracks.mem {F : IntermediateField k E} {φ : F →ₐ[k] M} {x : E} {y : M}
    (h : Tracks φ x y) : x ∈ F := by
  obtain ⟨a,rfl,_⟩ := h
  exact a.property

theorem Tracks.apply {F : IntermediateField k E} {φ : F →ₐ[k] M} {x : E} {y : M}
    (h : Tracks φ x y) (hx : x ∈ F) : φ ⟨x,hx⟩ = y := by
  obtain ⟨a,rfl,h⟩ := h
  exact h

theorem transport {A : Type} [CommRing A] [Algebra k A] (F : IntermediateField k E)
    (f : A →ₐ[k] E) (g : A →ₐ[k] M) (hf : Function.Injective f)
    (hg : Function.Injective g) (hF : F = adjoin k (Set.range f)) :
    ∃ φ : F →ₐ[k] M, (∀ a, Tracks φ (f a) (g a)) ∧
      φ.fieldRange = adjoin k (Set.range g) := by
  let i : A →ₐ[k] F := f.codRestrict F.toSubalgebra (fun a =>
    hF.ge (subset_adjoin k _ (Set.mem_range_self a)))
  let : Algebra A F := i.toRingHom.toAlgebra
  have : IsScalarTower k A F := .of_algebraMap_eq fun c => (i.commutes c).symm
  have : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (fun a b he => hf (congrArg Subtype.val he))
  have : IsFractionRing A F := by
    apply IsFractionRing.of_field
    intro z
    have hz : (z : E) ∈ adjoin k (Set.range f) := hF.le z.property
    obtain ⟨a,ha,b,hb,he⟩ := mem_adjoin_iff_div.mp hz
    have hr : Algebra.adjoin k (Set.range f) ≤ f.range :=
      Algebra.adjoin_le (fun _ h => h)
    obtain ⟨a',rfl⟩ := (AlgHom.mem_range f).mp (hr ha)
    obtain ⟨b',rfl⟩ := (AlgHom.mem_range f).mp (hr hb)
    exact ⟨a',b',Subtype.ext he⟩
  refine ⟨IsFractionRing.liftAlgHom hg,?_,IsFractionRing.liftAlgHom_fieldRange hg⟩
  intro a
  refine ⟨algebraMap A F a,rfl,?_⟩
  simp

private theorem adjoin_aeval (x : Fin 2 → E) :
    adjoin k (Set.range (aeval x : MvPolynomial (Fin 2) k →ₐ[k] E)) =
      adjoin k (Set.range x) := by
  apply le_antisymm
  · apply adjoin_le_iff.mpr
    rintro _ ⟨A,rfl⟩
    exact (mem_adjoin_range_iff k x _).mpr ⟨A,1,by simp⟩
  · apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact subset_adjoin _ _ ⟨X i, aeval_X x i⟩

/-- Map one plane to another. The field of parameters contains the
level value, already in the field of the two coordinates. -/
theorem plane {x : Fin 2 → E} {y : Fin 2 → M}
    (hx : AlgebraicIndependent k x) (hy : AlgebraicIndependent k y)
    (H : MvPolynomial (Fin 2) k) {u : E} (hu : u = aeval x H) :
    let T := adjoin k {u}
    let P := adjoin T (Set.range x)
    ∃ φ : (P.restrictScalars k) →ₐ[k] M,
      (∀ i, Tracks φ (x i) (y i)) ∧ Tracks φ u (aeval y H) ∧
      φ.fieldRange = adjoin k (Set.range y) := by
  intro T P
  have hle : adjoin k {u} ≤ adjoin k (Set.range x) :=
    adjoin_simple_le_iff.mpr ((mem_adjoin_range_iff k x _).mpr ⟨H,1,by simp [hu]⟩)
  have hP : P.restrictScalars k = adjoin k (Set.range (aeval x : MvPolynomial (Fin 2) k →ₐ[k] E)) := by
    unfold P T
    rw [adjoin_adjoin_left, adjoin_union, sup_eq_right.mpr hle, adjoin_aeval]
  obtain ⟨φ,hφ,hr⟩ := transport _ _ _
    (algebraicIndependent_iff_injective_aeval.mp hx)
    (algebraicIndependent_iff_injective_aeval.mp hy) hP
  rw [adjoin_aeval] at hr
  refine ⟨φ,?_,?_,hr⟩
  · intro i
    simpa only [aeval_X] using hφ (X i)
  · simpa only [← hu] using hφ H

end ER.PlaneTransport
