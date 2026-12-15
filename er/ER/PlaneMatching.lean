import ER.RowWitness
import ER.PlaneRestrict
import ER.PlaneIndependent
import ER.PlaneTriple

/-!
# Matching two realizations of a generic row collision

The planes on the two sides are rational over the ground field and
independent over the level field. Matching the plane generators gives
two homomorphisms agreeing on that field. Their tensor product embeds
in each ambient field and therefore identifies the generated fields.
-/

namespace ER

open IntermediateField MvPolynomial
open scoped TensorProduct

namespace PlaneTransport

variable {k E M : Type} [Field k] [Field E] [Field M] [Algebra k E] [Algebra k M]

section Tensor

variable {T : IntermediateField k E} [Algebra T M] [IsScalarTower k T M]

private theorem match_tensor (P Q : IntermediateField T E)
    (f : P →ₐ[T] M) (l : Q →ₐ[T] M)
    (hi : Function.Injective (Algebra.TensorProduct.lift P.val Q.val (fun _ _ => Commute.all _ _)))
    (hi' : Function.Injective (Algebra.TensorProduct.lift f l (fun _ _ => Commute.all _ _))) :
    ∃ F : IntermediateField k E, ∃ φ : F →ₐ[k] M,
      (∀ a : P, Tracks φ (a : E) (f a)) ∧ (∀ b : Q, Tracks φ (b : E) (l b)) := by
  let a := Algebra.TensorProduct.lift P.val Q.val (fun _ _ => Commute.all _ _)
  let b := Algebra.TensorProduct.lift f l (fun _ _ => Commute.all _ _)
  let F := adjoin T (Set.range a)
  obtain ⟨φ,hφ,_⟩ := transport F a b hi hi' rfl
  let ψ : (F.restrictScalars k) →ₐ[k] M := φ.restrictScalars k
  refine ⟨F.restrictScalars k, ψ, ?_, ?_⟩
  · intro p
    have he := hφ (p ⊗ₜ[T] (1 : Q))
    simp only [a, b, Algebra.TensorProduct.lift_tmul, map_one, mul_one] at he
    exact he
  · intro q
    have he := hφ ((1 : P) ⊗ₜ[T] q)
    simp only [a, b, Algebra.TensorProduct.lift_tmul, map_one, one_mul] at he
    exact he

end Tensor

variable [IsAlgClosed k] [CharZero k]

theorem match_planes {H : MvPolynomial (Fin 2) k} (hH : IndecompOver H)
    (hd : H.degreeOf 1 ≠ 0) {p q : Fin 2 → E} {p' q' : Fin 2 → M}
    (hp : AlgebraicIndependent k p) (hq : AlgebraicIndependent k q)
    (hp' : AlgebraicIndependent k p') (hq' : AlgebraicIndependent k q')
    (he : aeval p H = aeval q H) (he' : aeval p' H = aeval q' H)
    (ht : Transcendental (adjoin k (Set.range q)) (p 0))
    (ht' : Transcendental (adjoin k (Set.range q')) (p' 0)) :
    ∃ F : IntermediateField k E, ∃ j : F →ₐ[k] M,
      (∀ i, Tracks j (p i) (p' i)) ∧ (∀ i, Tracks j (q i) (q' i)) := by
  let T := adjoin k {aeval p H}
  let P := adjoin T (Set.range p)
  let Q := adjoin T (Set.range q)
  let a (i : Fin 2) : P := ⟨p i,subset_adjoin _ _ (Set.mem_range_self i)⟩
  let b (i : Fin 2) : Q := ⟨q i,subset_adjoin _ _ (Set.mem_range_self i)⟩
  obtain ⟨φ,hφ,hφH,_⟩ := plane hp hp' H rfl
  obtain ⟨ψ,hψ,hψH,hψr⟩ := plane hq hq' H he
  let ρ : T →ₐ[k] M := φ.comp (IsScalarTower.toAlgHom k T P)
  have hρ : ψ.comp (IsScalarTower.toAlgHom k T Q) = ρ := by
    apply adjoin_algHom_ext k
    intro t ht
    rw [Set.mem_singleton_iff] at ht
    subst t
    have h := mem_adjoin_simple_self k (aeval p H)
    exact (hψH.apply (Q.algebraMap_mem ⟨_,h⟩)).trans
      (he'.symm.trans (hφH.apply (P.algebraMap_mem ⟨_,h⟩)).symm)
  let : Algebra T M := ρ.toRingHom.toAlgebra
  have : IsScalarTower k T M := .of_algebraMap_eq (fun c => (ρ.commutes c).symm)
  let f : P →ₐ[T] M := { φ.toRingHom with commutes' := fun _ => rfl }
  let l : Q →ₐ[T] M := { ψ.toRingHom with commutes' := fun t => DFunLike.congr_fun hρ t }
  have ha (i : Fin 2) : f (a i) = p' i := (hφ i).apply _
  have hb (i : Fin 2) : l (b i) = q' i := (hψ i).apply _
  have hQ : Q.restrictScalars k = adjoin k (Set.range q) := by
    unfold Q T
    rw [adjoin_adjoin_left, adjoin_union, he]
    exact sup_eq_right.mpr (adjoin_simple_le_iff.mpr
      ((mem_adjoin_range_iff k q _).mpr ⟨H,1,by simp⟩))
  have h₀ : Transcendental Q (p 0) := by
    change Transcendental (Q.restrictScalars k) (p 0)
    rw [hQ]
    exact ht
  have h₁ : Transcendental l.fieldRange (f (a 0)) := by
    rw [ha]
    change Transcendental ψ.fieldRange (p' 0)
    rw [hψr]
    exact ht'
  have hi := plane_independent hp hH hd Q h₀
  have hi' := plane_lift_injective hp hH hd f l h₁
  obtain ⟨F,j,hj,hj'⟩ := match_tensor P Q f l hi hi'
  refine ⟨F,j,?_,?_⟩
  · intro i
    rw [← ha]
    exact hj (a i)
  · intro i
    rw [← hb]
    exact hj' (b i)

end PlaneTransport

/-- Two generic solutions of the same row equation determine the same
function field over the pair of row parameters. -/
theorem plane_matching_of_degreeOf {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {H : MvPolynomial (Fin 2) k} (hH : IndecompOver H) (hd : H.degreeOf 1 ≠ 0) :
    PlaneMatching H := by
  intro L E M _ _ _ _ _ _ _ _ _ _ x y z w z' w' hxy he he' hz hz'
  obtain ⟨hx,hy,ht⟩ := plane_triple hd hxy he hz
  obtain ⟨hx',hy',ht'⟩ := plane_triple hd hxy he' hz'
  obtain ⟨F,φ,hp,hq⟩ := PlaneTransport.match_planes hH hd hy hx hy' hx' he.symm he'.symm ht ht'
  exact PlaneTransport.restrict (x := x) (y := y) (z := z) (w := w) (z' := z') (w' := w')
    (hq 0) (hp 0) (hq 1) (hp 1)

theorem plane_matching {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {H : MvPolynomial (Fin 2) k} (hH : IndecompOver H) (hd : ∀ i, H.degreeOf i ≠ 0) :
    PlaneMatching H :=
  plane_matching_of_degreeOf hH (hd 1)

end ER
