import ER.PlaneTransport
import ER.PlaneTriple

/-!
# Restricting matched planes to the field of the row parameters

Transport on the generating pair of parameters determines the action on
their entire field. Restricting the original homomorphism to the two
remaining coordinates over this field gives a homomorphism over the
parameter field.
-/

namespace ER.PlaneTransport

open IntermediateField

variable {k L E M : Type} [Field k] [Field L] [Field E] [Field M]
  [Algebra k L] [Algebra k E] [Algebra k M] [Algebra L E] [Algebra L M]
  [IsScalarTower k L E] [IsScalarTower k L M]
  {F : IntermediateField k E} {φ : F →ₐ[k] M}

theorem Tracks.adjoin {S : Set L}
    (hs : ∀ t ∈ S, Tracks φ (algebraMap L E t) (algebraMap L M t))
    (t : L) (ht : t ∈ IntermediateField.adjoin k S) :
    Tracks φ (algebraMap L E t) (algebraMap L M t) := by
  induction ht using IntermediateField.adjoin_induction with
  | mem t ht => exact hs t ht
  | algebraMap c =>
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact ⟨algebraMap k F c, rfl, φ.commutes c⟩
  | add a b _ _ ha hb =>
    obtain ⟨r,hr,er⟩ := ha
    obtain ⟨s,hs,es⟩ := hb
    rw [map_add, map_add]
    exact ⟨r+s, congrArg₂ (· + ·) hr hs, by rw [map_add, er, es]⟩
  | inv a _ ha =>
    obtain ⟨r,hr,er⟩ := ha
    rw [map_inv₀, map_inv₀]
    exact ⟨r⁻¹, congrArg Inv.inv hr, by rw [map_inv₀, er]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨r,hr,er⟩ := ha
    obtain ⟨s,hs,es⟩ := hb
    rw [map_mul, map_mul]
    exact ⟨r*s, congrArg₂ (· * ·) hr hs, by rw [map_mul, er, es]⟩

theorem restrict {x y : L} {z w : E} {z' w' : M}
    (hx : Tracks φ (algebraMap L E x) (algebraMap L M x))
    (hy : Tracks φ (algebraMap L E y) (algebraMap L M y))
    (hz : Tracks φ z z') (hw : Tracks φ w w') :
    let T := adjoin k ({x,y} : Set L)
    let P := adjoin T ({z,w} : Set E)
    ∃ j : P →ₐ[T] M,
      j ⟨z,subset_adjoin T _ (by simp)⟩ = z' ∧ j ⟨w,subset_adjoin T _ (by simp)⟩ = w' := by
  intro T P
  have ht (t : T) : Tracks φ (algebraMap T E t) (algebraMap T M t) := by
    change Tracks φ (algebraMap L E t.val) (algebraMap L M t.val)
    apply Tracks.adjoin (S := {x,y}) _ _ t.property
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl | h
    · exact hx
    · rw [Set.mem_singleton_iff.mp h]
      exact hy
  have hle : P.toSubfield ≤ F.toSubfield := by
    apply adjoin_le_subfield T ({z,w} : Set E)
    · rintro _ ⟨t,rfl⟩
      exact (ht t).mem
    · intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl | h
      · exact hz.mem
      · rw [Set.mem_singleton_iff.mp h]
        exact hw.mem
  let ψ := φ.comp (inclusion (show P.restrictScalars k ≤ F from hle))
  let j : P →ₐ[T] M :=
    { ψ.toRingHom with commutes' := fun t => (ht t).apply (ht t).mem }
  exact ⟨j, hz.apply hz.mem, hw.apply hw.mem⟩

end ER.PlaneTransport
