import Mathlib

namespace ER

open IntermediateField

/-- A field embedded in the rational function field has a generator in
its original ambient extension. -/
theorem plane_pull {k E : Type} [Field k] [Field E] [Algebra k E]
    (F : IntermediateField k E) (f : F →ₐ[k] RatFunc k) :
    ∃ t : E, F = IntermediateField.adjoin k {t} := by
  obtain ⟨t, ht⟩ := AlgHom.mem_fieldRange.mp
    (RatFunc.Luroth.generator_mem (E := f.fieldRange))
  have h : (⊤ : IntermediateField k F) = adjoin k {t} := by
    apply map_injective f
    rw [← AlgHom.fieldRange_eq_map, adjoin_map, Set.image_singleton, ht]
    exact RatFunc.Luroth.eq_adjoin_generator
  have h' := congrArg (IntermediateField.map F.val) h
  rw [← AlgHom.fieldRange_eq_map, fieldRange_val, adjoin_map, Set.image_singleton] at h'
  exact ⟨t, h'⟩

end ER
