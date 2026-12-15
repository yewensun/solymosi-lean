import Mathlib

namespace ER

/-- Replacing one entry preserves algebraic independence if the old entry is
algebraic over the updated tuple. Otherwise the new entry would be algebraic
over the unchanged coordinates, forcing the same for the old entry. -/
theorem independent_of_algebraic_update {k K ι : Type} [Field k] [Field K] [Algebra k K]
    [DecidableEq ι] {x : ι → K} (hx : AlgebraicIndependent k x) (i : ι) (y : K)
    (h : IsAlgebraic (IntermediateField.adjoin k (Set.range (Function.update x i y))) (x i)) :
    AlgebraicIndependent k (Function.update x i y) := by
  obtain ⟨hrest, hxi⟩ := (AlgebraicIndependent.iff_transcendental_adjoin_image i).mp hx
  refine (AlgebraicIndependent.iff_transcendental_adjoin_image i).mpr ⟨?_, ?_⟩
  · have heq : (fun j : {j // j ≠ i} => Function.update x i y j) =
        (fun j : {j // j ≠ i} => x j) :=
      funext fun j => Function.update_of_ne j.property _ _
    rw [heq]
    exact hrest
  · have heq : Set.EqOn (Function.update x i y) x {i}ᶜ :=
      fun _ hj => Function.update_of_ne hj _ _
    rw [heq.image_eq, Function.update_self]
    intro hy
    apply hxi
    apply (IntermediateField.isAlgebraic_adjoin_iff.mp h).adjoin_of_forall_isAlgebraic
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    by_cases hji : j = i
    · subst j
      rwa [Function.update_self]
    · exact (hj ⟨j, hji, (Function.update_of_ne hji y x).symm⟩).elim

end ER
