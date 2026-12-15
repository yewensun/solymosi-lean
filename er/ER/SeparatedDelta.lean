import ER.SeparatedProfile

/-!
# Collision loss on one common fiber

A simple root of the first polynomial contributes zero against every
point in the second fiber. The remaining double sum depends only on the
two multiplicity lists, and is the numerical defect when they agree up
to permutation.
-/

namespace ER.Separated

open Polynomial Finset ER.Ramification
open scoped Classical

variable {L : Type} [Field L] {P Q : L[X]} {v : L}

/-- Replacing a list by a permutation leaves the inner sum unchanged. -/
theorem fiber_delta_full (hm : (profile P v).Perm (profile Q v)) :
    (∑ a ∈ fiber P v, ∑ b ∈ fiber Q v,
      loss ((P - C v).rootMultiplicity a) ((Q - C v).rootMultiplicity b)) =
      delta (profile P v) := by
  have he : (fun n => ((profile P v).map (loss n)).sum) =
      fun n => ((profile Q v).map (loss n)).sum :=
    funext fun n => (hm.map (loss n)).sum_nat
  rw [delta, he]
  simp only [profile, List.map_map, Function.comp_def, sum_map_toList]

/-- It suffices to sum over critical points on the first side. -/
theorem fiber_delta [CharZero L] (hp : P.natDegree ≠ 0) (_hq : Q.natDegree ≠ 0)
    (hm : (profile P v).Perm (profile Q v)) :
    (∑ a ∈ criticalPoints P with P.eval a = v, ∑ b ∈ fiber Q v,
      loss ((P - C v).rootMultiplicity a) ((Q - C v).rootMultiplicity b)) =
      delta (profile P v) := by
  rw [← fiber_delta_full hm]
  have hsub : {a ∈ criticalPoints P | P.eval a = v} ⊆ fiber P v :=
    fun _ h => (mem_fiber hp).mpr (mem_filter.mp h).2
  apply sum_subset hsub
  intro a ha hn
  have hd : P.derivative.rootMultiplicity a = 0 := by
    apply rootMultiplicity_eq_zero
    intro hr
    exact hn (mem_filter.mpr ⟨(mem_criticalPoints hp).mpr hr,(mem_fiber hp).mp ha⟩)
  exact sum_eq_zero fun b _ => by simp [← ramification_at hp ha,hd,loss]

end ER.Separated
