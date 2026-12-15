import ER.CriticalPair

/-!
# Critical slots in the absence of constant slices

If one coordinate is constant and the other is transcendental then a
constant value forces a constant slice, by univariate specialization.
This excludes a critical slot with exactly one marked coordinate.
-/

namespace ER

open MvPolynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {H : MvPolynomial (Fin 2) k} {x : Fin 2 → L}

/-- Fixing either coordinate at any constant leaves a nonconstant function. -/
def NoConstantSlices (H : MvPolynomial (Fin 2) k) : Prop :=
  ∀ i : Fin 2, ∀ c : k, ¬ ∃ d : k, ∀ y : Fin 2 → k, y i = c → aeval y H = d

namespace NoConstantSlices

noncomputable def slice (H : MvPolynomial (Fin 2) k) (i : Fin 2) (c : k) : Polynomial k :=
  aeval (fun l => if l = i then Polynomial.C c else Polynomial.X) H

theorem aeval_slice (H : MvPolynomial (Fin 2) k) {i j : Fin 2} (hij : i ≠ j) {c : k}
    (h : x i = algebraMap k L c) : Polynomial.aeval (x j) (slice H i c) = aeval x H := by
  have e : (Polynomial.aeval (x j)).comp
      (aeval (fun l => if l = i then Polynomial.C c else Polynomial.X)) = aeval x := by
    apply MvPolynomial.algHom_ext
    intro l
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    by_cases hl : l = i
    · simp [hl, h]
    have hlj : l = j := by omega
    simp [hlj, hij.symm]
  exact DFunLike.congr_fun e H

theorem value_not_constant (hs : NoConstantSlices H) {i j : Fin 2} (hij : i ≠ j)
    (hc : x i ∈ Set.range (algebraMap k L)) (ht : Transcendental k (x j)) :
    aeval x H ∉ Set.range (algebraMap k L) := by
  obtain ⟨c, hc⟩ := hc
  rintro ⟨d, hd⟩
  have he : slice H i c = Polynomial.C d := by
    apply transcendental_iff_injective.mp ht
    rw [aeval_slice H hij hc.symm, Polynomial.aeval_C, hd]
  apply hs i c
  refine ⟨d, fun y hy => ?_⟩
  rw [← aeval_slice (x := y) H hij (c := c) hy, he, Polynomial.aeval_C]
  rfl

theorem value_transcendental [IsAlgClosed k] (hs : NoConstantSlices H)
    {i j : Fin 2} (hij : i ≠ j)
    (hc : x i ∈ Set.range (algebraMap k L)) (ht : Transcendental k (x j)) :
    Transcendental k (aeval x H) :=
  fun h => hs.value_not_constant hij hc ht (Separated.algebraic_iff_constant.mp h)

theorem marks_or_transcendental_of_constant [IsAlgClosed k] (hs : NoConstantSlices H)
    (hc : aeval x H ∈ Set.range (algebraMap k L)) :
    (∀ i, x i ∈ Set.range (algebraMap k L)) ∨ (∀ i, Transcendental k (x i)) := by
  by_cases hm : ∀ i, x i ∈ Set.range (algebraMap k L)
  · exact .inl hm
  push Not at hm
  obtain ⟨j, hj⟩ := hm
  have hj' : Transcendental k (x j) := fun h => hj (Separated.algebraic_iff_constant.mp h)
  right
  intro i hi
  by_cases h : i = j
  · exact hj' (h ▸ hi)
  exact hs.value_not_constant h (Separated.algebraic_iff_constant.mp hi) hj' hc

theorem marks_or_transcendental [CharZero k] [IsAlgClosed k] (hs : NoConstantSlices H)
    (hc : ∀ i, aeval x (pderiv i H) = 0) :
    (∀ i, x i ∈ Set.range (algebraMap k L)) ∨ (∀ i, Transcendental k (x i)) :=
  hs.marks_or_transcendental_of_constant (CriticalPair.constant_of_partials (hc 0) (hc 1))

end NoConstantSlices
end ER
