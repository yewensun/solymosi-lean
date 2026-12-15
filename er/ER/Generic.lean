import Mathlib

/-!
Section 3. Select a subsequence that eventually avoids every hypersurface
which does not contain its whole range. The polynomial ring is Noetherian
because the number of coordinates is finite. The field may be uncountable.
-/

namespace ER

open Filter MvPolynomial

variable {σ K : Type*} [Field K]

private theorem mem_sequence_ideal {g : ℕ → σ → K} {P : MvPolynomial σ K} :
    P ∈ vanishingIdeal K (Set.range g) ↔ ∀ i, eval (g i) P = 0 := by
  simp only [mem_vanishingIdeal_iff, Set.forall_mem_range, aeval_eq_eval]

/-- Choose an ideal maximal among the vanishing ideals of infinite subsequences.
A polynomial vanishing infinitely often on the selected subsequence vanishes
on a further subsequence, so maximality makes it vanish everywhere. -/
theorem generic_subsequence [Finite σ] (f : ℕ → σ → K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ P : MvPolynomial σ K,
      (∀ i, eval (f (φ i)) P = 0) ∨ ∀ᶠ i in atTop, eval (f (φ i)) P ≠ 0 := by
  let I (φ : ℕ → ℕ) := vanishingIdeal K (Set.range (f ∘ φ))
  let V : Set (Ideal (MvPolynomial σ K)) := {J | ∃ φ : ℕ → ℕ, StrictMono φ ∧ I φ = J}
  have hv : V.Nonempty := ⟨I id, id, strictMono_id, rfl⟩
  obtain ⟨J, ⟨φ, hφ, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr
      (inferInstance : IsNoetherian (MvPolynomial σ K) (MvPolynomial σ K)) V hv
  refine ⟨φ, hφ, ?_⟩
  intro P
  by_cases hP : P ∈ I φ
  · exact Or.inl (mem_sequence_ideal.mp hP)
  right
  by_contra h
  have hz : ∃ᶠ i in atTop, eval (f (φ i)) P = 0 := h
  obtain ⟨ψ, hψ, hzero⟩ := extraction_of_frequently_atTop hz
  have hle : I φ ≤ I (φ ∘ ψ) :=
    vanishingIdeal_anti_mono (Set.range_comp_subset_range ψ (f ∘ φ))
  have hnew : P ∈ I (φ ∘ ψ) := mem_sequence_ideal.mpr hzero
  exact hmax (I (φ ∘ ψ)) ⟨φ ∘ ψ, hφ.comp hψ, rfl⟩
    (lt_of_le_not_ge hle (fun hge => hP (hge hnew)))

/-- If a product vanishes on the sequence, its factors cannot both be
eventually nonzero. This gives the prime ideal criterion for irreducibility. -/
theorem sequence_ideal_prime (g : ℕ → σ → K)
    (hg : ∀ P : MvPolynomial σ K,
      (∀ i, eval (g i) P = 0) ∨ ∀ᶠ i in atTop, eval (g i) P ≠ 0) :
    (vanishingIdeal K (Set.range g)).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one]
    intro h
    exact one_ne_zero ((map_one (eval (g 0))).symm.trans (mem_sequence_ideal.mp h 0))
  · intro P Q h
    rw [mem_sequence_ideal] at h
    rw [mem_sequence_ideal, mem_sequence_ideal]
    rcases hg P with hp | hp
    · exact Or.inl hp
    rcases hg Q with hq | hq
    · exact Or.inr hq
    obtain ⟨i, hpi, hqi⟩ := (hp.and hq).exists
    exact False.elim ((mul_ne_zero hpi hqi) ((eval_mul).symm.trans (h i)))

/-- The same subsequence gives both a prime vanishing ideal and eventual
avoidance of every polynomial outside it. -/
theorem generic_subsequence_prime [Finite σ] (f : ℕ → σ → K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (vanishingIdeal K (Set.range (f ∘ φ))).IsPrime ∧
      ∀ P : MvPolynomial σ K,
        (∀ i, eval (f (φ i)) P = 0) ∨ ∀ᶠ i in atTop, eval (f (φ i)) P ≠ 0 := by
  obtain ⟨φ, hφ, h⟩ := generic_subsequence f
  exact ⟨φ, hφ, sequence_ideal_prime (f ∘ φ) h, h⟩

/-- Any fixed finite list of polynomial tests eventually gives exactly the
answers obtained from membership in the vanishing ideal. -/
theorem sequence_finite_tests (g : ℕ → σ → K)
    (hg : ∀ P : MvPolynomial σ K,
      (∀ i, eval (g i) P = 0) ∨ ∀ᶠ i in atTop, eval (g i) P ≠ 0)
    (tests : Finset (MvPolynomial σ K)) :
    ∀ᶠ i in atTop, ∀ P ∈ tests, eval (g i) P = 0 ↔ P ∈ vanishingIdeal K (Set.range g) := by
  rw [eventually_all_finset]
  intro P _
  simp only [mem_sequence_ideal]
  rcases hg P with hall | havoid
  · exact Eventually.of_forall (fun i => ⟨fun _ => hall, fun h => h i⟩)
  · exact havoid.mono fun i hi => ⟨fun h => (hi h).elim, fun h => h i⟩

/-- If a closed subset misses even one point of this sequence, the sequence
eventually avoids it. A single equation witnessing that failure suffices. -/
theorem sequence_avoids_closed (g : ℕ → σ → K)
    (hg : ∀ P : MvPolynomial σ K,
      (∀ i, eval (g i) P = 0) ∨ ∀ᶠ i in atTop, eval (g i) P ≠ 0)
    (J : Ideal (MvPolynomial σ K)) (hJ : ¬ Set.range g ⊆ zeroLocus K J) :
    ∀ᶠ i in atTop, g i ∉ zeroLocus K J := by
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := Set.not_subset.mp hJ
  rw [mem_zeroLocus_iff] at hj
  push Not at hj
  obtain ⟨P, hP, hp⟩ := hj
  rw [aeval_eq_eval] at hp
  rcases hg P with hall | havoid
  · exact (hp (hall j)).elim
  · apply havoid.mono
    intro i hi hz
    have he := mem_zeroLocus_iff.mp hz P hP
    rw [aeval_eq_eval] at he
    exact hi he

end ER
