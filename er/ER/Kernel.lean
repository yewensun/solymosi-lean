import Mathlib

namespace ER

/-- Resampling uniformly within each color class, with entrywise cap `α`.
The total mass lost on each nonempty class is at most `1 / α`. -/
theorem kernel_exists {S T : Type} [Fintype S] [DecidableEq T]
    (c : S → T) (α : ℝ) (ha : 0 < α) :
    ∃ K : S → S → ℝ, (∀ s t, 0 ≤ K s t) ∧ (∀ s t, K s t ≤ α) ∧
      (∀ s t, c s ≠ c t → K s t = 0) ∧ (∀ s, ∑ t, K s t ≤ 1) ∧
      (∀ t, ∑ s, K s t ≤ 1) ∧
      (∑ s, (1 - ∑ t, K s t)) ≤ ((Finset.univ.image c).card : ℝ) / α := by
  let fiber (j : T) := Finset.univ.filter fun s => c s = j
  let n (j : T) : ℝ := (fiber j).card
  let weight (j : T) := min α (1 / n j)
  let K (s t : S) := if c t = c s then weight (c s) else 0
  have hmem (s : S) : c s ∈ Finset.univ.image c :=
    Finset.mem_image_of_mem c (Finset.mem_univ s)
  have hn (j : T) (hj : j ∈ Finset.univ.image c) : 0 < n j := by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, rfl⟩⟩)
  have hw (s : S) : 0 ≤ weight (c s) :=
    le_min ha.le (div_nonneg zero_le_one (hn _ (hmem s)).le)
  have hsymm (s t : S) : K s t = K t s := by
    by_cases h : c s = c t
    · simp [K, h]
    · simp [K, h, Ne.symm h]
  have hrow (s : S) : ∑ t, K s t = n (c s) * weight (c s) := by
    unfold K
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hrow_le (s : S) : ∑ t, K s t ≤ 1 := by
    rw [hrow]
    have h := hn _ (hmem s)
    exact (mul_le_mul_of_nonneg_left (min_le_right α (1 / n (c s))) h.le).trans
      (mul_one_div_cancel h.ne').le
  refine ⟨K, ?_, ?_, ?_, hrow_le, ?_, ?_⟩
  · intro s t
    unfold K
    split
    · exact hw s
    · exact le_rfl
  · intro s t
    unfold K
    split
    · exact min_le_left _ _
    · exact ha.le
  · intro s t h
    simp [K, Ne.symm h]
  · intro t
    simp_rw [fun s => hsymm s t]
    exact hrow_le t
  · rw [← Finset.sum_fiberwise_of_maps_to (fun s _ => hmem s)]
    calc
      _ ≤ ∑ _j ∈ Finset.univ.image c, (1 : ℝ) / α := by
        apply Finset.sum_le_sum
        intro j hj
        have h := hn j hj
        calc
          _ = ∑ _s ∈ fiber j, (1 - n j * weight j) := by
            apply Finset.sum_congr rfl
            intro s hs
            rw [hrow, (Finset.mem_filter.mp hs).2]
          _ = n j * (1 - n j * weight j) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 / α := by
            unfold weight
            rcases le_total α (1 / n j) with hsmall | hlarge
            · rw [min_eq_left hsmall]
              have hbound : n j ≤ 1 / α := by
                rw [le_div_iff₀ ha, mul_comm]
                exact (le_div_iff₀ h).mp hsmall
              exact (mul_le_of_le_one_right h.le
                (sub_le_self _ (mul_nonneg h.le ha.le))).trans hbound
            · rw [min_eq_right hlarge, mul_one_div_cancel h.ne', sub_self, mul_zero]
              exact div_nonneg zero_le_one ha.le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

end ER
