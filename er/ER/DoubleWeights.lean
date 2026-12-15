import ER.DoubleVariation

/-!
# Variation and root-depth estimates in the program coordinates

The variation controls every coordinate separately. Below four, one
side of each gate has both coordinate weights zero. At zero variation,
a nonzero root depth occurs on both sides of a gate and costs at least
two in the sum over the whole rectangle.
-/

noncomputable section
namespace ER.TwoRoot.Data

open Rect Program DiscreteOrder Variation Grid

variable {N : ℕ} [NeZero N] {k E : Type} [Field k] [Field E] [Algebra k E]
  {a b d m n : ℕ} {c f : k} {z : Fin (Size N) → E}
  {O : ValuationSubring E} [IsDiscreteValuationRing O]
  (h : Data a b d m n c f)
  (hc : (program N).CutCompatible (initial a b d m n c f) z)
  (hp : AlgebraicIndependent k ((program N).cutProjection z))
  (ho : OverPins k z O)

include h

/-- At horizontal coordinate zero, the level vanishes at zero but not at one. -/
theorem vertical_degree : (initial a b d m n c f).degreeOf 1 ≠ 0 := by
  intro hz
  have he : MvPolynomial.eval ![0,0] (initial a b d m n c f) =
      MvPolynomial.eval ![0,1] (initial a b d m n c f) := by
    apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
    intro j hj _
    fin_cases j
    · rfl
    · exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj hz).elim
  rw [eval_initial, eval_initial] at he
  have hd : a ≠ 0 ∨ d ≠ 0 := by
    by_contra! hh
    have hhD := h.hD
    simp [hh.1, hh.2] at hhD
  rcases hd with ha | hd
  · simp [zero_pow ha, h.hc, h.hf] at he
  · simp [zero_pow hd, zero_pow h.hm.ne', h.hc, h.hf] at he

include hc hp ho

theorem slot_bound (i : Fin (N^2)) (t : Bool) :
    let x := (program N).pairAt z i t
    |w O (x 0)| ≤ variation O b d z ∧ |w O (x 1)| ≤ variation O b d z := by
  obtain ⟨j,hj⟩ := pair_surjective z i t
  rw [← hj, ← weights_D h hc hp ho h.vertical_degree]
  exact (weights h ho).coordinates_le_D (route h hc ho) j

theorem variation_bound (i : Fin (N^2)) (t : Bool) :
    w O (MvPolynomial.aeval ((program N).pairAt z i t) (initial a b d m n c f)) ≤
      ((a:ℤ) + (m + (n:ℤ)) * d + (m + (n:ℤ))) * variation O b d z := by
  obtain ⟨j,hj⟩ := pair_surjective z i t
  rw [← hj, ← weights_D h hc hp ho h.vertical_degree,
    ← weights_pole h hc hp ho h.vertical_degree]
  have he : (weights h ho).coefficient = (a:ℤ) + (m + (n:ℤ)) * d + (m + (n:ℤ)) := by
    simp only [Weights.coefficient, weights, abs_zero, zero_add, abs_of_nonneg
      (show 0 ≤ (a:ℤ) + (m + (n:ℤ)) * d by positivity)]
  rw [← he]
  exact (weights h ho).pole_le (route h hc ho) j

theorem variation_two (hD : variation O b d z ≠ 0) : 2 ≤ variation O b d z := by
  rw [← weights_D h hc hp ho h.vertical_degree] at hD ⊢
  have := (weights h ho).D_nonneg
  have := (weights h ho).D_eq (route h hc ho)
  omega

theorem variation_low (hD : variation O b d z < 4) (i : Fin (N^2)) (t : Bool) :
    w O (MvPolynomial.aeval ((program N).pairAt z i t) (initial a b d m n c f)) ≤ 0 := by
  obtain ⟨⟨g,u⟩,hj⟩ := pair_surjective z i t
  rw [← hj, ← weights_pole h hc hp ho h.vertical_degree]
  rw [← weights_D h hc hp ho h.vertical_degree] at hD
  have hcompat := compatible h hc hp ho h.vertical_degree
  have hle := (weights h ho).low_variation_no_pole (route h hc ho) hcompat hD g
  cases u
  · exact hle
  · rw [← hcompat g]
    exact hle

theorem variation_zero (hD : variation O b d z = 0) :
    (∀ q, z q ∈ O) ∧ ∀ i t, let x := (program N).pairAt z i t
      w O (ratio b d x) = 0 ∧ w O (x 1) = 0 ∧ w O (x 0) = 0 := by
  have huv (i : Fin (N^2)) (t : Bool) :
      let x := (program N).pairAt z i t
      w O (ratio b d x) = 0 ∧ w O (x 1) = 0 ∧ w O (x 0) = 0 := by
    have hs := h.slot_bound hc hp ho i t
    simp only [hD, abs_nonpos_iff] at hs
    have hi := (program N).pairAt_independent h.vertical_degree hc hp i t
    exact ⟨by rw [w_ratio O b d hi, hs.1, hs.2, mul_zero, add_zero], hs.2, hs.1⟩
  refine ⟨?_,huv⟩
  intro q
  rcases coordinate hc q with ⟨i,j,he⟩ | ⟨i,j,he⟩
  · rw [← he]
    cases j using Fin.lastCases with
    | last => exact ho _ (x_right_mem hc _)
    | cast j =>
      have hs := huv (time i j) true
      rw [pair_in hc] at hs
      exact (w_nonpos_iff O _).mp hs.2.2.le
  · rw [← he]
    cases i using Fin.lastCases with
    | last => exact ho _ (y_bottom_mem hc _)
    | cast i =>
      have hs := huv (time i j) true
      rw [pair_in hc] at hs
      exact (w_nonpos_iff O _).mp hs.2.1.le

theorem depth_or_units (hD : variation O b d z = 0) :
    2 ≤ depthSum O b d c f z ∨ ∀ i t, let x := (program N).pairAt z i t
      w O (ratio b d x - algebraMap k E c) = 0 ∧
      w O (ratio b d x - algebraMap k E f) = 0 := by
  have hz := (h.variation_zero hc hp ho hD).2
  rw [← weights_D h hc hp ho h.vertical_degree] at hD
  rw [← weights_depth h ho]
  by_cases ha : ∃ j, 0 < (weights h ho).depth j
  · obtain ⟨j,hj⟩ := ha
    exact Or.inl ((weights h ho).two_le_depth_sum (route h hc ho)
      (compatible h hc hp ho h.vertical_degree) hD j hj)
  right
  intro i t
  obtain ⟨j,hj⟩ := pair_surjective z i t
  have hc' := (weights h ho).hδ₁ j
  have hf' := (weights h ho).hδ₂ j
  have hs : (weights h ho).δ₁ j + (weights h ho).δ₂ j ≤ 0 :=
    le_of_not_gt (fun hp => ha ⟨j,hp⟩)
  have hc₀ : (weights h ho).δ₁ j = 0 := by omega
  have hf₀ : (weights h ho).δ₂ j = 0 := by omega
  change max (w O (ratio b d (pair z j))) 0 -
    w O (ratio b d (pair z j) - algebraMap k E c) = 0 at hc₀
  change max (w O (ratio b d (pair z j))) 0 -
    w O (ratio b d (pair z j) - algebraMap k E f) = 0 at hf₀
  rw [hj,(hz i t).1,max_self,zero_sub,neg_eq_zero] at hc₀ hf₀
  exact ⟨hc₀,hf₀⟩

end ER.TwoRoot.Data
