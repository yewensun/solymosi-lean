import ER.SharpCount
import ER.SharpPoly
import ER.SharpPrimes
import ER.SharpShared

/-!
The endpoint obstruction in the introduction. This proof is independent
of the arithmetic theorem and of the missing geometric input.
-/
namespace ER.Sharp

theorem Sample.table_bound {S K L} (h : Sample S K L) :
    (K : ℝ) * (products L).card ≤ 11 * (L : ℝ)^2 :=
  count_products h h.add_score (shared_nonneg S) h.shared_sum h.variance (h.mul L).variance

/-- For this fixed nonspecial quadratic polynomial, no positive quadratic
constant works, even for all sufficiently large initial intervals. -/
theorem arbitrarily_small (c : ℝ) (hc : 0 < c) (R : ℕ) :
    ∃ N : ℕ, 0 < N ∧ R ≤ N ∧
      (imageSize poly (interval N) (interval N) : ℝ) < c * (N : ℝ)^2 := by
  obtain ⟨K,hK⟩ := exists_nat_gt (44 / c)
  have hk : 0 < (K : ℝ) := (by positivity : 0 < 44 / c).trans hK
  obtain ⟨N,hn,hr,S,h⟩ := sample_exists K R (by exact_mod_cast hk)
  refine ⟨N,hn,hr,?_⟩
  apply lt_of_le_of_lt (Nat.cast_le.mpr (interval_bound N))
  apply lt_of_mul_lt_mul_left _ hk.le
  apply h.table_bound.trans_lt
  have H := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hK)
    (show 0 < (N : ℝ)^2 by positivity)
  push_cast
  linarith only [H]

/-- A direct counterexample to a lower bound c n² with c independent of n.
The two input sets can even be identical. -/
theorem no_quadratic_constant :
    ∃ F : Poly, F.totalDegree = 2 ∧ ¬ Special F ∧
      ∀ c : ℝ, 0 < c → ∀ R : ℕ, ∃ A : Finset ℤ, 0 < A.card ∧ R ≤ A.card ∧
        (((A ×ˢ A).image (fun z => table F z.1 z.2)).card : ℝ) < c * (A.card : ℝ)^2 := by
  refine ⟨poly,degree,nonspecial,?_⟩
  intro c hc R
  obtain ⟨N,hn,hr,h⟩ := arbitrarily_small c hc R
  refine ⟨interval N,?_⟩
  rw [card_interval]
  exact ⟨hn,hr,h⟩

end ER.Sharp
