import ER.SharpDefs
import ER.SharpMoments

/-! The common prime divisors of a pair account for the correction to
additivity of the divisibility score. Their mean over all pairs is small. -/

namespace ER.Sharp

open Finset

theorem shared_nonneg (S : Finset ℕ) (x y : ℕ) : 0 ≤ shared S x y := by
  unfold shared
  apply sum_nonneg
  intro p _
  unfold hit
  split_ifs <;> norm_num

theorem Sample.add_score {S K L} (h : Sample S K L) (x y : ℕ) :
    score S (x*y) + shared S x y = score S x + score S y := by
  unfold score shared
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  unfold hit
  by_cases hx : p ∣ x <;> by_cases hy : p ∣ y <;> simp [(h.prime p hp).dvd_mul, hx, hy]

theorem Sample.shared_sum {S K L} (h : Sample S K L) :
    (K : ℝ) * (∑ z ∈ (range L) ×ˢ (range L), shared S z.1 z.2) ≤
      (L : ℝ)^2 * weight S := by
  unfold shared weight
  rw [sum_comm, mul_sum, mul_sum]
  apply sum_le_sum
  intro p hp
  rw [sum_product]
  simp only [← mul_sum, ← sum_mul, sum_hit (h.prime p hp) (h.divides p hp)]
  have hkp : (K : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.lower p hp
  have hp₀ : (p : ℝ) ≠ 0 := by exact_mod_cast (h.prime p hp).ne_zero
  calc
    _ ≤ (p : ℝ) * ((L * (p : ℝ)⁻¹) * (L * (p : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_right hkp (mul_self_nonneg _)
    _ = (L : ℝ)^2 * (p : ℝ)⁻¹ * ((p : ℝ) * (p : ℝ)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hp₀, mul_one]

end ER.Sharp
