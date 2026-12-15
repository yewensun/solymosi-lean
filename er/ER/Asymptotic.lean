import Mathlib

open Filter Topology

namespace ER

/-- Choose a square grid whose area has the required advantage over its boundary. -/
theorem choose_length (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ 2 * ((2*k : ℕ) : ℝ) < ((k^2 : ℕ) : ℝ)*ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / ε)
  have hk' : 0 < (k : ℝ) := lt_trans (by positivity) hk
  refine ⟨k, by exact_mod_cast hk', ?_⟩
  push_cast
  have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ hε).mp hk) hk'
  linarith

/-- A small image leaves space for the collision network after all the losses.
The choice of threshold is independent of the image size. -/
theorem threshold (ε : ℝ) (hε : 0 < ε) (p m D B : ℕ)
    (hpm : 2 * (p : ℝ) < (m : ℝ) * ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ I : ℕ, (I : ℝ) < (n : ℝ) ^ (2 - ε) →
      ∃ α : ℝ, 0 < α ∧
        (D : ℝ)/n + (m : ℝ) * ((I : ℝ) / ((n : ℝ)^2 * α) + (D : ℝ) * α) +
          (B : ℝ) * (n : ℝ)^p * α^m < 1 := by
  let α (n : ℕ) := (n : ℝ) ^ (-(ε / 2))
  let δ := (m : ℝ) * ε / 2 - p
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha : Tendsto α atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (half_pos hε)).comp hcast
  have hd : Tendsto (fun n : ℕ => (n : ℝ) ^ (-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hδ).comp hcast
  have hlim : Tendsto (fun n : ℕ =>
      (D : ℝ) / n + (m : ℝ) * (α n + (D : ℝ) * α n) +
        (B : ℝ) * (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((hcast.const_div_atTop (D : ℝ)).add
        ((ha.add (ha.const_mul (D : ℝ))).const_mul (m : ℝ))).add (hd.const_mul (B : ℝ))
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop 0, hlim.eventually_lt_const zero_lt_one] with n hn hbound
  intro I hI
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have han : 0 < α n := Real.rpow_pos_of_pos hnr _
  refine ⟨α n, han, ?_⟩
  have hratio : (I : ℝ) / ((n : ℝ)^2 * α n) < α n := by
    apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ)^2 * α n)).mpr
    refine hI.trans_eq ?_
    dsimp [α]
    rw [show (2 : ℝ) - ε = 2 + (-(ε / 2) + -(ε / 2)) by ring,
      Real.rpow_add hnr, Real.rpow_two, Real.rpow_add hnr]
    ring
  have hpow : (B : ℝ) * (n : ℝ)^p * (α n)^m = (B : ℝ) * (n : ℝ)^(-δ) := by
    dsimp [α, δ]
    rw [mul_assoc, ← Real.rpow_natCast (n : ℝ) p,
      ← Real.rpow_mul_natCast hnr.le (-(ε / 2)) m, ← Real.rpow_add hnr]
    ring_nf
  rw [hpow]
  apply lt_of_le_of_lt _ hbound
  exact add_le_add_left
    (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_left hratio.le _) (Nat.cast_nonneg m)) _) _

end ER
