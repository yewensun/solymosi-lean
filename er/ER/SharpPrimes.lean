import ER.SharpDefs

/-! Select a finite set of large primes whose reciprocal sum is large,
then choose a common multiple to count residue classes exactly. -/

namespace ER.Sharp

open Finset

/-- Each sampled prime still divides a multiple of the original length. -/
theorem Sample.mul {S : Finset ℕ} {K L : ℕ} (h : Sample S K L) (n : ℕ) :
    Sample S K (L * n) :=
  ⟨h.pos, h.large, h.prime, h.lower, fun p hp => dvd_mul_of_dvd_left (h.divides p hp) n⟩

/-- Discarding any finite initial segment preserves divergence of the sum of
reciprocals of the primes. -/
private theorem large_prime_weight (K : ℕ) :
    ∃ S : Finset ℕ, (K : ℝ) ≤ weight S ∧ (∀ p ∈ S, Nat.Prime p) ∧ ∀ p ∈ S, K ≤ p := by
  let f := Set.indicator {p | Nat.Prime p} (fun n : ℕ => (1 : ℝ) / n)
  have hex : ∃ T : Finset ℕ, (K : ℝ) ≤ ∑ n ∈ T, f (n + K) := by
    by_contra! h
    apply not_summable_one_div_on_primes
    apply (summable_nat_add_iff (f := f) K).mp
    exact summable_of_sum_le (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _)
      (fun T => (h T).le)
  obtain ⟨T, hT⟩ := hex
  let S := (T.image fun n => n + K).filter Nat.Prime
  refine ⟨S, ?_, fun _ hp => (mem_filter.mp hp).2, ?_⟩
  · refine hT.trans_eq ?_
    unfold weight S
    rw [sum_filter, sum_image (fun _ _ _ _ he => Nat.add_right_cancel he)]
    simp [f, Set.indicator, one_div]
  · intro p hp
    obtain ⟨n, _, rfl⟩ := mem_image.mp (mem_filter.mp hp).1
    exact Nat.le_add_left K n

/-- The chosen side length can be arbitrarily large while every sampled prime
divides twice that length. -/
theorem sample_exists (K R : ℕ) (hK : 0 < K) :
    ∃ N : ℕ, 0 < N ∧ R ≤ N ∧ ∃ S : Finset ℕ, Sample S K (2 * N) := by
  obtain ⟨S, hlarge, hprime, hlower⟩ := large_prime_weight K
  let M := ∏ p ∈ S, p
  have hM : 0 < M := prod_pos (fun p hp => (hprime p hp).pos)
  refine ⟨(R + 1) * M, Nat.mul_pos (Nat.succ_pos _) hM,
    (Nat.le_succ R).trans (Nat.le_mul_of_pos_right _ hM), S, hK, hlarge, hprime, hlower, ?_⟩
  intro p hp
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q => q) hp) _) _

end ER.Sharp
