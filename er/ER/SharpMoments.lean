import ER.SharpDefs

/-! First and second moments of divisibility counts on a complete period. -/
namespace ER.Sharp

open Finset

theorem sum_hit_pos {L p : ℕ} (hp : 0 < p) (hd : p ∣ L) :
    ∑ x ∈ range L, hit p x = (L : ℝ) * (p : ℝ)⁻¹ := by
  obtain ⟨k, rfl⟩ := hd
  have hc : (range k).card = ((range (p * k)).filter (fun x => p ∣ x)).card := by
    apply card_bij (fun i _ => p * i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_range.mpr ((Nat.mul_lt_mul_left hp).mpr (mem_range.mp hi)),
        dvd_mul_right _ _⟩
    · intro i _ j _ he
      exact Nat.mul_left_cancel hp he
    · intro x hx
      obtain ⟨hlt, i, rfl⟩ := mem_filter.mp hx
      exact ⟨i, mem_range.mpr ((Nat.mul_lt_mul_left hp).mp (mem_range.mp hlt)), rfl⟩
  have hpos : (p : ℝ) ≠ 0 := by positivity
  unfold hit
  rw [sum_boole, ← hc, card_range, Nat.cast_mul, mul_comm (p : ℝ), mul_assoc,
    mul_inv_cancel₀ hpos, mul_one]

theorem sum_hit {L p : ℕ} (hp : Nat.Prime p) (hd : p ∣ L) :
    ∑ x ∈ range L, hit p x = (L : ℝ) * (p : ℝ)⁻¹ :=
  sum_hit_pos hp.pos hd

variable {S : Finset ℕ} {K L p q : ℕ}

theorem Sample.sum_score (h : Sample S K L) :
    ∑ x ∈ range L, score S x = (L : ℝ) * weight S := by
  unfold score weight
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun p hp => sum_hit (h.prime p hp) (h.divides p hp)

private theorem hit_mul (hc : Nat.Coprime p q) (x : ℕ) :
    hit p x * hit q x = hit (p * q) x := by
  have hd : p * q ∣ x ↔ p ∣ x ∧ q ∣ x :=
    ⟨fun hh => ⟨dvd_trans (dvd_mul_right _ _) hh, dvd_trans (dvd_mul_left _ _) hh⟩,
      fun ⟨hp, hq⟩ => hc.mul_dvd_of_dvd_of_dvd hp hq⟩
  by_cases hp : p ∣ x <;> by_cases hq : q ∣ x <;> simp [hit, hd, hp, hq]

private noncomputable def centered (p x : ℕ) := hit p x - (p : ℝ)⁻¹

private theorem mixed (h : Sample S K L) (hp : p ∈ S) (hq : q ∈ S) :
    ∑ x ∈ range L, centered p x * centered q x =
      (∑ x ∈ range L, hit p x * hit q x) - (L : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹ := by
  simp only [centered, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_hit (h.prime p hp) (h.divides p hp), sum_hit (h.prime q hq) (h.divides q hq),
    sum_const, card_range, nsmul_eq_mul]
  ring

private theorem off_diagonal (h : Sample S K L) (hp : p ∈ S) (hq : q ∈ S)
    (hne : p ≠ q) :
    ∑ x ∈ range L, centered p x * centered q x = 0 := by
  have hc := (Nat.coprime_primes (h.prime p hp) (h.prime q hq)).mpr hne
  have hd := hc.mul_dvd_of_dvd_of_dvd (h.divides p hp) (h.divides q hq)
  have hpos := Nat.mul_pos (h.prime p hp).pos (h.prime q hq).pos
  rw [mixed h hp hq]
  simp only [hit_mul hc, sum_hit_pos hpos hd, Nat.cast_mul, mul_inv_rev]
  ring

private theorem diagonal (h : Sample S K L) (hp : p ∈ S) :
    ∑ x ∈ range L, centered p x * centered p x =
      (L : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹) ^ 2) := by
  have hsq (x : ℕ) : hit p x * hit p x = hit p x := by
    unfold hit
    split <;> simp
  rw [mixed h hp hp]
  simp only [hsq, sum_hit (h.prime p hp) (h.divides p hp)]
  ring

/-- Pairwise coprimality makes the centered counts orthogonal on every
complete period. Thus the exact sum of squares has only diagonal terms. -/
theorem Sample.variance_eq (h : Sample S K L) :
    ∑ x ∈ range L, (score S x - weight S) ^ 2 =
      (L : ℝ) * ∑ p ∈ S, ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹) ^ 2) := by
  have hexp (x : ℕ) : (score S x - weight S) ^ 2 =
      ∑ p ∈ S, ∑ q ∈ S, centered p x * centered q x := by
    have hc : score S x - weight S = ∑ p ∈ S, centered p x := by
      simp only [score, weight, centered, sum_sub_distrib]
    rw [hc, sq, sum_mul_sum]
  simp_rw [hexp]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm, sum_eq_single_of_mem p hp]
  · exact diagonal h hp
  · exact fun q hq hne => off_diagonal h hp hq hne.symm

theorem Sample.variance (h : Sample S K L) :
    ∑ x ∈ range L, (score S x - weight S) ^ 2 ≤ (L : ℝ) * weight S := by
  rw [h.variance_eq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
  exact sum_le_sum fun p _ => sub_le_self _ (sq_nonneg _)

end ER.Sharp
