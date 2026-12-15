import ER.SeparatedReduction

/-!
# Uniqueness of the value giving a power

Each translate that is a nontrivial power divides the square of the
derivative. Two distinct translates are coprime, and their product has
degree strictly larger than that square.
-/

namespace ER.Separated

open Polynomial

variable {L : Type} [Field L] {f p q : L[X]} {v w : L} {k m : ℕ}

/-- The exponent inequality k ≤ 2(k−1) counts the ramification forced by
a power fiber without passing to a splitting field. -/
theorem power_dvd_derivative_sq (hk : 1 < k) (hp : f - C v = p ^ k) :
    f - C v ∣ derivative f ^ 2 := by
  have hd := congrArg derivative hp
  rw [derivative_sub, derivative_C, sub_zero, derivative_pow] at hd
  rw [hp, hd, mul_pow, mul_pow, ← pow_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) _) _

/-- At most one finite translate of a nonconstant polynomial over a
characteristic-zero field can be a nontrivial power. -/
theorem unique_power_value [CharZero L] (hf : f.natDegree ≠ 0) (hk : 1 < k) (hm : 1 < m)
    (hp : f - C v = p ^ k) (hq : f - C w = q ^ m) : v = w := by
  by_contra hne
  have hc : IsCoprime (f - C v) (f - C w) := by
    refine ⟨C (w - v)⁻¹,-C (w - v)⁻¹,?_⟩
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, sub_sub_sub_cancel_left, ← map_sub,
      ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)), map_one]
  have hd := hc.mul_dvd (power_dvd_derivative_sq hk hp) (power_dvd_derivative_sq hm hq)
  have hdeg := natDegree_le_of_dvd hd (pow_ne_zero 2 (derivative_ne_zero.mpr hf))
  rw [natDegree_mul (sub_C_nonzero hf v) (sub_C_nonzero hf w), natDegree_sub_C,
    natDegree_sub_C, natDegree_pow, natDegree_derivative] at hdeg
  omega

/-- If the inner row were a translated power at zero, or the outer
exponent were one, we could increase the maximal extraction exponent. -/
theorem Extraction.no_power_if_zero_or_one {K : Type} [Field K] [Algebra K L]
    {F : Biv K} {x : L} (e : Extraction F x) {v : K}
    (hz : v = 0 ∨ e.k = 1) (hk : 1 < k)
    (hp : e.H - C (algebraMap K L v) = p ^ k) : False := by
  rcases hz with rfl | h
  · rw [map_zero, map_zero, sub_zero] at hp
    have hm := e.maximal (k * e.k) e.c p (by rw [e.outer, hp, pow_mul])
    exact hm.not_gt (by simpa using Nat.mul_lt_mul_of_pos_right hk e.positive)
  · have ho := e.outer
    rw [h, pow_one, (e.normalized h).1, map_zero, map_zero, sub_zero] at ho
    have hm := e.maximal k v p (by rw [ho, hp])
    omega

end ER.Separated
