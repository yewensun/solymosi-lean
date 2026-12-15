import ER.SeparatedReduction

/-!
# Unique repeated roots after a translated power

The derivative multiplier of the outer power is nonzero over a nonzero
value. Thus local multiplicity is unchanged there. A repeated root of the
outer fiber must consequently lie over a critical value of the inner
polynomial, so uniqueness survives if only one such critical value occurs.
-/

namespace ER.Separated

open Polynomial

variable {L : Type} [Field L] [CharZero L] {f H : L[X]} {k s : ℕ} {c v α : L}

/-- Over a nonzero value of the power, the multiplicity is the inner
derivative multiplicity plus one. -/
theorem power_fiber_mult (hk : 0 < k) (he : f - C c = H ^ k)
    (hv : v ≠ 0) (hH : H.natDegree ≠ 0) {z : L} (hz : H.eval z ^ k = v ^ k) :
    (f - C (c + v ^ k)).rootMultiplicity z = H.derivative.rootMultiplicity z + 1 := by
  have hf : f.natDegree ≠ 0 := by
    rw [← natDegree_sub_C (a := c), he, natDegree_pow]
    exact mul_ne_zero hk.ne' hH
  have hmem : z ∈ fiber f (c + v ^ k) := by
    have h := congrArg (eval z) he
    rw [eval_sub, eval_C, eval_pow, hz] at h
    rw [mem_fiber hf, add_comm]
    exact sub_eq_iff_eq_add.mp h
  have hn : H.eval z ≠ 0 := by
    intro h
    rw [h, zero_pow hk.ne'] at hz
    exact pow_ne_zero k hv hz.symm
  have hmul : ¬ (C (k : L) * H ^ (k - 1)).IsRoot z := by
    rw [IsRoot.def, eval_mul, eval_C, eval_pow]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (pow_ne_zero _ hn)
  have hd := congrArg derivative he
  rw [derivative_sub, derivative_C, sub_zero, derivative_pow] at hd
  have hne := derivative_ne_zero.mpr hf
  rw [hd] at hne
  rw [← ramification_at hf hmem, hd, rootMultiplicity_mul hne, rootMultiplicity_eq_zero hmul,
    zero_add]

/-- If a repeated root is uniquely marked by its multiplicity, and only
its critical value collapses to the chosen outer value, then its mark and
uniqueness persist under the outer power. -/
theorem unique_in_power (hk : 0 < k) (he : f - C c = H ^ k)
    (hv : v ≠ 0) (hs : 1 < s) (hα : (H - C v).rootMultiplicity α = s)
    (huniq : ∀ y, (H - C v).rootMultiplicity y = s → y = α)
    (hsole : ∀ y, H.derivative.eval y = 0 → H.eval y ^ k = v ^ k → H.eval y = v) :
    (f - C (c + v ^ k)).rootMultiplicity α = s ∧
      ∀ y, (f - C (c + v ^ k)).rootMultiplicity y = s → y = α := by
  have hH : H.natDegree ≠ 0 := by
    intro h
    rw [eq_C_of_natDegree_eq_zero h, ← map_sub, rootMultiplicity_C] at hα
    omega
  have hf : f.natDegree ≠ 0 := by
    rw [← natDegree_sub_C (a := c), he, natDegree_pow]
    exact mul_ne_zero hk.ne' hH
  have hαv : H.eval α = v := by
    have hr := (rootMultiplicity_pos (sub_C_nonzero hH v) (x := α)).mp (by omega)
    rwa [IsRoot.def, eval_sub, eval_C, sub_eq_zero] at hr
  constructor
  · rw [power_fiber_mult hk he hv hH (congrArg (fun z => z ^ k) hαv),
      ramification_at hH ((mem_fiber hH).mpr hαv), hα]
  intro y hy
  have hyv : H.eval y ^ k = v ^ k := by
    have hr := (rootMultiplicity_pos (sub_C_nonzero hf (c + v ^ k)) (x := y)).mp (by omega)
    rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero] at hr
    have h := congrArg (eval y) he
    rw [eval_sub, eval_C, eval_pow, hr, add_sub_cancel_left] at h
    exact h.symm
  rw [power_fiber_mult hk he hv hH hyv] at hy
  have hcrit : H.derivative.IsRoot y :=
    (rootMultiplicity_pos (derivative_ne_zero.mpr hH)).mp (by omega)
  have hinner := hsole y hcrit hyv
  apply huniq
  rw [← ramification_at hH ((mem_fiber hH).mpr hinner), hy]

end ER.Separated
