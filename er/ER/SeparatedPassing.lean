import ER.SeparatedMotion

/-!
# Removing a translated outer power

A translated positive power over the constant field preserves which values
are nonconstant. Away from constant values its derivative factor is nonzero,
so it preserves the critical points with nonconstant values as well.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K]
  {k : ℕ} {c : K} {f H : L[X]}

/-- The preimage of the constant field under a translated positive power
is exactly the constant field. -/
theorem constant_power_iff (hk : 0 < k)
    (he : f - C (algebraMap K L c) = H ^ k) (y : L) :
    f.eval y ∈ Set.range (algebraMap K L) ↔ H.eval y ∈ Set.range (algebraMap K L) := by
  have hv := congrArg (eval y) he
  rw [eval_sub, eval_C, eval_pow] at hv
  constructor
  · rintro ⟨a,ha⟩
    apply algebraic_iff_constant.mp
    apply IsAlgebraic.of_pow hk
    rw [← hv, ← ha, ← map_sub]
    exact isAlgebraic_algebraMap _
  · rintro ⟨b,hb⟩
    exact ⟨b ^ k + c, by rw [map_add, map_pow, hb, ← hv, sub_add_cancel]⟩

/-- Removing an outer power preserves precisely the critical points
whose values lie outside the constant field. -/
theorem moving_power_iff [CharZero K] (hk : 0 < k)
    (he : f - C (algebraMap K L c) = H ^ k) (y : L) :
    (f.derivative.eval y = 0 ∧ f.eval y ∉ Set.range (algebraMap K L)) ↔
    (H.derivative.eval y = 0 ∧ H.eval y ∉ Set.range (algebraMap K L)) := by
  have : CharZero L := Algebra.charZero_of_charZero K L
  have hd := congrArg derivative he
  rw [map_sub, derivative_C, sub_zero, derivative_pow] at hd
  rw [hd, eval_mul, eval_mul, eval_C, eval_pow, constant_power_iff hk he y]
  constructor
  · rintro ⟨hz,hm⟩
    have hy : H.eval y ≠ 0 := fun h => hm ⟨0, by rw [map_zero, h]⟩
    have hn : (k : L) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    exact ⟨(mul_eq_zero.mp hz).resolve_left (mul_ne_zero hn (pow_ne_zero _ hy)), hm⟩
  · rintro ⟨hz,hm⟩
    exact ⟨by rw [hz, mul_zero],hm⟩

end ER.Separated
