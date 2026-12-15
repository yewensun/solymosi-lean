import ER.FormIData
import ER.BinomialModel
import ER.GenericPolynomial

/-!
# The normalized binomial in Form I

On the torus a single signed exponent treats both possible orders of the
two monomials. Off the torus the zero column rules out an additive form,
and a multiplicative form would force a zero row.
-/

namespace ER.FormILimit

open MvPolynomial OneRoot

variable {k : Type} [Field k] {a b d e : ℕ} {c : k}

/-- The initial polynomial can be evaluated even when a coordinate vanishes. -/
theorem aeval_initial {E : Type} [Field E] [Algebra k E] (a b d e : ℕ) (c : k) (x y : E) :
    aeval ![x,y] (initial a b d e c) =
      y ^ a * (y ^ d - algebraMap k E c * x * y ^ b) ^ e := by
  simp [initial]

theorem eval_initial (a b d e : ℕ) (c x y : k) :
    eval ![x,y] (initial a b d e c) = y ^ a * (y ^ d - c * x * y ^ b) ^ e := by
  simp [initial]

/-- On the torus the first coordinate occurs with exponent minus one in
the distinguished monomial. -/
theorem initial_torus {E : Type} [Field E] [Algebra k E] (a b d e : ℕ) (c : k)
    (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    aeval ![x,y] (initial a b d e c) =
      Valued.binomial 1 (e : ℤ) ((a + e * b : ℕ) : ℤ) ((d : ℤ) - b) (algebraMap k E c) x y := by
  rw [aeval_initial, Valued.binomial, Valued.monomial, mul_one, zpow_natCast,
    zpow_natCast, zpow_natCast, zpow_neg_one, zpow_sub₀ hy, zpow_natCast, zpow_natCast]
  have hi : y ^ d - algebraMap k E c * x * y ^ b =
      x * y ^ b * (x⁻¹ * (y ^ d / y ^ b) - algebraMap k E c) := by
    field_simp
  rw [hi, pow_add, Nat.mul_comm e b, pow_mul, mul_pow, mul_pow x]
  ring

/-- A zero column and no zero row preclude both special forms when the
polynomial depends on the first coordinate. -/
theorem nonspecial_of_zero_column [IsAlgClosed k] {F : MvPolynomial (Fin 2) k}
    (hz : ∀ x : k, eval ![x,0] F = 0)
    (hr : ∀ x : k, ¬ ∀ y : k, eval ![x,y] F = 0)
    (hv : ∃ x x' y : k, eval ![x,y] F ≠ eval ![x',y] F) : ¬ SpecialOver F := by
  obtain ⟨r,s,t,ht⟩ := hv
  have hu (U : Polynomial k) (hne : U.eval r ≠ U.eval s) :
      Function.Surjective (fun x => U.eval x) := by
    apply IsAlgClosed.eval_surjective
    intro h
    apply hne
    rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C, Polynomial.eval_C]
  rintro (⟨P,U,V,h⟩ | ⟨P,U,V,h⟩)
  · have hs := hu U (fun e => ht (by rw [h, h, e]))
    apply hr r
    intro y
    obtain ⟨x, hx⟩ := hs (U.eval r + V.eval y - V.eval 0)
    dsimp only at hx
    have h₀ := hz x
    rw [h, hx, sub_add_cancel] at h₀
    rw [h, h₀]
  · obtain ⟨x, hx⟩ := hu U (fun e => ht (by rw [h, h, e])) 0
    apply hr x
    intro y
    dsimp only at hx
    have h₀ := hz x
    rw [h, hx, zero_mul] at h₀
    rw [h, hx, zero_mul, h₀]

theorem initial_zero_column (he : 0 < e) (hB : 0 < a + e * b) (hD : 0 < a + e * d)
    (c x : k) : eval ![x,0] (initial a b d e c) = 0 := by
  rw [eval_initial]
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := fun h => by simp [h] at hB
    have hd : d ≠ 0 := fun h => by simp [h] at hD
    rw [zero_pow hb, zero_pow hd, mul_zero, sub_zero, zero_pow he.ne', mul_zero]
  · rw [zero_pow ha, zero_mul]

theorem initial_no_zero_row [CharZero k] (a : ℕ) (he : 0 < e) (hs : d ≠ b) (c x : k) :
    ¬ ∀ y : k, eval ![x,y] (initial a b d e c) = 0 := by
  intro h
  have h₁ := h 1
  rw [eval_initial, one_pow, one_pow, one_pow, one_mul, mul_one, pow_eq_zero_iff he.ne',
    sub_eq_zero] at h₁
  have h₂ := h 2
  rw [eval_initial, ← h₁, one_mul, mul_eq_zero] at h₂
  have hp := (pow_eq_zero_iff he.ne').mp (h₂.resolve_left (pow_ne_zero _ two_ne_zero))
  apply hs
  apply Nat.pow_right_injective (a := 2) le_rfl
  exact_mod_cast sub_eq_zero.mp hp

theorem initial_nonspecial [CharZero k] [IsAlgClosed k] (he : 0 < e) (hB : 0 < a + e * b)
    (hD : 0 < a + e * d) (hs : d ≠ b) (hc : c ≠ 0) :
    ¬ SpecialOver (initial a b d e c) := by
  apply nonspecial_of_zero_column (initial_zero_column he hB hD c)
    (initial_no_zero_row a he hs c)
  exact ⟨0, c⁻¹, 1, by simp [eval_initial, mul_inv_cancel₀ hc, zero_pow he.ne']⟩

/-- Both endpoint orders are positive and the slope is nonzero. -/
theorem initial_model [CharZero k] [IsAlgClosed k] (he : 0 < e) (hB : 0 < a + e * b)
    (hD : 0 < a + e * d) (hs : d ≠ b) (hc : c ≠ 0) :
    Model (initial a b d e c) e ((a + e * b : ℕ) : ℤ) ((d : ℤ) - b) c := by
  refine ⟨he, by exact_mod_cast hB, ?_, by omega, hc,
    not_special_degreeOf_ne_zero (initial_nonspecial he hB hD hs hc), ?_⟩
  · rw [show ((a + e * b : ℕ) : ℤ) + (e : ℤ) * (d - (b : ℤ)) = ((a + e * d : ℕ) : ℤ) by
      push_cast
      ring]
    exact_mod_cast hD
  · intro E _ _ x y hx hy
    exact initial_torus a b d e c x y hx hy

end ER.FormILimit
