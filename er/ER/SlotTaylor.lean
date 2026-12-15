import ER.GridCharge

/-!
# The effect of changing one coordinate within its logarithmic slope bound

Write the translated polynomial as a polynomial in the increment t
in one coordinate. Differentiation in t agrees with the corresponding
partial derivative. Since the positive integers have weight zero, the
bound for one logarithmic derivative gives a bound on each coefficient
of the translated polynomial.
-/

noncomputable section

namespace ER

open MvPolynomial DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
variable {x : Fin 2 → E} {j : Fin 2} {s : ℤ}

namespace SlotTaylor

/-- The polynomial H evaluated after adding an indeterminate to x j. -/
def shift (x : Fin 2 → E) (j : Fin 2) :
    MvPolynomial (Fin 2) k →ₐ[k] Polynomial E :=
  aeval (fun i => if i = j then Polynomial.X + Polynomial.C (x i) else Polynomial.C (x i))

theorem eval_shift (x : Fin 2 → E) (j : Fin 2) (H : MvPolynomial (Fin 2) k) (t : E) :
    (shift x j H).eval t = aeval (Function.update x j (t + x j)) H := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [shift,aeval_C,aeval_C,IsScalarTower.algebraMap_apply k E (Polynomial E),
      Polynomial.algebraMap_eq,Polynomial.eval_C]
  | add P Q hp hq => rw [map_add,Polynomial.eval_add,hp,hq,map_add]
  | mul_X P i hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul]
    by_cases hi : i = j <;> simp [shift,hi]

theorem coeff_zero_shift (x : Fin 2 → E) (j : Fin 2) (H : MvPolynomial (Fin 2) k) :
    (shift x j H).coeff 0 = aeval x H := by
  simpa [Polynomial.coeff_zero_eq_eval_zero] using eval_shift x j H 0

theorem derivative_shift (x : Fin 2 → E) (j : Fin 2) (H : MvPolynomial (Fin 2) k) :
    Polynomial.derivative (shift x j H) = shift x j (pderiv j H) := by
  induction H using MvPolynomial.induction_on with
  | C c =>
    rw [shift,aeval_C,IsScalarTower.algebraMap_apply k E (Polynomial E),
      Polynomial.algebraMap_eq,Polynomial.derivative_C,pderiv_C,map_zero]
  | add P Q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X P i hp =>
    rw [map_mul,Polynomial.derivative_mul,hp,pderiv_mul,map_add,map_mul,map_mul]
    by_cases hi : i = j
    · subst i
      simp [shift]
    · simp [shift,hi,pderiv_X_of_ne hi]

end SlotTaylor

open SlotTaylor

variable [CharZero k]

theorem Slope.Maximal.coeff_shift_le (hs : Slope.Maximal (k := k) O x j s)
    (hi : AlgebraicIndependent k x) (hk : ∀ c : k, algebraMap k E c ∈ O)
    (P : MvPolynomial (Fin 2) k) (n : ℕ) (hn : (shift x j P).coeff n ≠ 0) :
    w O ((shift x j P).coeff n) ≤ w O (aeval x P) + n * s := by
  let _ : CharZero E := Algebra.charZero_of_charZero k E
  induction n generalizing P with
  | zero => simp [coeff_zero_shift]
  | succ n ih =>
    have hn' : (n : E) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      exact Nat.cast_ne_zero.mpr n.succ_ne_zero
    have hw : w O ((n : E) + 1) = 0 := by
      simpa using w_const O hk ((n : k) + 1)
    have he : (shift x j (pderiv j P)).coeff n =
        (shift x j P).coeff (n+1) * ((n : E)+1) := by
      rw [← derivative_shift,Polynomial.coeff_derivative]
    have hm : (shift x j (pderiv j P)).coeff n ≠ 0 := by
      rw [he]
      exact mul_ne_zero hn hn'
    have hd : pderiv j P ≠ 0 := by
      intro h
      exact hm (by rw [h,map_zero,Polynomial.coeff_zero])
    have hP : P ≠ 0 := fun h => hd (by rw [h,map_zero])
    have hh := hs.le P hd
    rw [w_div O (Program.eval_ne_of_indep hi hd) (Program.eval_ne_of_indep hi hP)] at hh
    have hb := ih (pderiv j P) hm
    rw [he,w_mul O hn hn',hw] at hb
    rw [Nat.cast_succ,add_mul,one_mul]
    omega

/-- Moving by an increment of weight at most the negative slope cannot
increase the weight of a polynomial with nonzero value at the new point. -/
theorem Slope.Maximal.update_le (hs : Slope.Maximal (k := k) O x j s)
    (hi : AlgebraicIndependent k x) (hk : ∀ c : k, algebraMap k E c ∈ O)
    (P : MvPolynomial (Fin 2) k) (z : E) (hz : w O (z - x j) + s ≤ 0)
    (hn : aeval (Function.update x j z) P ≠ 0) :
    w O (aeval (Function.update x j z) P) ≤ w O (aeval x P) := by
  by_cases hz' : z - x j = 0
  · rw [sub_eq_zero.mp hz', Function.update_eq_self]
  have he := eval_shift x j P (z - x j)
  rw [sub_add_cancel] at he
  rw [← he,Polynomial.eval_eq_sum,Polynomial.sum_def] at hn ⊢
  apply w_sum_le O hn
  intro n h
  have hm := Polynomial.mem_support_iff.mp h
  have hb := hs.coeff_shift_le hi hk P n hm
  rw [w_mul O hm (pow_ne_zero n hz'),w_pow]
  have ha := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hz
  rw [mul_add] at ha
  omega

namespace Program

variable {H : MvPolynomial (Fin 2) k} {u : Rate}

/-- For slope at most one, a change preserving the residue of the
chosen coordinate preserves integrality of the polynomial value. -/
theorem FullRate.bounded_slice (hf : FullRate O H x u)
    (hk : ∀ c : k, algebraMap k E c ∈ O) (j : Fin 2) (z : E)
    (hz : w O (z - x j) < 0) (hs : (if j = 0 then u.α else u.β) ≤ 1)
    (hb : w O (aeval x H) ≤ 0) : w O (aeval (Function.update x j z) H) ≤ 0 := by
  by_cases hn : aeval (Function.update x j z) H = 0
  · rw [hn,w_zero]
  have hm : Slope.Maximal (k := k) O x j (if j = 0 then u.α else u.β) := by
    fin_cases j
    · exact hf.mx
    · exact hf.my
  exact (hm.update_le hf.hi hk H z (by omega) hn).trans hb

end Program

end ER
