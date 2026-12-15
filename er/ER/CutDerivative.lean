import Mathlib

namespace ER

open MvPolynomial

/-- In characteristic zero, a monomial involving the chosen variable
gives a nonzero coefficient of the partial derivative. -/
theorem pderiv_ne_zero_of_degreeOf {k : Type} [Field k] [CharZero k]
    {H : MvPolynomial (Fin 2) k} {i : Fin 2} (h : H.degreeOf i ≠ 0) :
    MvPolynomial.pderiv i H ≠ 0 := by
  obtain ⟨d, hd, hi⟩ := (mem_vars_iff_mem_support i).mp (mem_vars_iff_degreeOf_ne_zero.mpr h)
  have hle : Finsupp.single i 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  let m := d - Finsupp.single i 1
  have hm : m + Finsupp.single i 1 = d := tsub_add_cancel_of_le hle
  have hn : (m i : k) + 1 ≠ 0 := by
    rw [← Nat.cast_succ, Nat.cast_ne_zero]
    exact Nat.succ_ne_zero _
  have hcoeff : (pderiv i H).coeff m ≠ 0 := by
    rw [coeff_pderiv, hm]
    exact mul_ne_zero (mem_support_iff.mp hd) hn
  intro heq
  exact hcoeff (by simp [heq])

end ER
