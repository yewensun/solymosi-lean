import ER.SeparatedDegree
import ER.SeparatedEigen
import ER.SeparatedAdd

/-!
# The multiplicative case of the separated equation

Equality in one leading-degree bound forces equality in the other.
The two leading coefficients form a simultaneous eigenpair. Subtracting
the corresponding product with an appropriate constant factor strictly
lowers the x-degree. A single minimal eigenpair works throughout the induction.
-/

namespace ER.Separated

noncomputable section

open Polynomial
open MvPolynomial (pderiv)

variable {K : Type} [Field K] [CharZero K]
variable {S U V T P Q : K[X]} {F : Biv K}

def weight (S U : K[X]) (F : Biv K) : K :=
  (dx F : K) * (S.leadingCoeff / U.leadingCoeff)

theorem weight_ne (hs : S ≠ 0) (hu : U ≠ 0) (hf : pderiv 0 F ≠ 0) :
    weight S U F ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (dx_pos hf).ne')
    (div_ne_zero (leadingCoeff_ne_zero.mpr hs) (leadingCoeff_ne_zero.mpr hu))

omit [CharZero K] in
private theorem nonconstant_ne (hf : pderiv 0 F ≠ 0) : F ≠ 0 := by
  intro he
  simp [he] at hf

omit [CharZero K] in
private theorem flip_partial (hf : pderiv 1 F ≠ 0) : pderiv 0 (flip F) ≠ 0 := by
  rw [flip_Xderiv]
  exact fun hz => hf (flip_injective (hz.trans (map_zero flip).symm))

/-- In the equality case the leading coefficient is an eigenpolynomial. -/
theorem Solves.top_eqn (h : Solves S U V T F) (hs : S ≠ 0) (ht : T ≠ 0)
    (hf : pderiv 0 F ≠ 0) (h₁ : S.natDegree = U.natDegree + 1) :
    V * derivative (top F) = C (weight S U F) * T * top F := by
  have hdeg := h.degree_eq hs ht hf
  have hpos := dx_pos hf
  rw [← top_dy_of_eq F (by omega)]
  exact h.leading hs ht hf

theorem Solves.other_balanced (h : Solves S U V T F) (hs : S ≠ 0) (ht : T ≠ 0)
    (hf : pderiv 0 F ≠ 0) (h₁ : S.natDegree = U.natDegree + 1) :
    V.natDegree = T.natDegree + 1 := by
  obtain ⟨hu,hv,_⟩ := h.right_ne hs ht hf
  exact (eigen_leading hv ht (top_ne (nonconstant_ne hf)) (weight_ne hs hu hf)
    (h.top_eqn hs ht hf h₁)).2.1

/-- Degree comparison in the two eigen-equations forces both corner
coefficients to have the full degree in the other variable. -/
theorem Solves.top_pair (h : Solves S U V T F) (hs : S ≠ 0) (ht : T ≠ 0)
    (hf : pderiv 0 F ≠ 0) (h₁ : S.natDegree = U.natDegree + 1) :
    EigenPair S U V T (top (flip F)) (top F) (weight S U F) ∧
      (top (flip F)).natDegree = dx F := by
  obtain ⟨hu,hv,hy⟩ := h.right_ne hs ht hf
  have h₂ := h.other_balanced hs ht hf h₁
  have hy' := flip_partial hy
  have e₁ := h.top_eqn hs ht hf h₁
  have e₂ := h.flip_eq.top_eqn hv hu hy' h₂
  have hP := top_ne (nonconstant_ne hy')
  have hQ := top_ne (nonconstant_ne hf)
  have ha := weight_ne hs hu hf
  have hb := weight_ne hv ht hy'
  have hw := (eigen_leading hv ht hQ ha e₁).2.2
  have hw' := (eigen_leading hs hu hP hb e₂).2.2
  let α := S.leadingCoeff / U.leadingCoeff
  let β := V.leadingCoeff / T.leadingCoeff
  have hα : α ≠ 0 :=
    div_ne_zero (leadingCoeff_ne_zero.mpr hs) (leadingCoeff_ne_zero.mpr hu)
  have hβ : β ≠ 0 :=
    div_ne_zero (leadingCoeff_ne_zero.mpr hv) (leadingCoeff_ne_zero.mpr ht)
  change (dx F : K) * α = ((top F).natDegree : K) * β at hw
  change (dx (flip F) : K) * β = ((top (flip F)).natDegree : K) * α at hw'
  have cross : dx F * dx (flip F) = (top (flip F)).natDegree * (top F).natDegree := by
    apply Nat.cast_injective (R := K)
    rw [Nat.cast_mul, Nat.cast_mul]
    apply mul_right_cancel₀ (mul_ne_zero hα hβ)
    calc
      _ = ((dx F : K) * α) * ((dx (flip F) : K) * β) := by ring
      _ = _ := by rw [hw, hw']; ring
  have hp : (top (flip F)).natDegree = dx F := by
    apply le_antisymm
    · simpa only [flip_flip] using top_degree_bound (flip F)
    · apply Nat.le_of_mul_le_mul_right _ (dx_pos hy')
      rw [cross]
      exact Nat.mul_le_mul_left _ (top_degree_bound F)
  have he : weight V T (flip F) = weight S U F := by
    rw [hp] at hw'
    exact hw'
  rw [he] at e₂
  exact ⟨⟨hP, hQ, ha, e₂, e₁⟩, hp⟩

omit [CharZero K] in
/-- A simultaneous eigenpair supplies a product solution. -/
theorem EigenPair.product {a : K} (h : EigenPair S U V T P Q a) :
    Solves S U V T (xp P * yp Q) := by
  obtain ⟨_,_,_,hp,hq⟩ := h
  have ex := congrArg xp hp
  have ey := congrArg yp hq
  simp only [map_mul, xp_C] at ex
  simp only [map_mul, yp_C] at ey
  have e₁ : pderiv 0 (xp P) = xp (derivative P) := by
    rw [xp, partial_outer, MvPolynomial.pderiv_X_self, mul_one]
  have e₂ : pderiv 1 (xp P) = 0 := by
    rw [xp, partial_outer, MvPolynomial.pderiv_X_of_ne zero_ne_one, mul_zero]
  have e₃ : pderiv 0 (yp Q) = 0 := by
    rw [yp, partial_outer, MvPolynomial.pderiv_X_of_ne one_ne_zero, mul_zero]
  have e₄ : pderiv 1 (yp Q) = yp (derivative Q) := by
    rw [yp, partial_outer, MvPolynomial.pderiv_X_self, mul_one]
  unfold Solves
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, e₁, e₂, e₃, e₄]
  linear_combination yp T * yp Q * ex - xp U * xp P * ey

/-- Subtract the product scaled to cancel its highest x-coefficient. -/
def trim (F : Biv K) : Biv K :=
  F - MvPolynomial.C (top (flip F)).leadingCoeff⁻¹ * (xp (top (flip F)) * yp (top F))

theorem Solves.trim_solves (h : Solves S U V T F) (hs : S ≠ 0) (ht : T ≠ 0)
    (hf : pderiv 0 F ≠ 0) (h₁ : S.natDegree = U.natDegree + 1) :
    Solves S U V T (trim F) :=
  h.sub ((h.top_pair hs ht hf h₁).1.product.scale _)

omit [CharZero K] in
private theorem smaller {R Z : (K[X])[X]} (h : 0 < R.natDegree)
    (he : Z.natDegree = R.natDegree) (hc : Z.leadingCoeff = R.leadingCoeff) :
    (R-Z).natDegree < R.natDegree := by
  suffices hh : (R-Z).natDegree ≤ R.natDegree - 1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_sub]
  by_cases hg : R.natDegree = n
  · rw [← hg, coeff_natDegree, ← he, coeff_natDegree, hc, sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : R.natDegree < n),
    coeff_eq_zero_of_natDegree_lt (by omega : Z.natDegree < n), sub_zero]

theorem Solves.trim_lt (h : Solves S U V T F) (hs : S ≠ 0) (ht : T ≠ 0)
    (hf : pderiv 0 F ≠ 0) (h₁ : S.natDegree = U.natDegree + 1) :
    dx (trim F) < dx F := by
  obtain ⟨⟨hp,hq,_⟩,hd⟩ := h.top_pair hs ht hf h₁
  have hl := leadingCoeff_ne_zero.mpr hp
  unfold dx trim
  rw [map_sub, map_mul, map_mul, row_C, row_xp, row_yp]
  apply smaller (dx_pos hf)
  · rw [natDegree_C_mul (C_ne_zero.mpr (inv_ne_zero hl)), natDegree_mul_C hq,
      natDegree_map_eq_of_injective C_injective]
    exact hd
  · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_mul,
      leadingCoeff_map_of_injective C_injective, leadingCoeff_C, ← mul_assoc,
      ← C_mul, inv_mul_cancel₀ hl, C_1, one_mul]
    rfl

end
end ER.Separated

namespace ER.Separated

open Polynomial
open MvPolynomial (pderiv)

variable {K : Type} [Field K] [CharZero K]
variable {S U V T P Q : K[X]} {F : Biv K}

/-- The same minimal product generator represents every polynomial solution
of this particular balanced separated equation. -/
theorem Solves.in_product (h : Solves S U V T F)
    (hs : S ≠ 0) (hu : U ≠ 0) (hv : V ≠ 0) (ht : T ≠ 0)
    (h₁ : S.natDegree = U.natDegree + 1)
    (gen : ∀ R W b, EigenPair S U V T R W b →
      ∃ (n : ℕ) (c d : K), R = C c * P ^ n ∧ W = C d * Q ^ n) :
    ∃ L : K[X], ∀ x y : K, MvPolynomial.eval ![x,y] F = L.eval (P.eval x * Q.eval y) := by
  generalize hn : dx F = k
  induction k using Nat.strong_induction_on generalizing F with
  | h k ih =>
    by_cases hf : pderiv 0 F = 0
    · have hy : pderiv 1 F = 0 := by
        unfold Solves at h
        rw [hf, mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left (mul_ne_zero (xp_ne hu) (yp_ne hv))
      refine ⟨C (F.coeff 0), fun x y => ?_⟩
      rw [eval_C]
      conv_lhs => rw [const_of_partials hf hy, MvPolynomial.eval_C]
    obtain ⟨n,c,d,hc,hd⟩ := gen _ _ _ (h.top_pair hs ht hf h₁).1
    have hlt := (h.trim_lt hs ht hf h₁).trans_eq hn
    obtain ⟨L,hL⟩ := ih (dx (trim F)) hlt (h.trim_solves hs ht hf h₁) rfl
    let b := (top (flip F)).leadingCoeff⁻¹
    refine ⟨L + C (b*c*d) * X ^ n, ?_⟩
    intro x y
    have he := hL x y
    unfold trim at he
    simp only [map_sub, map_mul, MvPolynomial.eval_C, eval_xp, eval_yp] at he
    rw [eval_add, ← he, eval_mul, eval_C, eval_pow, eval_X]
    unfold b
    rw [hc, hd]
    simp only [eval_mul, eval_C, eval_pow, mul_pow]
    ring

theorem Solves.multiplicative_case (h : Solves S U V T F) (hs : S ≠ 0) (ht : T ≠ 0)
    (hf : pderiv 0 F ≠ 0) (h₁ : S.natDegree = U.natDegree + 1) :
    ∃ L P Q : K[X], ∀ x y : K, MvPolynomial.eval ![x,y] F = L.eval (P.eval x * Q.eval y) := by
  obtain ⟨hu,hv,_⟩ := h.right_ne hs ht hf
  obtain ⟨P,Q,_,_,gen⟩ := primitive hs hu hv ht ⟨_, _, _, (h.top_pair hs ht hf h₁).1⟩
  obtain ⟨L,hL⟩ := h.in_product hs hu hv ht h₁ gen
  exact ⟨L,P,Q,hL⟩

end ER.Separated
