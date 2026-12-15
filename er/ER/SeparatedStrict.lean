import ER.SeparatedAdd
import ER.SeparatedDegree

/-!
# Strict degree case of the separated differential equation

When the degree comparison is strict, the leading coefficient of F with
respect to the first variable is constant. The leading equation then makes
the rational function T/V a polynomial. Applying the same argument after
transposition supplies U/S as well. Polynomial cancellation gives the
additive equation, including on the zero loci of S and V.
-/

namespace ER.Separated

open Polynomial
open MvPolynomial (pderiv)

variable {K : Type} [Field K] [CharZero K] {F : Biv K} {S U V T : Polynomial K}

/-- One strict degree comparison forces divisibility in the other variable. -/
theorem Solves.strict_dvd (h : Solves S U V T F) (hs : S ≠ 0) (ht : T ≠ 0)
    (hf : pderiv 0 F ≠ 0) (h₁ : S.natDegree < U.natDegree + 1) : V ∣ T := by
  obtain ⟨_,hv,hy⟩ := h.right_ne hs ht hf
  have hdeg : dx (pderiv 1 F) < dx F := by
    have he := h.degree_eq hs ht hf
    have hd := dx_pos hf
    omega
  have htop := eq_C_of_derivative_eq_zero (top_derivative_zero F hdeg)
  let c := ((dx F : K) * (S.leadingCoeff / U.leadingCoeff)) * (top F).coeff 0
  have hl : V * top (pderiv 1 F) = C c * T := by
    unfold c
    rw [h.leading hs ht hf, map_mul C (_ * _), mul_right_comm]
    exact congrArg (fun p => C ((dx F : K) * (S.leadingCoeff / U.leadingCoeff)) * p * T) htop
  have hc : c ≠ 0 := by
    intro hzero
    apply mul_ne_zero hv (top_ne hy)
    rw [hl, hzero, map_zero, zero_mul]
  refine ⟨top (pderiv 1 F) * C c⁻¹, ?_⟩
  rw [← mul_assoc, hl, mul_right_comm, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

/-- If both bounds are strict, every solution with nonzero first partial
is a polynomial in a sum of two univariates. -/
theorem Solves.additive_case (h : Solves S U V T F) (hs : S ≠ 0) (ht : T ≠ 0)
    (hf : pderiv 0 F ≠ 0) (h₁ : S.natDegree < U.natDegree + 1)
    (h₂ : V.natDegree < T.natDegree + 1) :
    ∃ P H G : Polynomial K, ∀ x y, MvPolynomial.eval ![x,y] F = P.eval (H.eval x + G.eval y) := by
  obtain ⟨hu,hv,hy⟩ := h.right_ne hs ht hf
  have hy' : pderiv 0 (flip F) ≠ 0 := by
    rw [flip_Xderiv]
    exact fun hz => hy (flip_injective (hz.trans (map_zero flip).symm))
  obtain ⟨P,hP⟩ := h.flip_eq.strict_dvd hv hu hy' h₂
  obtain ⟨Q,hQ⟩ := h.strict_dvd hs ht hf h₁
  obtain ⟨H,hH⟩ := additive_primitive P
  obtain ⟨G,hG⟩ := additive_primitive Q
  have hH' : derivative H ≠ 0 := by
    rw [hH]
    intro hz
    exact hu (by rw [hP, hz, mul_zero])
  have hG' : derivative G ≠ 0 := by
    rw [hG]
    intro hz
    exact ht (by rw [hQ, hz, mul_zero])
  have eq : pderiv 0 F * yp Q = pderiv 1 F * xp P := by
    apply mul_left_cancel₀ (mul_ne_zero (xp_ne hs) (yp_ne hv))
    unfold Solves at h
    rw [hP, hQ, map_mul, map_mul] at h
    linear_combination h
  have ev (x y : K) : MvPolynomial.eval ![x,y] (pderiv 0 F) * (derivative G).eval y =
      MvPolynomial.eval ![x,y] (pderiv 1 F) * (derivative H).eval x := by
    rw [hG, hH]
    simpa only [map_mul, eval_xp, eval_yp] using congrArg (MvPolynomial.eval ![x,y]) eq
  obtain ⟨R,hR⟩ := additive F H G hH' hG' ev
  exact ⟨R,H,G,hR⟩

end ER.Separated
