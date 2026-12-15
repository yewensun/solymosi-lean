import Mathlib

/-!
# Additive polynomial solutions of a first-order equation

Over a characteristic-zero field, if the formal partials satisfy
Fₓ G'(y) = Fᵧ H'(x), with both one-variable derivatives nonzero, then F
is a polynomial in H(x) + G(y). The two lifted derivatives have no common
nonunit factor. Hence their common quotient in the gradient of F is a
polynomial, again satisfying the same equation by commutation of partials.
Its x-degree is smaller. The induction step integrates the outer polynomial.
-/

namespace ER.Separated

open MvPolynomial

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
private theorem exponent_le_degree {P : MvPolynomial (Fin 2) K}
    {s : Fin 2 →₀ ℕ} (hs : s ∈ P.support) (i : Fin 2) : s i ≤ P.degreeOf i := by
  rw [degreeOf_eq_sup]
  exact Finset.le_sup (f := fun t => t i) hs

/-- Vanishing of a partial derivative means the corresponding degree is zero. -/
theorem degree_zero_of_pderiv_zero {P : MvPolynomial (Fin 2) K} (i : Fin 2)
    (h : pderiv i P = 0) : P.degreeOf i = 0 := by
  rw [degreeOf_eq_sup]
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le ?_
  intro s hs
  by_contra! hpos
  let t := s - Finsupp.single i 1
  have hcoeff := coeff_pderiv (i := i) P t
  have he : t + Finsupp.single i 1 = s := Finsupp.sub_add_single_one_cancel hpos.ne'
  rw [h, he] at hcoeff
  have hc : (t i : K) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (t i))
  exact (mul_ne_zero (mem_support_iff.mp hs) hc) hcoeff.symm

omit [CharZero K] in
/-- Differentiation in a variable strictly decreases its degree if the
derivative is nonzero. -/
theorem pderiv_degree_lt {P : MvPolynomial (Fin 2) K} (i : Fin 2)
    (h : pderiv i P ≠ 0) : (pderiv i P).degreeOf i < P.degreeOf i := by
  have step (s : Fin 2 →₀ ℕ) (hs : s ∈ (pderiv i P).support) :
      s i < P.degreeOf i := by
    rw [mem_support_iff, coeff_pderiv] at hs
    have hs' := mem_support_iff.mpr (mul_ne_zero_iff.mp hs).1
    have hle := exponent_le_degree hs' i
    simpa using hle
  obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr (show (pderiv i P).support ≠ ∅ by
    simpa using h)
  rw [degreeOf_eq_sup]
  exact (Finset.sup_lt_iff ((Nat.zero_le _).trans_lt (step s hs))).mpr step

omit [CharZero K] in
private theorem const_of_degrees {P : MvPolynomial (Fin 2) K}
    (hx : P.degreeOf 0 = 0) (hy : P.degreeOf 1 = 0) : P = C (P.coeff 0) := by
  apply totalDegree_eq_zero_iff_eq_C.mp
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le ?_
  intro s hs
  have he : s = 0 := by
    ext i
    have h := exponent_le_degree hs i
    fin_cases i
    · exact Nat.eq_zero_of_le_zero (h.trans hx.le)
    · exact Nat.eq_zero_of_le_zero (h.trans hy.le)
  simp [he]

theorem const_of_partials {P : MvPolynomial (Fin 2) K}
    (hx : pderiv 0 P = 0) (hy : pderiv 1 P = 0) : P = C (P.coeff 0) :=
  const_of_degrees (degree_zero_of_pderiv_zero 0 hx) (degree_zero_of_pderiv_zero 1 hy)

omit [CharZero K] in
/-- Commutation of the two partial derivatives. -/
theorem pderiv_commute (P : MvPolynomial (Fin 2) K) :
    pderiv 0 (pderiv 1 P) = pderiv 1 (pderiv 0 P) := by
  apply MvPolynomial.ext
  intro s
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  simp [add_right_comm, mul_right_comm]

omit [CharZero K] in
private theorem deg_zero_factor {P Q : MvPolynomial (Fin 2) K}
    (hQ : Q ≠ 0) (h : P ∣ Q) (i : Fin 2) (hd : Q.degreeOf i = 0) :
    P.degreeOf i = 0 := by
  obtain ⟨R,rfl⟩ := h
  have hn := mul_ne_zero_iff.mp hQ
  rw [degreeOf_mul_eq hn.1 hn.2] at hd
  omega

/-- Nonzero polynomials supported on different variables are relatively prime. -/
theorem separate_relPrime {A B : MvPolynomial (Fin 2) K}
    (ha : A ≠ 0) (hb : B ≠ 0) (ha' : pderiv 1 A = 0) (hb' : pderiv 0 B = 0) :
    IsRelPrime A B := by
  intro D h₁ h₂
  have dx := deg_zero_factor hb h₂ 0 (degree_zero_of_pderiv_zero 0 hb')
  have dy := deg_zero_factor ha h₁ 1 (degree_zero_of_pderiv_zero 1 ha')
  have he := const_of_degrees dx dy
  have hd : D.coeff 0 ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact ha (zero_dvd_iff.mp (he ▸ h₁))
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hd).map C

/-- Every univariate polynomial in characteristic zero has a polynomial primitive. -/
theorem additive_primitive (P : Polynomial K) : ∃ Q : Polynomial K, Polynomial.derivative Q = P := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨Polynomial.C a * Polynomial.X, by simp⟩
  | add P Q hp hq =>
    obtain ⟨R,hR⟩ := hp
    obtain ⟨S,hS⟩ := hq
    exact ⟨R + S, by rw [Polynomial.derivative_add, hR, hS]⟩
  | monomial n a _ =>
    have hn : ((n+2 : ℕ) : K) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    refine ⟨Polynomial.C (a / ((n+2 : ℕ) : K)) * Polynomial.X ^ (n+2), ?_⟩
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc, ← map_mul,
      div_mul_cancel₀ _ hn, show n+2-1 = n+1 by omega]

omit [CharZero K] in
/-- Chain rule for a univariate polynomial composed with a bivariate one. -/
theorem partial_outer (i : Fin 2) (A : MvPolynomial (Fin 2) K) (P : Polynomial K) :
    pderiv i (Polynomial.aeval A P) =
      Polynomial.aeval A (Polynomial.derivative P) * pderiv i A := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add P Q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_mul]
  | monomial n a _ =>
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, ← C_eq_algebraMap,
      pderiv_C_mul, pderiv_pow, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      map_mul, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C,
      ← C_eq_algebraMap, map_natCast]
    ring

omit [CharZero K] in
/-- Evaluation of a composite polynomial after substituting two scalars. -/
theorem eval_outer (A : MvPolynomial (Fin 2) K) (P : Polynomial K) (z : Fin 2 → K) :
    eval z (Polynomial.aeval A P) = P.eval (eval z A) := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add P Q hp hq => simp [hp,hq]
  | monomial n a _ => simp

theorem univar_ne_zero (i : Fin 2) {P : Polynomial K} (hp : P ≠ 0) :
    Polynomial.aeval (X i : MvPolynomial (Fin 2) K) P ≠ 0 := by
  intro he
  apply hp
  apply Polynomial.funext
  intro x
  have h := congrArg (eval (fun _ => x)) he
  simpa only [eval_outer, eval_X, Polynomial.eval_zero, map_zero] using h

/-- A primitive gradient detects all polynomials constant along the same
level curves. No irreducibility theorem for the level curves is required. -/
theorem primitive_gradient (W : MvPolynomial (Fin 2) K)
    (hA : pderiv 0 W ≠ 0) (hrel : IsRelPrime (pderiv 0 W) (pderiv 1 W))
    (F : MvPolynomial (Fin 2) K)
    (he : pderiv 0 F * pderiv 1 W = pderiv 1 F * pderiv 0 W) :
    ∃ P : Polynomial K, F = Polynomial.aeval W P := by
  by_cases hx : pderiv 0 F = 0
  · have hy : pderiv 1 F = 0 := by
      rw [hx, zero_mul] at he
      exact (mul_eq_zero.mp he.symm).resolve_right hA
    refine ⟨Polynomial.C (F.coeff 0), ?_⟩
    rw [Polynomial.aeval_C, ← C_eq_algebraMap]
    exact const_of_partials hx hy
  have hd : pderiv 0 W ∣ pderiv 0 F := by
    apply hrel.dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_left _ _
  obtain ⟨R, hR⟩ := hd
  have hS : pderiv 1 F = pderiv 1 W * R := by
    apply mul_right_cancel₀ hA
    rw [← he, hR]
    ring
  have hRne : R ≠ 0 := by intro hz; rw [hR,hz,mul_zero] at hx; contradiction
  have hdeg : R.degreeOf 0 < F.degreeOf 0 := by
    have h := pderiv_degree_lt 0 hx
    rw [hR, degreeOf_mul_eq hA hRne] at h
    omega
  have next : pderiv 0 R * pderiv 1 W = pderiv 1 R * pderiv 0 W := by
    have h := pderiv_commute F
    rw [hS,hR,pderiv_mul,pderiv_mul,pderiv_commute W] at h
    simpa only [mul_comm (pderiv 1 W), mul_comm (pderiv 0 W)] using add_left_cancel h
  obtain ⟨P, hp⟩ := primitive_gradient W hA hrel R next
  obtain ⟨Q,hq⟩ := additive_primitive P
  let D := F - Polynomial.aeval W Q
  have hdx : pderiv 0 D = 0 := by
    unfold D
    rw [map_sub, partial_outer, hq, ← hp, hR, mul_comm, sub_self]
  have hdy : pderiv 1 D = 0 := by
    unfold D
    rw [map_sub, partial_outer, hq, ← hp, hS, mul_comm, sub_self]
  refine ⟨Polynomial.C (D.coeff 0) + Q, ?_⟩
  rw [map_add, Polynomial.aeval_C, ← C_eq_algebraMap, ← const_of_partials hdx hdy]
  exact (sub_add_cancel F _).symm
termination_by F.degreeOf 0

/-- Additive case of the separated differential equation. -/
theorem additive (F : MvPolynomial (Fin 2) K) (H G : Polynomial K)
    (hH : Polynomial.derivative H ≠ 0) (hG : Polynomial.derivative G ≠ 0)
    (he : ∀ x y : K, MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 0 F) *
      (Polynomial.derivative G).eval y = MvPolynomial.eval ![x,y] (MvPolynomial.pderiv 1 F) *
      (Polynomial.derivative H).eval x) :
    ∃ P : Polynomial K, ∀ x y, MvPolynomial.eval ![x,y] F = P.eval (H.eval x + G.eval y) := by
  let W : MvPolynomial (Fin 2) K := Polynomial.aeval (X 0) H + Polynomial.aeval (X 1) G
  have hx : pderiv 0 W = Polynomial.aeval (X 0) (Polynomial.derivative H) := by
    unfold W
    rw [map_add, partial_outer, partial_outer, pderiv_X_self, pderiv_X_of_ne one_ne_zero,
      mul_one, mul_zero, add_zero]
  have hy : pderiv 1 W = Polynomial.aeval (X 1) (Polynomial.derivative G) := by
    unfold W
    rw [map_add, partial_outer, partial_outer, pderiv_X_of_ne zero_ne_one, pderiv_X_self,
      mul_zero, mul_one, zero_add]
  have ha : pderiv 0 W ≠ 0 := hx.symm ▸ univar_ne_zero 0 hH
  have hb : pderiv 1 W ≠ 0 := hy.symm ▸ univar_ne_zero 1 hG
  have hrel : IsRelPrime (pderiv 0 W) (pderiv 1 W) := by
    refine separate_relPrime ha hb ?_ ?_
    · rw [hx, partial_outer, pderiv_X_of_ne zero_ne_one, mul_zero]
    · rw [hy, partial_outer, pderiv_X_of_ne one_ne_zero, mul_zero]
  have eq : pderiv 0 F * pderiv 1 W = pderiv 1 F * pderiv 0 W := by
    apply MvPolynomial.funext
    intro z
    have hz : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
    rw [hx, hy, map_mul, map_mul, eval_outer, eval_outer, eval_X, eval_X]
    simpa only [← hz] using he (z 0) (z 1)
  obtain ⟨P,hP⟩ := primitive_gradient W ha hrel F eq
  refine ⟨P, fun x y => ?_⟩
  rw [hP, eval_outer]
  simp [W, eval_outer]

end ER.Separated
