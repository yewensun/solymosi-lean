import Mathlib

/-!
# Polynomial solutions of a separated logarithmic derivative equation

The nonzero solutions with a given nonzero eigenvalue span one line.
Raising two solutions to complementary degrees gives the same eigenvalue.
Unique factorization then orders all solutions by divisibility. For two
simultaneous equations a least-degree pair generates every other pair
by a common power and independent nonzero scalars.
-/

namespace ER.Separated

open Polynomial

variable {K : Type} [Field K] [CharZero K]
  {A B P Q : Polynomial K} {a b : K}

/-- Comparison of degrees and top coefficients in the eigen-equation. -/
theorem eigen_leading (hA : A ≠ 0) (hB : B ≠ 0) (hp : P ≠ 0) (ha : a ≠ 0)
    (e : A * derivative P = C a * B * P) :
    0 < P.natDegree ∧ A.natDegree = B.natDegree + 1 ∧
      a = (P.natDegree : K) * (A.leadingCoeff / B.leadingCoeff) := by
  have hc := C_ne_zero.mpr ha
  have hd : derivative P ≠ 0 := by
    intro h
    rw [h, mul_zero] at e
    exact (mul_ne_zero (mul_ne_zero hc hB) hp) e.symm
  have hpos := Nat.pos_of_ne_zero (derivative_ne_zero.mp hd)
  refine ⟨hpos, ?_, ?_⟩
  · have h := congrArg natDegree e
    rw [natDegree_mul hA hd, natDegree_derivative, natDegree_mul (mul_ne_zero hc hB) hp,
      natDegree_C_mul ha] at h
    omega
  · have h := congrArg leadingCoeff e
    simp only [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_derivative] at h
    rw [← mul_div_assoc]
    apply (eq_div_iff (leadingCoeff_ne_zero.mpr hB)).mpr
    apply mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hp)
    exact h.symm.trans (by ring)

/-- The ratio of eigenvalues is determined by the ratio of the degrees. -/
theorem eigen_degree_ratio (hA : A ≠ 0) (hB : B ≠ 0) (hp : P ≠ 0) (hq : Q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (e₁ : A * derivative P = C a * B * P) (e₂ : A * derivative Q = C b * B * Q) :
    a * (Q.natDegree : K) = b * (P.natDegree : K) := by
  rw [(eigen_leading hA hB hp ha e₁).2.2, (eigen_leading hA hB hq hb e₂).2.2]
  ring

/-- Cancelling the leading term of two solutions with the same eigenvalue
would produce a third solution of a forbidden degree. -/
theorem eigen_equal (hA : A ≠ 0) (hB : B ≠ 0) (hp : P ≠ 0) (hq : Q ≠ 0)
    (ha : a ≠ 0) (e₁ : A * derivative P = C a * B * P)
    (e₂ : A * derivative Q = C a * B * Q) :
    C P.leadingCoeff * Q = C Q.leadingCoeff * P := by
  have hd : Q.natDegree = P.natDegree :=
    Nat.cast_injective (R := K) (mul_left_cancel₀ ha
      (eigen_degree_ratio hA hB hp hq ha ha e₁ e₂))
  let R := C P.leadingCoeff * Q - C Q.leadingCoeff * P
  have he : A * derivative R = C a * B * R := by
    simp only [R, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
    linear_combination C P.leadingCoeff * e₂ - C Q.leadingCoeff * e₁
  apply sub_eq_zero.mp
  change R = 0
  by_contra hR
  have hr : R.natDegree = P.natDegree :=
    Nat.cast_injective (R := K) (mul_left_cancel₀ ha
      (eigen_degree_ratio hA hB hp hR ha ha e₁ he))
  apply (leadingCoeff_ne_zero.mpr hR)
  rw [← coeff_natDegree, hr]
  change (C P.leadingCoeff * Q - C Q.leadingCoeff * P).coeff P.natDegree = 0
  rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_natDegree,
    ← hd, coeff_natDegree, mul_comm, sub_self]

theorem eigen_scale (hA : A ≠ 0) (hB : B ≠ 0) (hp : P ≠ 0) (hq : Q ≠ 0)
    (ha : a ≠ 0) (e₁ : A * derivative P = C a * B * P)
    (e₂ : A * derivative Q = C a * B * Q) :
    ∃ c : K, Q = C c * P := by
  refine ⟨Q.leadingCoeff / P.leadingCoeff, ?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp))
  rw [eigen_equal hA hB hp hq ha e₁ e₂, ← mul_assoc, ← C_mul,
    mul_div_cancel₀ _ (leadingCoeff_ne_zero.mpr hp)]

omit [CharZero K] in
theorem eigen_pow (e : A * derivative P = C a * B * P) (n : ℕ) :
    A * derivative (P ^ n) = C (a * (n : K)) * B * P ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow_succ, Nat.cast_succ, C_mul, pow_succ]
    linear_combination C ((n : K) + 1) * P ^ n * e

/-- Monotonicity of divisibility with respect to degree. No splitting-field
assumption is needed for this argument. -/
theorem eigen_divides (hA : A ≠ 0) (hB : B ≠ 0) (hp : P ≠ 0) (hq : Q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (e₁ : A * derivative P = C a * B * P) (e₂ : A * derivative Q = C b * B * Q)
    (hd : P.natDegree ≤ Q.natDegree) : P ∣ Q := by
  have hn := (eigen_leading hA hB hp ha e₁).1.ne'
  have he := eigen_pow e₁ Q.natDegree
  rw [eigen_degree_ratio hA hB hp hq ha hb e₁ e₂] at he
  obtain ⟨c, hc⟩ := eigen_scale hA hB (pow_ne_zero _ hp) (pow_ne_zero _ hq)
    (mul_ne_zero hb (Nat.cast_ne_zero.mpr hn)) he (eigen_pow e₂ P.natDegree)
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hn).mp
  rw [hc]
  exact (pow_dvd_pow P hd).trans (dvd_mul_left _ _)

omit [CharZero K] in
/-- Exact division subtracts the eigenvalues. -/
theorem eigen_quotient {R : K[X]} (hp : P ≠ 0)
    (e₁ : A * derivative P = C a * B * P)
    (e₂ : A * derivative (P * R) = C b * B * (P * R)) :
    A * derivative R = C (b - a) * B * R := by
  apply mul_left_cancel₀ hp
  rw [derivative_mul] at e₂
  rw [map_sub]
  linear_combination e₂ - R * e₁

/-- A pair of nonzero polynomials solving two equations with the same
nonzero eigenvalue. -/
def EigenPair (S U V T P Q : Polynomial K) (a : K) : Prop :=
  P ≠ 0 ∧ Q ≠ 0 ∧ a ≠ 0 ∧
    S * derivative P = C a * U * P ∧ V * derivative Q = C a * T * Q

variable {S U V T R W : Polynomial K}

/-- Ordering simultaneous solutions by the first degree automatically
orders them by the second degree. -/
theorem EigenPair.degree_mono (h : EigenPair S U V T P Q a)
    (k : EigenPair S U V T R W b)
    (hS : S ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0) (hT : T ≠ 0)
    (hd : P.natDegree ≤ R.natDegree) : Q.natDegree ≤ W.natDegree := by
  obtain ⟨hp, hq, ha, e₁, e₂⟩ := h
  obtain ⟨hr, hw, hb, e₃, e₄⟩ := k
  have h₁ := eigen_degree_ratio hS hU hp hr ha hb e₁ e₃
  have h₂ := eigen_degree_ratio hV hT hq hw ha hb e₂ e₄
  have hcross : R.natDegree * Q.natDegree = P.natDegree * W.natDegree := by
    apply Nat.cast_injective (R := K)
    rw [Nat.cast_mul, Nat.cast_mul]
    apply mul_left_cancel₀ ha
    linear_combination (Q.natDegree : K) * h₁ - (P.natDegree : K) * h₂
  apply Nat.le_of_mul_le_mul_left _ (eigen_leading hS hU hp ha e₁).1
  rw [← hcross]
  exact Nat.mul_le_mul_right _ hd

/-- A minimal pair generates every simultaneous solution. The residual pair
in the induction step has strictly smaller first degree. -/
theorem primitive_of_minimal (hS : S ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0) (hT : T ≠ 0)
    (h : EigenPair S U V T P Q a)
    (hmin : ∀ R W b, EigenPair S U V T R W b → P.natDegree ≤ R.natDegree)
    (R W : K[X]) (b : K) (k : EigenPair S U V T R W b) :
    ∃ (n : ℕ) (c d : K), R = C c * P ^ n ∧ W = C d * Q ^ n := by
  generalize hx : R.natDegree = l
  induction l using Nat.strong_induction_on generalizing R W b with
  | h l ih =>
    have hd := hmin R W b k
    have hd' := h.degree_mono k hS hU hV hT hd
    obtain ⟨hp, hq, ha, e₁, e₂⟩ := h
    obtain ⟨hr, hw, hb, e₃, e₄⟩ := k
    by_cases hba : b = a
    · subst b
      obtain ⟨c, hc⟩ := eigen_scale hS hU hp hr ha e₁ e₃
      obtain ⟨d, hd⟩ := eigen_scale hV hT hq hw ha e₂ e₄
      exact ⟨1, c, d, by simpa only [pow_one] using hc, by simpa only [pow_one] using hd⟩
    obtain ⟨L, rfl⟩ := eigen_divides hS hU hp hr ha hb e₁ e₃ hd
    obtain ⟨M, rfl⟩ := eigen_divides hV hT hq hw ha hb e₂ e₄ hd'
    have hl : L ≠ 0 := right_ne_zero_of_mul hr
    have hm : M ≠ 0 := right_ne_zero_of_mul hw
    have hk : EigenPair S U V T L M (b - a) :=
      ⟨hl, hm, sub_ne_zero.mpr hba, eigen_quotient hp e₁ e₃, eigen_quotient hq e₂ e₄⟩
    have hlt : L.natDegree < l := by
      rw [natDegree_mul hp hl] at hx
      have := (eigen_leading hS hU hp ha e₁).1
      omega
    obtain ⟨n, c, d, hc, hd⟩ := ih _ hlt L M (b - a) hk rfl
    refine ⟨n + 1, c, d, ?_, ?_⟩
    · rw [hc, pow_succ]
      ring
    · rw [hd, pow_succ]
      ring

/-- Simultaneous polynomial eigenfunctions arise as common powers of a
single pair, up to independent constant factors. -/
theorem primitive (hS : S ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0) (hT : T ≠ 0)
    (H : ∃ P Q a, EigenPair S U V T P Q a) :
    ∃ P Q a, EigenPair S U V T P Q a ∧ ∀ R W b, EigenPair S U V T R W b →
      ∃ (n : ℕ) (c d : K), R = C c * P ^ n ∧ W = C d * Q ^ n := by
  classical
  have hex : ∃ d : ℕ, ∃ P Q a, EigenPair S U V T P Q a ∧ P.natDegree = d := by
    obtain ⟨P, Q, a, h⟩ := H
    exact ⟨P.natDegree, P, Q, a, h, rfl⟩
  obtain ⟨P, Q, a, h, hd⟩ := Nat.find_spec hex
  refine ⟨P, Q, a, h, primitive_of_minimal hS hU hV hT h ?_⟩
  intro R W b k
  rw [hd]
  exact Nat.find_min' hex ⟨R, W, b, k, rfl⟩

end ER.Separated
