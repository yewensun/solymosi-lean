import Mathlib

/-!
# Polynomial solutions of a separated differential equation

The bivariate polynomial F satisfies
S(x) T(y) F_x = U(x) V(y) F_y.
Viewing F as a polynomial in x over K[y], compare degrees and then leading
coefficients in that equation. In the case of strict inequality the leading
coefficient becomes constant, and the leading coefficient of F_y gives a
polynomial primitive of T/V. Equality gives an eigenpolynomial for V/T.
-/

namespace ER.Separated

noncomputable section

open Polynomial
open MvPolynomial (pderiv)

abbrev Biv (K : Type) [Field K] := MvPolynomial (Fin 2) K

variable {K : Type} [Field K]

def row : Biv K →ₐ[K] (K[X])[X] :=
  MvPolynomial.aeval ![X, C X]

def flip : Biv K →ₐ[K] Biv K :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)

def xp : K[X] →ₐ[K] Biv K := aeval (MvPolynomial.X 0)
def yp : K[X] →ₐ[K] Biv K := aeval (MvPolynomial.X 1)

def dx (F : Biv K) : ℕ := (row F).natDegree
def top (F : Biv K) : K[X] := (row F).leadingCoeff

@[simp] theorem row_C (a : K) : row (MvPolynomial.C a) = C (C a) := by
  rw [row, MvPolynomial.aeval_C]
  rfl

@[simp] theorem row_X₀ : row (MvPolynomial.X 0 : Biv K) = X := by simp [row]
@[simp] theorem row_X₁ : row (MvPolynomial.X 1 : Biv K) = C X := by simp [row]
@[simp] theorem flip_X₀ : flip (MvPolynomial.X 0 : Biv K) = MvPolynomial.X 1 := by simp [flip]
@[simp] theorem flip_X₁ : flip (MvPolynomial.X 1 : Biv K) = MvPolynomial.X 0 := by simp [flip]
@[simp] theorem flip_C (a : K) : flip (MvPolynomial.C a) = MvPolynomial.C a := by simp [flip]

@[simp] theorem flip_flip (F : Biv K) : flip (flip F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem flip_injective : Function.Injective (flip (K := K)) :=
  Function.LeftInverse.injective flip_flip

@[simp] theorem flip_Xderiv (F : Biv K) :
    pderiv 0 (flip F) = flip (pderiv 1 F) := by
  simpa [flip] using MvPolynomial.pderiv_rename
    (Equiv.swap (0 : Fin 2) 1).injective 1 F

@[simp] theorem flip_Yderiv (F : Biv K) :
    pderiv 1 (flip F) = flip (pderiv 0 F) := by
  simpa [flip] using MvPolynomial.pderiv_rename
    (Equiv.swap (0 : Fin 2) 1).injective 0 F

@[simp] theorem xp_C (a : K) : xp (C a) = MvPolynomial.C a := by
  rw [xp, aeval_C]
  rfl

@[simp] theorem yp_C (a : K) : yp (C a) = MvPolynomial.C a := by
  rw [yp, aeval_C]
  rfl

@[simp] theorem xp_X : xp (X : K[X]) = MvPolynomial.X 0 := by simp [xp]
@[simp] theorem yp_X : yp (X : K[X]) = MvPolynomial.X 1 := by simp [yp]

@[simp] theorem row_xp (P : K[X]) : row (xp P) = P.map C := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

@[simp] theorem row_yp (P : K[X]) : row (yp P) = C P := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

@[simp] theorem flip_xp (P : K[X]) : flip (xp P) = yp P := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

@[simp] theorem flip_yp (P : K[X]) : flip (yp P) = xp P := by
  calc
    _ = flip (flip (xp P)) := congrArg flip (flip_xp P).symm
    _ = _ := flip_flip _

theorem eval_row (F : Biv K) (x y : K) :
    eval y (eval (C x) (row F)) = MvPolynomial.eval ![x,y] F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

@[simp] theorem eval_xp (P : K[X]) (x y : K) :
    MvPolynomial.eval ![x,y] (xp P) = P.eval x := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

@[simp] theorem eval_yp (P : K[X]) (x y : K) :
    MvPolynomial.eval ![x,y] (yp P) = P.eval y := by
  rw [← eval_row, row_yp, eval_C]

theorem eval_ext [Infinite K] {F G : Biv K}
    (h : ∀ x y, MvPolynomial.eval ![x,y] F = MvPolynomial.eval ![x,y] G) : F = G := by
  apply MvPolynomial.funext
  intro z
  have he : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
  rw [he]
  exact h _ _

theorem row_injective [Infinite K] : Function.Injective (row (K := K)) := by
  intro F G he
  apply eval_ext
  intro x y
  rw [← eval_row, ← eval_row, he]

theorem row_dx (F : Biv K) :
    row (pderiv 0 F) = derivative (row F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [MvPolynomial.pderiv_X, hp,
      derivative_mul, mul_comm]

theorem row_dy (F : Biv K) (n : ℕ) :
    (row (pderiv 1 F)).coeff n = derivative ((row F).coeff n) := by
  induction F using MvPolynomial.induction_on generalizing n with
  | C a =>
    cases n <;> simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · cases n <;> simp [MvPolynomial.pderiv_X, hp,
        mul_comm (MvPolynomial.X _)]
    · simp [MvPolynomial.pderiv_X, hp,
        derivative_mul, coeff_mul_C, mul_comm (MvPolynomial.X _), add_comm]

theorem coeff_flip (F : Biv K) (m n : ℕ) :
    ((row F).coeff m).coeff n = ((row (flip F)).coeff n).coeff m := by
  induction F using MvPolynomial.induction_on generalizing m n with
  | C a => cases m <;> cases n <;> simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · cases m <;> simp [coeff_mul_C, hp]
    · cases n <;> simp [coeff_mul_C, hp]

theorem top_degree_bound (F : Biv K) : (top F).natDegree ≤ dx (flip F) := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  unfold top
  rw [← coeff_natDegree, coeff_flip, coeff_eq_zero_of_natDegree_lt hn, coeff_zero]

theorem dy_degree_bound (F : Biv K) : dx (pderiv 1 F) ≤ dx F := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [row_dy, coeff_eq_zero_of_natDegree_lt hn, map_zero]

theorem top_dy_of_eq (F : Biv K) (he : dx (pderiv 1 F) = dx F) :
    top (pderiv 1 F) = derivative (top F) := by
  unfold dx at he
  unfold top
  rw [← coeff_natDegree, he, row_dy, coeff_natDegree]

theorem top_derivative_zero (F : Biv K) (he : dx (pderiv 1 F) < dx F) :
    derivative (top F) = 0 := by
  unfold top
  rw [← coeff_natDegree, ← row_dy]
  exact coeff_eq_zero_of_natDegree_lt he

end
end ER.Separated

namespace ER.Separated

noncomputable section

open Polynomial
open MvPolynomial (pderiv)

variable {K : Type} [Field K]

/-- A fixed separated system of first-order linear differential equations. -/
def Solves (S U V T : K[X]) (F : Biv K) : Prop :=
  xp S * yp T * pderiv 0 F = xp U * yp V * pderiv 1 F

/-- This agrees with the rational separation condition in RectangleRank.
The names of the univariate factors follow the same order there. -/
def Separates (F : Biv K) : Prop :=
  ∃ U V S T : K[X], S ≠ 0 ∧ T ≠ 0 ∧ ∀ x y,
    MvPolynomial.eval ![x,y] (pderiv 0 F) * S.eval x * T.eval y =
    MvPolynomial.eval ![x,y] (pderiv 1 F) * U.eval x * V.eval y

variable {S U V T : K[X]} {F G : Biv K}

theorem Solves.flip_eq (h : Solves S U V T F) : Solves V T S U (flip F) := by
  unfold Solves at *
  have hh := congrArg flip h.symm
  simp only [map_mul, flip_xp, flip_yp] at hh
  rw [flip_Xderiv, flip_Yderiv, mul_comm (xp V), mul_comm (xp T)]
  exact hh

theorem Solves.sub (h : Solves S U V T F) (g : Solves S U V T G) :
    Solves S U V T (F-G) := by
  unfold Solves at *
  rw [map_sub, map_sub, mul_sub, mul_sub, h, g]

theorem Solves.scale (h : Solves S U V T F) (c : K) :
    Solves S U V T (MvPolynomial.C c * F) := by
  unfold Solves at *
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, zero_mul, zero_add, zero_add]
  rw [mul_left_comm, mul_left_comm (xp U * _), h]

theorem Solves.row_eq (h : Solves S U V T F) :
    S.map C * C T * derivative (row F) = U.map C * C V * row (pderiv 1 F) := by
  have he := congrArg row h
  simpa only [map_mul, row_xp, row_yp, row_dx] using he

variable [CharZero K]

theorem top_ne (hF : F ≠ 0) : top F ≠ 0 := by
  apply leadingCoeff_ne_zero.mpr
  intro hz
  exact hF (row_injective (hz.trans (map_zero row).symm))

theorem dx_pos (hf : pderiv 0 F ≠ 0) : 0 < dx F := by
  apply Nat.pos_of_ne_zero
  apply derivative_ne_zero.mp
  rw [← row_dx]
  exact fun hz => hf (row_injective (hz.trans (map_zero row).symm))

omit [CharZero K] in
theorem xp_ne {A : K[X]} (ha : A ≠ 0) : xp A ≠ 0 := by
  intro hz
  have he := congrArg row hz
  rw [row_xp, map_zero] at he
  exact ha ((Polynomial.map_injective C C_injective) (he.trans (Polynomial.map_zero _).symm))

omit [CharZero K] in
theorem yp_ne {A : K[X]} (ha : A ≠ 0) : yp A ≠ 0 := by
  intro hz
  have he := congrArg row hz
  rw [row_yp, map_zero] at he
  exact C_ne_zero.mpr ha he

omit [CharZero K] in
theorem Solves.right_ne (h : Solves S U V T F) (hs : S ≠ 0) (ht : T ≠ 0)
    (hf : pderiv 0 F ≠ 0) : U ≠ 0 ∧ V ≠ 0 ∧ pderiv 1 F ≠ 0 := by
  have hn := mul_ne_zero (mul_ne_zero (xp_ne hs) (yp_ne ht)) hf
  unfold Solves at h
  rw [h] at hn
  refine ⟨?_, ?_, (mul_ne_zero_iff.mp hn).2⟩
  · intro he
    simp [he] at hn
  · intro he
    simp [he] at hn

theorem from_separates (h : Separates F) (hf : pderiv 0 F ≠ 0) :
    ∃ S U V T : K[X], S ≠ 0 ∧ U ≠ 0 ∧ V ≠ 0 ∧ T ≠ 0 ∧ Solves S U V T F := by
  obtain ⟨U,V,S,T,hs,ht,h⟩ := h
  have he : Solves S U V T F := by
    apply eval_ext
    intro x y
    simp only [map_mul, eval_xp, eval_yp]
    rw [mul_comm _ (MvPolynomial.eval _ (pderiv 0 F)), ← mul_assoc, h,
      mul_comm _ (MvPolynomial.eval _ (pderiv 1 F)), ← mul_assoc]
  obtain ⟨hu,hv,_⟩ := he.right_ne hs ht hf
  exact ⟨S,U,V,T,hs,hu,hv,ht,he⟩

/-- Comparison of the two univariate degrees in the common equation. -/
theorem Solves.degree_eq (h : Solves S U V T F) (hs : S ≠ 0) (ht : T ≠ 0)
    (hf : pderiv 0 F ≠ 0) :
    S.natDegree + (dx F - 1) = U.natDegree + dx (pderiv 1 F) := by
  obtain ⟨hu,hv,hy⟩ := h.right_ne hs ht hf
  have hs' : S.map (C : K →+* K[X]) ≠ 0 :=
    fun H => hs ((Polynomial.map_injective _ C_injective) (H.trans (Polynomial.map_zero _).symm))
  have hu' : U.map (C : K →+* K[X]) ≠ 0 :=
    fun H => hu ((Polynomial.map_injective _ C_injective) (H.trans (Polynomial.map_zero _).symm))
  have hf' : derivative (row F) ≠ 0 := derivative_ne_zero.mpr (dx_pos hf).ne'
  have hy' : row (pderiv 1 F) ≠ 0 := leadingCoeff_ne_zero.mp (top_ne hy)
  have he := congrArg natDegree h.row_eq
  rw [natDegree_mul (mul_ne_zero hs' (C_ne_zero.mpr ht)) hf',
    natDegree_mul (mul_ne_zero hu' (C_ne_zero.mpr hv)) hy',
    natDegree_mul_C ht, natDegree_mul_C hv, natDegree_derivative,
    natDegree_map_eq_of_injective C_injective,
    natDegree_map_eq_of_injective C_injective] at he
  exact he

theorem Solves.degree_le (h : Solves S U V T F) (hs : S ≠ 0) (ht : T ≠ 0)
    (hf : pderiv 0 F ≠ 0) : S.natDegree ≤ U.natDegree + 1 := by
  have := h.degree_eq hs ht hf
  have := dy_degree_bound F
  omega

/-- Comparison of the leading coefficients. This identity covers both
the equality and strict cases in degree_le. -/
theorem Solves.leading (h : Solves S U V T F) (hs : S ≠ 0) (ht : T ≠ 0)
    (hf : pderiv 0 F ≠ 0) :
    V * top (pderiv 1 F) =
      C ((dx F : K) * (S.leadingCoeff / U.leadingCoeff)) * T * top F := by
  have hu := (h.right_ne hs ht hf).1
  have he := congrArg leadingCoeff h.row_eq
  simp only [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_map_of_injective C_injective,
    leadingCoeff_derivative] at he
  have hne := C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hu)
  apply mul_left_cancel₀ hne
  unfold top dx
  rw [← mul_assoc _ V, ← he, map_mul, map_natCast]
  have hu' : C U.leadingCoeff * C (S.leadingCoeff / U.leadingCoeff) =
      C S.leadingCoeff := by
    rw [← map_mul, mul_div_cancel₀ _ (leadingCoeff_ne_zero.mpr hu)]
  linear_combination -T * (row F).leadingCoeff * ((row F).natDegree : K[X]) * hu'

end
end ER.Separated
