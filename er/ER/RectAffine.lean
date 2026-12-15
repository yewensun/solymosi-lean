import ER.RectHistory
import ER.SeparatedDegree

/-!
# Affine column recurrence

For a powered affine row, the ratio of the two translated vertical
coordinates is defined on every generic history. It is an explicit root
of a quotient depending only on the two horizontal coordinates. The
construction makes no choice of roots.
-/

noncomputable section
namespace ER.Rect.Affine

open Program Separated
open Polynomial (aeval)

variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {n : ℕ} [NeZero n]

def H (c : K) (A U V : Polynomial K) (e : ℕ) : Biv K :=
  MvPolynomial.C c + xp A * (xp U * MvPolynomial.X 1 + xp V) ^ e

def F (A U : Polynomial K) (e : ℕ) := A * U ^ e

def g (U V : Polynomial K) (x : E) := aeval x V / aeval x U

def D (U V : Polynomial K) (z : Fin (Size n) → E) (i j : Fin n) : E :=
  (Y z i.succ j + g U V (X z i j.succ)) / (Y z i.castSucc j + g U V (X z i j.castSucc))

variable {c : K} {A U V : Polynomial K} {e : ℕ} {z : Fin (Size n) → E}

private theorem xp_degree (P : Polynomial K) : (xp P).degreeOf 1 = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [map_add]
    apply Nat.eq_zero_of_le_zero
    simpa only [hP,hQ,max_self] using MvPolynomial.degreeOf_add_le 1 (xp P) (xp Q)
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,xp_C,xp_X,
      MvPolynomial.degreeOf_mul_X_pow_of_ne _ one_ne_zero, MvPolynomial.degreeOf_C]

theorem linear_degree (hU : U ≠ 0) (V : Polynomial K) :
    (xp U * MvPolynomial.X 1 + xp V).degreeOf 1 = 1 := by
  have he : (xp U * MvPolynomial.X 1).degreeOf 1 = 1 := by
    rw [MvPolynomial.degreeOf_mul_eq (xp_ne hU) (MvPolynomial.X_ne_zero _),
      xp_degree,MvPolynomial.degreeOf_X_self,zero_add]
  rw [MvPolynomial.degreeOf_add_eq_of_degreeOf_lt (by rw [he,xp_degree]; exact one_pos),he]

theorem linear_ne_zero (hU : U ≠ 0) (V : Polynomial K) :
    xp U * MvPolynomial.X 1 + xp V ≠ 0 := by
  intro h
  have := linear_degree hU V
  simp [h] at this

theorem degree (hA : A ≠ 0) (hU : U ≠ 0) (he : 0 < e) (c : K) (V : Polynomial K) :
    (H c A U V e).degreeOf 1 = e := by
  have hd : (xp A * (xp U * MvPolynomial.X 1 + xp V) ^ e).degreeOf 1 = e := by
    rw [MvPolynomial.degreeOf_mul_eq (xp_ne hA) (pow_ne_zero _ (linear_ne_zero hU V)),
      MvPolynomial.degreeOf_pow_eq _ _ _ (linear_ne_zero hU V),xp_degree,linear_degree hU,
      mul_one,zero_add]
  rw [H,add_comm,MvPolynomial.degreeOf_add_eq_of_degreeOf_lt
    (by rw [hd,MvPolynomial.degreeOf_C]; exact he),hd]

theorem aeval_xp (P : Polynomial K) (x y : E) :
    MvPolynomial.aeval ![x,y] (xp P) = aeval x P := by
  rw [xp, ← Polynomial.aeval_algHom_apply,MvPolynomial.aeval_X]
  rfl

theorem eval_ne_zero {P : Polynomial K} {x : E} (hx : Transcendental K x) (hP : P ≠ 0) :
    aeval x P ≠ 0 := mt (transcendental_iff.mp hx P) hP

theorem eval_linear (hU : U ≠ 0) (V : Polynomial K) {x : E} (hx : Transcendental K x) (y : E) :
    MvPolynomial.aeval ![x,y] (xp U * MvPolynomial.X 1 + xp V) =
      aeval x U * (y + g U V x) := by
  rw [map_add,map_mul,aeval_xp,aeval_xp,MvPolynomial.aeval_X,Matrix.cons_val_one,Matrix.cons_val_zero,g,
    mul_add,mul_div_cancel₀ _ (eval_ne_zero hx hU)]

theorem translated_ne_zero (hU : U ≠ 0) (V : Polynomial K) {x y : E}
    (hi : AlgebraicIndependent K ![x,y]) : y + g U V x ≠ 0 := by
  have h : MvPolynomial.aeval ![x,y] (xp U * MvPolynomial.X 1 + xp V) ≠ 0 :=
    mt (algebraicIndependent_iff.mp hi _) (linear_ne_zero hU V)
  rw [eval_linear (x := x) hU V (hi.transcendental 0)] at h
  exact right_ne_zero_of_mul h

theorem eval_H (hU : U ≠ 0) (c : K) (A V : Polynomial K) (e : ℕ)
    {x : E} (hx : Transcendental K x) (y : E) :
    MvPolynomial.aeval ![x,y] (H c A U V e) =
      algebraMap K E c + aeval x (F A U e) * (y + g U V x)^e := by
  rw [H,map_add,MvPolynomial.aeval_C,map_mul,map_pow,aeval_xp,eval_linear hU V hx,mul_pow,
    F,map_mul,map_pow,mul_assoc]

theorem F_ne_zero (hA : A ≠ 0) (hU : U ≠ 0) (e : ℕ) : F A U e ≠ 0 :=
  mul_ne_zero hA (pow_ne_zero _ hU)

theorem eval_X_ne_zero {P : Polynomial K} (hP : P ≠ 0)
    (hp : AlgebraicIndependent K ((program n).cutProjection z)) (i : Fin n) (j : Fin (n+1)) :
    aeval (X z i j) P ≠ 0 :=
  eval_ne_zero (x_transcendental hp i j) hP

theorem eval_F_ne_zero (hA : A ≠ 0) (hU : U ≠ 0) (e : ℕ)
    (hp : AlgebraicIndependent K ((program n).cutProjection z)) (i : Fin n) (j : Fin (n+1)) :
    aeval (X z i j) (F A U e) ≠ 0 :=
  eval_X_ne_zero (F_ne_zero hA hU e) hp i j

variable (hA : A ≠ 0) (hU : U ≠ 0) (he : 0 < e)
    (hc : (program n).CutCompatible (H c A U V e) z)
    (hp : AlgebraicIndependent K ((program n).cutProjection z))

include hA hU he hc hp

theorem in_ne_zero (i j : Fin n) :
    Y z i.castSucc j + g U V (X z i j.castSucc) ≠ 0 :=
  translated_ne_zero hU V (pair_in_independent hc (by rw [degree hA hU he]; exact he.ne') hp i j)

theorem out_ne_zero (i j : Fin n) :
    Y z i.succ j + g U V (X z i j.succ) ≠ 0 :=
  translated_ne_zero hU V (pair_out_independent hc (by rw [degree hA hU he]; exact he.ne') hp i j)

theorem D_ne_zero (i j : Fin n) : D U V z i j ≠ 0 :=
  div_ne_zero (out_ne_zero hA hU he hc hp i j) (in_ne_zero hA hU he hc hp i j)

theorem D_pow (i j : Fin n) : D U V z i j ^ e =
    aeval (X z i j.castSucc) (F A U e) / aeval (X z i j.succ) (F A U e) := by
  have h := equation hc i j
  rw [eval_H hU c A V e (x_transcendental hp i j.castSucc),
      eval_H hU c A V e (x_transcendental hp i j.succ), add_right_inj] at h
  rw [D, div_pow]
  apply (div_eq_div_iff (pow_ne_zero _ (in_ne_zero hA hU he hc hp i j))
    (eval_F_ne_zero hA hU e hp i j.succ)).mpr
  rw [mul_comm]
  exact h.symm

theorem recurrence (i j : Fin n) :
    Y z i.succ j =
      D U V z i j * (Y z i.castSucc j + g U V (X z i j.castSucc)) - g U V (X z i j.succ) := by
  rw [D,div_mul_cancel₀ _ (in_ne_zero hA hU he hc hp i j),add_sub_cancel_right]

end ER.Rect.Affine
