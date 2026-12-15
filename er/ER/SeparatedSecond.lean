import ER.SeparatedDenominator

/-!
# The two-root family

An affine relation with a fixed critical point expresses both roots by
one rational function. Clearing its reduced denominator gives the full
polynomial identity. Evaluation at the moving critical value proves the
required nonconstancy of the remaining product.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {F : Biv K} {x α β : L} {c γ : K} {a b k : ℕ}

/-- The second polynomial form, with both linear factors over K[X].
The sign in the second factor is encoded by its parameter -b. -/
def FormII (F : Biv K) : Prop :=
  ∃ (k a b : ℕ) (c γ : K) (R B P : K[X]),
    0 < k ∧ 0 < a ∧ 0 < b ∧ 3 ≤ a+b ∧ Nat.Coprime a b ∧
    R ≠ 0 ∧ B ≠ 0 ∧ P ≠ 0 ∧ IsCoprime B P ∧ (R * P ^ (k*(a+b))).natDegree ≠ 0 ∧
    F = MvPolynomial.C c +
      xp R * lineFactor γ (a:K) B P ^ (k*a) * lineFactor γ (-(b:K)) B P ^ (k*b)

theorem two_root_parameter {u w : K} (hu : u ≠ 0)
    (hr : ∃ A B : K[X], aeval x B ≠ 0 ∧ α * aeval x B = aeval x A)
    (hrel : algebraMap K L u * (β - algebraMap K L γ) =
      algebraMap K L w * (α - algebraMap K L γ)) :
    ∃ P B : K[X], IsCoprime B P ∧ aeval x B ≠ 0 ∧
      aeval x B * (α - algebraMap K L γ) = algebraMap K L u * aeval x P ∧
      aeval x B * (β - algebraMap K L γ) = algebraMap K L w * aeval x P := by
  have hu' := (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hu
  let t := (α - algebraMap K L γ) / algebraMap K L u
  have ht : ∃ A B : K[X], aeval x B ≠ 0 ∧ t * aeval x B = aeval x A := by
    obtain ⟨A,B,hB,h⟩ := hr
    refine ⟨A-C γ*B,C u*B,by rw [map_mul,aeval_C]; exact mul_ne_zero hu' hB,?_⟩
    rw [map_mul,aeval_C,map_sub,map_mul,aeval_C,← h,← mul_assoc]
    unfold t
    rw [div_mul_cancel₀ _ hu',sub_mul]
  obtain ⟨P,B,hcp,hB,he⟩ := reduce_fraction ht
  have ha : aeval x B * (α - algebraMap K L γ) = algebraMap K L u * aeval x P := by
    rw [← he, ← mul_assoc, show algebraMap K L u * t = α - algebraMap K L γ from
      mul_div_cancel₀ _ hu',mul_comm]
  refine ⟨P,B,hcp,hB,ha,?_⟩
  apply mul_left_cancel₀ hu'
  linear_combination aeval x B * hrel + algebraMap K L w * ha

theorem moving_product {R B P : K[X]}
    (hF : F = MvPolynomial.C c +
      xp R * lineFactor γ (a:K) B P ^ (k*a) * lineFactor γ (-(b:K)) B P ^ (k*b))
    (hv : (specializeY F x).eval (algebraMap K L γ) ∉ Set.range (algebraMap K L)) :
    (R * P ^ (k*(a+b))).natDegree ≠ 0 := by
  intro he
  let T := R * P ^ (k*(a+b))
  have hh : aeval x R * (aeval x P) ^ (k*(a+b)) = algebraMap K L (T.coeff 0) := by
    rw [← map_pow, ← map_mul, eq_C_of_natDegree_eq_zero he, aeval_C]
  apply hv
  refine ⟨c + T.coeff 0 * (-(a:K))^(k*a) * (b:K)^(k*b),?_⟩
  rw [map_add,map_mul,map_mul,← hh,map_pow,map_pow,map_neg,eval_specializeY,hF]
  have hxp (D : K[X]) : MvPolynomial.aeval ![x,algebraMap K L γ] (xp D) = aeval x D := by
    rw [← eval_specializeY,specializeY_xp_base,eval_C]
  simp only [map_add,map_mul,map_pow,MvPolynomial.aeval_C,lineFactor,map_sub,hxp,
    MvPolynomial.aeval_X,Matrix.cons_val_one,Matrix.cons_val_zero,← neg_mul,neg_neg,sub_self,mul_zero,zero_sub,map_neg,
    Nat.mul_add,pow_add,mul_pow]
  ring

variable [CharZero K]

theorem formII_of_full_power (hx : Transcendental K x) (hk : 0 < k)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hcop : Nat.Coprime a b)
    (hr : ∃ A B : K[X], aeval x B ≠ 0 ∧ α * aeval x B = aeval x A)
    (hrel : ((a:L)+(b:L)) * algebraMap K L γ = (a:L)*β + (b:L)*α)
    {r : L} (he : specializeY F x - C (algebraMap K L c) =
      C r * (X-C α)^(k*a) * (X-C β)^(k*b))
    (hv : (specializeY F x).eval (algebraMap K L γ) ∉ Set.range (algebraMap K L)) :
    FormII F := by
  have hu : (a:K) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hw : -(b:K) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hb.ne')
  have hrel' : algebraMap K L (a:K) * (β - algebraMap K L γ) =
      algebraMap K L (-(b:K)) * (α - algebraMap K L γ) := by
    rw [map_natCast,map_neg,map_natCast]
    linear_combination -hrel
  obtain ⟨P,B,hcp,hB,hα,hβ⟩ := two_root_parameter hu hr hrel'
  rw [← specializeY_C, ← specializeY_sub] at he
  obtain ⟨R,hR⟩ := descend_two_factors hx hu hw hcp hα hβ he
  have hF := sub_eq_iff_eq_add'.mp hR
  have hn := moving_product hF hv
  refine ⟨k,a,b,c,γ,R,B,P,hk,ha,hb,by omega,hcop,?_,?_,?_,hcp,hn,hF⟩
  · intro h
    exact hn (by rw [h,zero_mul,natDegree_zero])
  · intro h
    exact hB (by rw [h,map_zero])
  · intro h
    have hpos := Nat.mul_pos hk (Nat.add_pos_left ha b)
    exact hn (by rw [h,zero_pow hpos.ne',mul_zero,natDegree_zero])

end ER.Separated
