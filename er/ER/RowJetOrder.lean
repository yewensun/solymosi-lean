import ER.RowJet
import ER.DiscreteOrder
import ER.SeparatedDeficit

/-!
# Vanishing forced by the row interpolation ideals

First bound the multiplicative valuation on the full ideal by its values
on the two truncation generators. Only then take logarithms of nonzero
elements. The arithmetic uses the divisibility e ∣ gcd(e,f) q following
from e p = f q, and does not assume that the branch orders are primitive.
-/

namespace ER.RowJet

open Polynomial ER.Separated ER.DiscreteOrder

variable {K E : Type} [Field K] [Field E] [Algebra K E]
  (O : ValuationSubring E) {P Q : K[X]} {x y : E} {R : Biv K} {a b : K}
  {M N e f p q m : ℕ}

private theorem eval_mem (hk : ∀ c : K, algebraMap K E c ∈ O) (hx : x ∈ O) (hy : y ∈ O)
    (R : Biv K) : MvPolynomial.aeval ![x,y] R ∈ O := by
  induction R using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C]; exact hk c
  | add F G hF hG => rw [map_add]; exact add_mem hF hG
  | mul_X F i hF =>
    rw [map_mul, MvPolynomial.aeval_X]
    apply mul_mem hF
    fin_cases i
    · exact hx
    · exact hy

/-- This comparison holds at any valuation subring and allows zero
evaluations and zero centered coordinates. -/
theorem jet_valuation (hk : ∀ c : K, algebraMap K E c ∈ O) (hx : x ∈ O) (hy : y ∈ O)
    (heq : aeval x P = aeval y Q) (hjet : R ∈ jetIdeal P Q a b M N) :
    O.valuation (MvPolynomial.aeval ![x,y] R) ≤
      max (O.valuation ((x - algebraMap K E a)^M)) (O.valuation ((y - algebraMap K E b)^N)) := by
  unfold jetIdeal Ideal.span at hjet
  induction hjet using Submodule.span_induction with
  | mem F hF =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
    rcases hF with rfl | rfl | rfl
    · rw [map_sub, xp, yp, ← aeval_algHom_apply, ← aeval_algHom_apply,
        MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      change O.valuation (aeval x P - aeval y Q) ≤ _
      rw [heq, sub_self, map_zero]
      exact zero_le
    · rw [map_pow,map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
      exact le_max_left _ _
    · rw [map_pow,map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
      exact le_max_right _ _
  | zero => rw [map_zero,map_zero]; exact zero_le
  | add U V _ _ hU hV => rw [map_add]; exact O.valuation.map_add_le hU hV
  | smul U V _ hV =>
    rw [smul_eq_mul,map_mul,map_mul]
    exact (mul_le_of_le_one_left (zero_le)
      ((O.valuation_le_one_iff _).mpr (eval_mem O hk hx hy U))).trans hV

variable [IsDiscreteValuationRing O]

/-- Integer pole weights on the jet ideal. -/
theorem jet_order (hk : ∀ c : K, algebraMap K E c ∈ O) (hx : x ∈ O) (hy : y ∈ O)
    (heq : aeval x P = aeval y Q)
    (hx0 : x - algebraMap K E a ≠ 0) (hy0 : y - algebraMap K E b ≠ 0)
    (hR : MvPolynomial.aeval ![x,y] R ≠ 0) (hjet : R ∈ jetIdeal P Q a b M N) :
    w O (MvPolynomial.aeval ![x,y] R) ≤
      max ((M:ℤ) * w O (x - algebraMap K E a)) ((N:ℤ) * w O (y - algebraMap K E b)) := by
  rw [← w_pow, ← w_pow, le_max_iff, w_le_iff O hR (pow_ne_zero M hx0),
    w_le_iff O hR (pow_ne_zero N hy0), ← le_max_iff]
  exact jet_valuation O hk hx hy heq hjet

/-- The two truncation orders cover the required vanishing along every
branch of the collision, including nonprimitive multiples of its orders. -/
theorem deficit_arithmetic (he : 0 < e) (hf : 0 < f) (hq : 0 < q)
    (hbal : e * p = f * q) (hdiv : e ∣ m) :
    max (((m * deficit e f : ℕ) : ℤ) * -(p:ℤ))
      (((m * deficit e f / e : ℕ) : ℤ) * -(q:ℤ)) ≤
        -(m:ℤ) * ((e:ℤ)*p - p - q + 1) := by
  let N := m * deficit e f / e
  have hN : e * N = m * deficit e f := Nat.mul_div_cancel' (dvd_mul_of_dvd_left hdiv _)
  have hcmp : N * q ≤ m * deficit e f * p := by
    rw [← hN, Nat.mul_comm e N, Nat.mul_assoc, hbal, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right q (Nat.le_mul_of_pos_right N hf)
  have hg : e ≤ Nat.gcd e f * q := by
    apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ he) hq)
    rw [← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (dvd_mul_right _ _) (hbal ▸ dvd_mul_right e p)
  have hd : e * f + Nat.gcd e f ≤ deficit e f + e + f := by unfold deficit; omega
  have hg' : (e:ℤ) ≤ (Nat.gcd e f:ℤ) * q := by exact_mod_cast hg
  have hd' : (e:ℤ)*f + Nat.gcd e f ≤ (deficit e f:ℤ) + e + f := by exact_mod_cast hd
  have hb : (e:ℤ)*p = (f:ℤ)*q := by exact_mod_cast hbal
  have hN' : (e:ℤ)*N = (m:ℤ)*deficit e f := by exact_mod_cast hN
  have hs : (e:ℤ) * ((e:ℤ)*p - p - q + 1) ≤ (deficit e f:ℤ)*q := by
    linear_combination (q:ℤ) * hd' + hg' + ((e:ℤ)-1)*hb
  have hn : (m:ℤ) * ((e:ℤ)*p - p - q + 1) ≤ (N:ℤ)*q := by
    apply (mul_le_mul_iff_right₀ (show (0:ℤ) < e by exact_mod_cast he)).mp
    rw [mul_left_comm, ← mul_assoc (e:ℤ) (N:ℤ), hN', mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hcmp' : (N:ℤ)*q ≤ ((m * deficit e f : ℕ):ℤ)*p := by exact_mod_cast hcmp
  rw [max_le_iff, mul_neg, mul_neg, neg_mul, neg_le_neg_iff, neg_le_neg_iff]
  exact ⟨hn.trans hcmp', hn⟩

/-- Vanishing for a prescribed jet from the interpolation construction. -/
theorem deficit_order_of_jet (hk : ∀ c : K, algebraMap K E c ∈ O)
    (hx : x ∈ O) (hy : y ∈ O) (heq : aeval x P = aeval y Q)
    (hR : MvPolynomial.aeval ![x,y] R ≠ 0)
    (he : 0 < e) (hf : 0 < f) (hp : 0 < p) (hq : 0 < q)
    (hbal : e*p = f*q) (hdiv : e ∣ m)
    (wx : w O (x - algebraMap K E a) = -(p:ℤ))
    (wy : w O (y - algebraMap K E b) = -(q:ℤ))
    (hjet : R ∈ jetIdeal P Q a b (m * deficit e f) (m * deficit e f / e)) :
    w O (MvPolynomial.aeval ![x,y] R) ≤ -(m:ℤ) * ((e:ℤ)*p - p - q + 1) := by
  have hx0 : x - algebraMap K E a ≠ 0 := by
    intro h
    rw [h,w_zero] at wx
    omega
  have hy0 : y - algebraMap K E b ≠ 0 := by
    intro h
    rw [h,w_zero] at wy
    omega
  have ht := jet_order O hk hx hy heq hx0 hy0 hR hjet
  rw [wx,wy] at ht
  exact ht.trans (deficit_arithmetic he hf hq hbal hdiv)

/-- When the deficit is zero the truncation contains one and imposes
no condition on the interpolating polynomial. -/
theorem deficit_order (hk : ∀ c : K, algebraMap K E c ∈ O)
    (hx : x ∈ O) (hy : y ∈ O) (heq : aeval x P = aeval y Q)
    (hR : MvPolynomial.aeval ![x,y] R ≠ 0)
    (he : 0 < e) (hf : 0 < f) (hp : 0 < p) (hq : 0 < q)
    (hbal : e*p = f*q) (hdiv : e ∣ m)
    (wx : w O (x - algebraMap K E a) = -(p:ℤ))
    (wy : w O (y - algebraMap K E b) = -(q:ℤ))
    (hjet : deficit e f ≠ 0 → R ∈ jetIdeal P Q a b (m * deficit e f) (m * deficit e f / e)) :
    w O (MvPolynomial.aeval ![x,y] R) ≤ -(m:ℤ) * ((e:ℤ)*p - p - q + 1) := by
  apply deficit_order_of_jet O hk hx hy heq hR he hf hp hq hbal hdiv wx wy
  by_cases hd : deficit e f = 0
  · rw [hd,mul_zero]
    have hone : (1 : Biv K) ∈ jetIdeal P Q a b 0 (0 / e) := by
      apply Ideal.subset_span
      simp
    rw [(Ideal.eq_top_iff_one _).mpr hone]
    exact Submodule.mem_top
  · exact hjet hd

/-- A positive deficit is possible only over a critical point on the
first side. -/
theorem one_lt_of_deficit (he : 0 < e) (hd : deficit e f ≠ 0) : 1 < e := by
  by_contra! h
  obtain rfl : e = 1 := by omega
  simp [deficit] at hd

end ER.RowJet
