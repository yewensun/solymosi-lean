import ER.LogOrder
import ER.TopPole

/-!
# Orders at infinity on an equal-degree row collision

Use the form R(x,y) (dx / Q'(y))^m, with R of degree strictly below
m(d-3). Every pole of x cancels with room for a further copy of x.
-/

namespace ER.RowOrder
open Polynomial DiscreteOrder LogOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
variable {x y : E} {D : Fin 1 → Derivation k E E} {d : ℤ}

theorem nonnegative (hd : Maximum O D d) (hD : D 0 x = 1) (hx : x ∈ O) : 0 ≤ d := by
  let u : Fin 1 → O := fun _ => ⟨x,hx⟩
  have hj : J D u = 1 := by
    rw [J, Matrix.det_fin_one]
    exact hD
  simpa only [hj, w_one] using hd.dominates u (by rw [hj]; exact one_ne_zero)

theorem log_bound (hd : Maximum O D d) (hD : D 0 x = 1) (h : x ≠ 0) :
    -w O x ≤ d + 1 := by
  have he : LogFrame.logDet D (fun _ => x) = x⁻¹ := by
    rw [LogFrame.logDet, Matrix.det_fin_one]
    simp [hD]
  simpa only [he,w_inv] using
    hd.log_le (fun _ => x) (fun _ => h) (by rw [he]; exact inv_ne_zero h)

theorem log_bound_at (hd : Maximum O D d) (hD : D 0 x = 1) (a : k)
    (h : x - algebraMap k E a ≠ 0) : -w O (x - algebraMap k E a) ≤ d + 1 :=
  log_bound hd (by rw [map_sub,hD,Derivation.map_algebraMap,sub_zero]) h

omit [IsDiscreteValuationRing O] in
theorem eval_mem (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hx : x ∈ O) (P : k[X]) : aeval x P ∈ O := by
  change eval₂ (algebraMap k E) x P ∈ O
  rw [eval₂_eq_sum]
  exact sum_mem fun i _ => mul_mem (hk _) (pow_mem hx i)

theorem pole (hk : ∀ c : k, algebraMap k E c ∈ O) (hx : 0 < w O x)
    {P : k[X]} (hp : P ≠ 0) : w O (aeval x P) = P.natDegree * w O x := by
  have hn : x ≠ 0 := by intro h; simp [h] at hx
  let t (i : ℕ) := algebraMap k E (P.coeff i) * x ^ i
  have ht (i) (hi : i ∈ P.support) : t i ≠ 0 := mul_ne_zero
    ((map_ne_zero_iff (algebraMap k E) (algebraMap k E).injective).mpr (mem_support_iff.mp hi))
    (pow_ne_zero _ hn)
  have hw i (hi : i ∈ P.support) : w O (t i) = (i:ℤ) * w O x := by
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp (ht i hi)
    rw [show t i = _ from rfl, w_mul O h1 h2, w_const O hk, zero_add, w_pow]
  have hl := natDegree_mem_support_of_nonzero hp
  have hm (i) (hi : i ∈ P.support) (he : i ≠ P.natDegree) :
      w O (t i) < w O (t P.natDegree) := by
    rw [hw _ hi,hw _ hl]
    apply mul_lt_mul_of_pos_right _ hx
    exact_mod_cast lt_of_le_of_ne (le_natDegree_of_mem_supp i hi) he
  change w O (eval₂ (algebraMap k E) x P) = _
  rw [eval₂_eq_sum]
  exact (dominant_term O hl (ht _ hl) hm).2.trans (hw _ hl)

theorem pole_pair (hk : ∀ c : k, algebraMap k E c ∈ O) {P Q : k[X]} {n : ℕ}
    (hn : 0 < n) (hp : P.natDegree = n) (hq : Q.natDegree = n)
    (he : aeval x P = aeval y Q) (hx : 0 < w O x) : w O y = w O x := by
  have h₁ : P ≠ 0 := by intro h; simp [h] at hp; omega
  have h₂ : Q ≠ 0 := by intro h; simp [h] at hq; omega
  have hn' : 0 < (n:ℤ) := by omega
  have hxp := pole hk hx h₁
  rw [hp,he] at hxp
  have hy : 0 < w O y := by
    by_contra! h
    have hh := (w_nonpos_iff O _).mpr (eval_mem hk ((w_nonpos_iff O _).mp h) Q)
    exact (mul_pos hn' hx).not_ge (hxp ▸ hh)
  rw [pole hk hy h₂,hq] at hxp
  exact mul_left_cancel₀ hn'.ne' hxp

theorem infinity [CharZero k] (hk : ∀ c : k, algebraMap k E c ∈ O)
    {Q : k[X]} {m n : ℕ} {R : MvPolynomial (Fin 2) k}
    (hq : Q.natDegree = n) (hdeg : R.totalDegree + 1 ≤ m * (n - 3))
    (hD : D 0 x = 1) (hd : Maximum O D d)
    (hx : 0 < w O x) (hy : w O y = w O x)
    (hr : MvPolynomial.aeval ![x,y] R ≠ 0)
    (hQ : aeval y Q.derivative ≠ 0) :
    w O (MvPolynomial.aeval ![x,y] R / (aeval y Q.derivative)^m) < (m : ℤ) * d := by
  have h3 : 3 < n := by
    by_contra! hh
    rw [Nat.sub_eq_zero_of_le hh, mul_zero] at hdeg
    omega
  have hx' : x ≠ 0 := by intro he; simp [he] at hx
  have hn := log_bound hd hD hx'
  have hq' : Q.derivative ≠ 0 := fun h => hQ (by rw [h,map_zero])
  have h1 := w_aeval_le hk ![x,y] R
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,hy,
    max_eq_left hx.le,max_self] at h1
  have h2 : (R.totalDegree : ℤ) + 1 ≤ (m:ℤ) * ((n : ℤ) - 3) := by
    have e := Int.ofNat_le.mpr hdeg
    rw [Int.natCast_add,Int.natCast_mul,Int.natCast_sub (by omega : 3 ≤ n)] at e
    exact e
  rw [w_div O hr (pow_ne_zero _ hQ),w_pow,pole hk (hy.symm ▸ hx) hq',
    natDegree_derivative, hq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hy]
  have h3' := mul_le_mul_of_nonneg_right h2 hx.le
  have h4 := mul_le_mul_of_nonneg_left (show -2 * w O x ≤ d by omega)
    (Int.natCast_nonneg m)
  linarith

end ER.RowOrder
