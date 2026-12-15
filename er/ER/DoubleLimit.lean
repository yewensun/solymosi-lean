import Mathlib

/-!
# The two-root degeneration at infinity

The transformed expression is an actual polynomial in the parameter, with
coefficients in any commutative complex algebra. In particular the identities
hold with two independent polynomial variables for the spatial coordinates.
-/
namespace ER.DoubleLimit

open Polynomial

noncomputable section
section Family
variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Homogenization of a univariate polynomial at infinity. The polynomial
variable is the degeneration parameter. The spatial coordinate is `x`. -/
def hom (P : ℂ[X]) (x : A) : A[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    C (algebraMap ℂ A (P.coeff i) * x ^ i) * X ^ (P.natDegree - i)

lemma hom_zero (P : ℂ[X]) (x : A) :
    (hom P x).eval 0 = algebraMap ℂ A P.leadingCoeff * x ^ P.natDegree := by
  rw [hom, eval_finsetSum,
    Finset.sum_eq_single_of_mem P.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · simp
  · intro i hi hne
    have hlt := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hne
    simp [zero_pow (Nat.sub_pos_of_lt hlt).ne']

lemma hom_eval (P : ℂ[X]) (x : A) {t : ℂ} (ht : t ≠ 0) :
    (hom P x).eval (algebraMap ℂ A t) =
      algebraMap ℂ A (t ^ P.natDegree) * aeval (algebraMap ℂ A t⁻¹ * x) P := by
  rw [hom, eval_finsetSum, aeval_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [eval_mul, eval_C, eval_pow, eval_X, ← map_pow, pow_sub₀ _ ht hle, ← inv_pow,
    map_mul, map_pow _ t⁻¹, Algebra.smul_def, mul_pow]
  ring

/-- The original two-root polynomial, with denominators cleared. -/
def row (R P D : ℂ[X]) (a b : ℂ) (M N : ℕ) (x y : A) : A :=
  aeval x R * (aeval x D * y - algebraMap ℂ A a * aeval x P) ^ M *
    (aeval x D * y + algebraMap ℂ A b * aeval x P) ^ N

/-- In the unequal-degree case use `c = 0`, `U = P`, `j = 0`. For equal degrees
subtract the limiting ratio `c`, set `U = P - cD` and `j = deg D - deg U`. -/
def family (R U D : ℂ[X]) (a b c : ℂ) (M N j : ℕ) (x y : A) : A[X] :=
  hom R x * (hom D x * C y - C (algebraMap ℂ A a) * hom U x) ^ M *
    (X ^ j * (hom D x * C y + C (algebraMap ℂ A b) * hom U x) +
      C (algebraMap ℂ A ((a + b) * c)) * hom D x) ^ N

def order (R U : ℂ[X]) (M N j : ℕ) : ℕ :=
  R.natDegree + U.natDegree * M + (U.natDegree + j) * N

private lemma scale_ratio {t : ℂ} (ht : t ≠ 0) (m n : ℕ) :
    t ^ m * t ^ ((n : ℤ) - m) = t ^ n := by
  rw [zpow_sub₀ ht, zpow_natCast, zpow_natCast, mul_div_cancel₀ _ (pow_ne_zero _ ht)]

private lemma factors (A : Type*) [CommRing A] (u v w d s p a b c y : A)
    (h : u * s = d) (hc : c * d = c * (u * v)) :
    (d * w * y - a * (u * (p - c * w)) = u * (w * (a*c + s*y) - a * p)) ∧
    (v * (d * w * y + b * (u * (p - c * w))) + (a + b)*c * (d * w) =
      (u * v) * (w * (a*c + s*y) + b * p)) := by
  constructor
  · linear_combination -w*y*h
  · linear_combination -v*w*y*h + (a+b)*w*hc

/-- At every nonzero parameter the polynomial agrees with the prescribed
invertible affine changes followed by the common normalization. -/
theorem family_eval (R P D U : ℂ[X]) (a b c : ℂ) (M N j : ℕ)
    (hU : U = P - C c * D) (hj : c = 0 ∨ U.natDegree + j = D.natDegree)
    (x y : A) {t : ℂ} (ht : t ≠ 0) :
    (family R U D a b c M N j x y).eval (algebraMap ℂ A t) =
      algebraMap ℂ A (t ^ order R U M N j) *
        row R P D a b M N (algebraMap ℂ A t⁻¹ * x)
          (algebraMap ℂ A (a*c) + algebraMap ℂ A (t ^ ((D.natDegree : ℤ) - U.natDegree)) * y) := by
  let z := algebraMap ℂ A t⁻¹ * x
  have hres : aeval z U = aeval z P - algebraMap ℂ A c * aeval z D := by
    rw [hU, map_sub, map_mul, aeval_C]
  have hs : algebraMap ℂ A (t ^ U.natDegree) *
      algebraMap ℂ A (t ^ ((D.natDegree : ℤ) - U.natDegree)) =
      algebraMap ℂ A (t ^ D.natDegree) := by
    rw [← map_mul, scale_ratio ht]
  have hc : algebraMap ℂ A c * algebraMap ℂ A (t ^ D.natDegree) =
      algebraMap ℂ A c * (algebraMap ℂ A (t ^ U.natDegree) * (algebraMap ℂ A t) ^ j) := by
    rcases hj with h | h
    · simp [h]
    · rw [← h, pow_add, map_mul, map_pow _ t j]
  obtain ⟨h₁, h₂⟩ := factors A _ _ (aeval z D) _ _ (aeval z P)
    (algebraMap ℂ A a) (algebraMap ℂ A b) _ y hs hc
  simp only [family, eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X, hom_eval _ _ ht,
    row, map_mul (algebraMap ℂ A) (a + b) c, map_add (algebraMap ℂ A) a b,
    map_mul (algebraMap ℂ A) a c]
  change _ = _ * (aeval z R * _ * _)
  rw [hres, h₁, h₂]
  simp only [order, pow_add, pow_mul, map_mul, mul_pow, map_pow]
  ring

/-- The initial monomial at infinity. -/
def top (P : ℂ[X]) (x : A) : A :=
  algebraMap ℂ A P.leadingCoeff * x ^ P.natDegree

/-- The special fiber for distinct degrees, valid even at `x = 0`. -/
theorem two_zero (R P D : ℂ[X]) (a b : ℂ) (M N : ℕ) (x y : A) :
    (family R P D a b 0 M N 0 x y).eval 0 =
      top R x * (top D x * y - algebraMap ℂ A a * top P x) ^ M *
        (top D x * y + algebraMap ℂ A b * top P x) ^ N := by
  simp [family, hom_zero, top]

/-- The polynomial identity for the special fiber after cancellation of the
leading terms holds on the entire affine plane. -/
theorem one_zero (R U D : ℂ[X]) (a b c : ℂ) (M N j : ℕ) (hj : 0 < j) (x y : A) :
    (family R U D a b c M N j x y).eval 0 =
      top R x * (top D x * y - algebraMap ℂ A a * top U x) ^ M *
        (algebraMap ℂ A ((a+b)*c) * top D x) ^ N := by
  simp [family, hom_zero, top, zero_pow hj.ne']

end Family

def ratio (P D : ℂ[X]) : ℂ := P.leadingCoeff / D.leadingCoeff

def residual (P D : ℂ[X]) : ℂ[X] := P - C (ratio P D) * D

def ell (R D : ℂ[X]) (M N : ℕ) : ℕ := R.natDegree + D.natDegree * (M + N)

def scalar (R D : ℂ[X]) (M N : ℕ) : ℂ := R.leadingCoeff * D.leadingCoeff ^ (M + N)

lemma ratio_ne {P D : ℂ[X]} (hp : P ≠ 0) (hd : D ≠ 0) :
    ratio P D ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hd)

lemma scalar_ne {R D : ℂ[X]} (hr : R ≠ 0) (hd : D ≠ 0) (M N : ℕ) :
    scalar R D M N ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.mpr hr)
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hd))

lemma ell_eq {R D : ℂ[X]} (hr : R ≠ 0) (hd : D ≠ 0) (M N : ℕ) :
    ell R D M N = (R * D ^ (M + N)).natDegree := by
  rw [natDegree_mul hr (pow_ne_zero _ hd), natDegree_pow, ell, mul_comm D.natDegree]

/-- The first nonconstant term in the expansion at infinity is determined
by the degree of the nonzero residual. -/
theorem residual_degree {P D : ℂ[X]} (hd : D ≠ 0) (hdeg : P.natDegree = D.natDegree)
    (hnc : ∀ c : ℂ, P ≠ C c * D) :
    residual P D ≠ 0 ∧ (residual P D).natDegree < D.natDegree := by
  have hp : P ≠ 0 := by simpa using hnc 0
  have hc := ratio_ne hp hd
  have hu : residual P D ≠ 0 := sub_ne_zero.mpr (hnc _)
  refine ⟨hu, ?_⟩
  have hcd : C (ratio P D) * D ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) hd
  have he : P.degree = (C (ratio P D) * D).degree := by
    rw [degree_eq_natDegree hp, degree_eq_natDegree hcd, natDegree_C_mul hc, hdeg]
  have hl : P.leadingCoeff = (C (ratio P D) * D).leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, ratio, div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hd)]
  have hlt : (residual P D).degree < P.degree := degree_sub_lt_left he hp hl
  rw [degree_eq_natDegree hu, degree_eq_natDegree hp, hdeg] at hlt
  exact_mod_cast hlt

/-- The normalizing power for a two-root limit is the degree of the
constant-in-y term after removing its scalar. -/
theorem two_order {R P D : ℂ[X]} {M N : ℕ} (hr : R ≠ 0) (hp : P ≠ 0)
    (hpos : 0 < (R * P ^ (M + N)).natDegree) (hneq : P.natDegree ≠ D.natDegree) :
    (P.natDegree : ℤ) - D.natDegree ≠ 0 ∧
    (order R P M N 0 : ℤ) = ell R D M N +
      ((M : ℤ) + N) * ((P.natDegree : ℤ) - D.natDegree) ∧
    order R P M N 0 = (R * P ^ (M + N)).natDegree ∧ 0 < order R P M N 0 := by
  have he : order R P M N 0 = (R * P ^ (M + N)).natDegree := by
    rw [← ell_eq hr hp]
    unfold order ell
    ring
  refine ⟨by omega, ?_, he, hpos.trans_eq he.symm⟩
  unfold order ell
  push_cast
  ring

/-- The one-root limit has positive exponents at both endpoints. -/
theorem one_order {R U D : ℂ[X]} {M N : ℕ} (hN : 0 < N)
    (hlt : U.natDegree < D.natDegree) (j : ℕ) (he : U.natDegree + j = D.natDegree) :
    0 < j ∧ j ≤ D.natDegree ∧ 0 < ell R D M N ∧
    order R U M N j + j*M = ell R D M N ∧
    N * D.natDegree ≤ order R U M N j ∧ 0 < N * D.natDegree := by
  have ho : order R U M N j + j*M = ell R D M N := by
    unfold order ell
    rw [← he]
    ring
  have hpos : 0 < N * D.natDegree := Nat.mul_pos hN (by omega)
  have hlo : N * D.natDegree ≤ order R U M N j := by
    unfold order
    rw [he, mul_comm N]
    omega
  exact ⟨by omega, by omega, by omega, ho, hlo, hpos⟩

private lemma amap (x : ℂ) : algebraMap ℂ ℂ x = x := rfl

private lemma top_eq {P D : ℂ[X]} (hd : D ≠ 0) {x : ℂ} (hx : x ≠ 0) :
    top P x = top D x * (ratio P D * x ^ ((P.natDegree : ℤ) - D.natDegree)) := by
  unfold top ratio
  simp only [amap]
  calc
    _ = (D.leadingCoeff * (P.leadingCoeff / D.leadingCoeff)) *
        (x ^ D.natDegree * x ^ ((P.natDegree : ℤ) - D.natDegree)) := by
      rw [mul_div_cancel₀ _ (leadingCoeff_ne_zero.mpr hd), scale_ratio hx]
    _ = _ := by ring

private lemma top_prod (R D : ℂ[X]) (x : ℂ) (M N : ℕ) :
    top R x * (top D x) ^ M * (top D x) ^ N = scalar R D M N * x ^ ell R D M N := by
  simp only [top, scalar, ell, amap, mul_pow, pow_add, pow_mul]
  ring

/-- The two-root special fiber in the notation of Section 8. -/
theorem two_limit (R P D : ℂ[X]) (hd : D ≠ 0) (a b : ℂ) (M N : ℕ)
    {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    (family R P D a b 0 M N 0 x y).eval 0 =
      scalar R D M N * x ^ ell R D M N *
        (y - (a * ratio P D) * x ^ ((P.natDegree : ℤ) - D.natDegree)) ^ M *
        (y - (-b * ratio P D) * x ^ ((P.natDegree : ℤ) - D.natDegree)) ^ N := by
  rw [two_zero, top_eq (P := P) hd hx, ← top_prod]
  simp only [amap]
  generalize top R x = r
  generalize top D x = d
  generalize ratio P D = c
  generalize x ^ ((P.natDegree : ℤ) - D.natDegree) = z
  rw [show d * y - a * (d * (c * z)) = d * (y - (a*c)*z) by ring,
    show d * y + b * (d * (c * z)) = d * (y - (-b*c)*z) by ring,
    mul_pow, mul_pow]
  ring

/-- The limit at equal degrees has a single moving root with exponent `-j`. -/
theorem one_limit (R U D : ℂ[X]) (hd : D ≠ 0) (a b c : ℂ) (M N j : ℕ)
    (hj : 0 < j) (he : U.natDegree + j = D.natDegree) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    (family R U D a b c M N j x y).eval 0 =
      (scalar R D M N * ((a + b) * c) ^ N) * x ^ ell R D M N *
        (y - (a * ratio U D) * x ^ (-(j : ℤ))) ^ M := by
  rw [one_zero _ _ _ _ _ _ _ _ _ hj, top_eq (P := U) hd hx,
    show (U.natDegree : ℤ) - D.natDegree = -(j : ℤ) by omega,
    mul_right_comm (scalar R D M N) _ (x ^ ell R D M N), ← top_prod]
  simp only [amap]
  generalize top R x = r
  generalize top D x = d
  generalize ratio U D = q
  generalize x ^ (-(j : ℤ)) = z
  rw [show d * y - a * (d * (q * z)) = d * (y - (a*q)*z) by ring,
    mul_pow, mul_pow]
  ring

lemma distinct_roots {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a+b ≠ 0) (hc : c ≠ 0) :
    a*c ≠ 0 ∧ -b*c ≠ 0 ∧ a*c ≠ -b*c := by
  refine ⟨mul_ne_zero ha hc, mul_ne_zero (neg_ne_zero.mpr hb) hc, ?_⟩
  intro h
  exact hab (eq_neg_iff_add_eq_zero.mp (mul_right_cancel₀ hc h))

/-- The two-root endpoint is positive, and both roots are nonzero and
distinct. The parameters `a` and `b` can in particular be positive integers. -/
theorem unequal_data {R P D : ℂ[X]} {a b : ℂ} {M N : ℕ}
    (hd : D ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a+b ≠ 0) (hN : 0 < N)
    (hdeg : P.natDegree ≠ D.natDegree) (hpos : 0 < (R * P ^ (M+N)).natDegree) :
    let p : ℤ := (P.natDegree : ℤ) - D.natDegree
    let c := ratio P D
    p ≠ 0 ∧ (order R P M N 0 : ℤ) = ell R D M N + ((M : ℤ) + N)*p ∧
    order R P M N 0 = (R * P ^ (M+N)).natDegree ∧ 0 < order R P M N 0 ∧
    scalar R D M N ≠ 0 ∧ a*c ≠ 0 ∧ -b*c ≠ 0 ∧ a*c ≠ -b*c := by
  have hr : R ≠ 0 := by
    intro h
    simp [h] at hpos
  have hp : P ≠ 0 := by
    intro h
    simp [h, zero_pow (show M+N ≠ 0 by omega)] at hpos
  obtain ⟨he, ho, heq, hpositive⟩ := two_order hr hp hpos hdeg
  exact ⟨he, ho, heq, hpositive, scalar_ne hr hd M N, distinct_roots ha hb hab (ratio_ne hp hd)⟩

/-- Explicit data in the equal-degree case, including a nonzero constant
factor and a nonzero root in the one-root special fiber. -/
theorem equal_data {R P D : ℂ[X]} {a b : ℂ} {M N : ℕ}
    (hr : R ≠ 0) (hd : D ≠ 0) (ha : a ≠ 0) (hab : a+b ≠ 0) (hN : 0 < N)
    (hdeg : P.natDegree = D.natDegree) (hnc : ∀ c : ℂ, P ≠ C c * D) :
    let U := residual P D
    let j := D.natDegree - U.natDegree
    0 < j ∧ j ≤ D.natDegree ∧ U.natDegree + j = D.natDegree ∧
    0 < ell R D M N ∧ order R U M N j + j*M = ell R D M N ∧
    N * D.natDegree ≤ order R U M N j ∧ 0 < N * D.natDegree ∧
    scalar R D M N * ((a+b)*ratio P D)^N ≠ 0 ∧ a * ratio U D ≠ 0 := by
  obtain ⟨hu, hlt⟩ := residual_degree hd hdeg hnc
  have he := Nat.add_sub_of_le hlt.le
  obtain ⟨hj, hjd, hl, ho, hlo, hpos⟩ := one_order (R := R) (M := M) hN hlt _ he
  have hp : P ≠ 0 := by simpa using hnc 0
  exact ⟨hj, hjd, he, hl, ho, hlo, hpos,
    mul_ne_zero (scalar_ne hr hd M N) (pow_ne_zero N (mul_ne_zero hab (ratio_ne hp hd))),
    mul_ne_zero ha (ratio_ne hu hd)⟩

open Filter Topology

private lemma polynomial_limit (f : ℂ[X]) {u : ℂ → ℂ}
    (h : ∀ t ≠ 0, f.eval t = u t) : Tendsto u (𝓝[≠] 0) (𝓝 (f.eval 0)) := by
  apply ((f.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h t ht

/-- The scaled two-root expression tends to the asserted Laurent formula.
The polynomial identity `two_zero` extends the result across `x = 0`. -/
theorem two_tendsto (R P D : ℂ[X]) (hd : D ≠ 0) (a b : ℂ) (M N : ℕ)
    {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    let p : ℤ := (P.natDegree : ℤ) - D.natDegree
    Tendsto (fun t : ℂ => t ^ ((ell R D M N : ℤ) + ((M : ℤ) + N) * p) *
          row R P D a b M N (t⁻¹ * x) (t ^ (-p) * y))
      (𝓝[≠] 0) (𝓝 (scalar R D M N * x ^ ell R D M N *
        (y - (a * ratio P D) * x ^ p) ^ M * (y - (-b * ratio P D) * x ^ p) ^ N)) := by
  dsimp only
  rw [← two_limit R P D hd a b M N hx y]
  apply polynomial_limit
  intro t ht
  have ho : (ell R D M N : ℤ) + ((M : ℤ) + N) *
      ((P.natDegree : ℤ) - D.natDegree) = order R P M N 0 := by
    unfold order ell
    push_cast
    ring
  rw [ho, zpow_natCast, neg_sub]
  simpa only [amap, mul_zero, zero_add] using
    family_eval R P D P a b 0 M N 0 (by simp) (Or.inl rfl) x y ht

/-- Equal degrees force a positive shift order. Scaling around the first
root leaves only one moving root after specialization. -/
theorem one_tendsto {R P D : ℂ[X]} (hd : D ≠ 0)
    (hdeg : P.natDegree = D.natDegree) (hnc : ∀ c : ℂ, P ≠ C c * D)
    (a b : ℂ) (M N : ℕ) {x : ℂ} (hx : x ≠ 0) (y : ℂ) :
    let U := residual P D
    let j := D.natDegree - U.natDegree
    Tendsto (fun t : ℂ => t ^ (ell R D M N - j*M) *
          row R P D a b M N (t⁻¹ * x) (a * ratio P D + t ^ j * y))
      (𝓝[≠] 0) (𝓝 ((scalar R D M N * ((a+b)*ratio P D)^N) * x ^ ell R D M N *
        (y - (a * ratio U D) * x ^ (-(j : ℤ))) ^ M)) := by
  intro U j
  have hlt : U.natDegree < D.natDegree := (residual_degree hd hdeg hnc).2
  have hj : 0 < j := Nat.sub_pos_of_lt hlt
  have he : U.natDegree + j = D.natDegree := Nat.add_sub_of_le hlt.le
  rw [← one_limit R U D hd a b (ratio P D) M N j hj he hx y]
  apply polynomial_limit
  intro t ht
  have ho : ell R D M N - j*M = order R U M N j := by
    have eq : order R U M N j + j*M = ell R D M N := by
      unfold order ell
      rw [← he]
      ring
    rw [← eq, Nat.add_sub_cancel]
  rw [ho]
  have hz : (D.natDegree : ℤ) - U.natDegree = j := by omega
  simpa only [amap, hz, zpow_natCast] using
    family_eval R P D U a b (ratio P D) M N j rfl (Or.inr he) x y ht

end
end ER.DoubleLimit
