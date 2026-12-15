import Mathlib

/-! Algebraic initial form of a polynomial in case (I) of §8.1. -/

namespace ER.BinomialLimit

open Polynomial Filter Topology

/-- A complex polynomial which is not a kth power has a finite root of order
not divisible by k. -/
theorem exists_bad_root (F : ℂ[X]) (k : ℕ) (hk : 0 < k)
    (h : ¬ ∃ Q : ℂ[X], F = Q ^ k) :
    ∃ α : ℂ, 0 < F.rootMultiplicity α ∧ ¬ k ∣ F.rootMultiplicity α := by
  classical
  by_contra! hall
  apply h
  have hd (α : ℂ) : k ∣ F.rootMultiplicity α := by
    rcases (F.rootMultiplicity α).eq_zero_or_pos with ha | ha
    · rw [ha]
      exact dvd_zero _
    · exact hall α ha
  choose n hn using hd
  obtain ⟨L, hL⟩ := IsAlgClosed.exists_pow_nat_eq F.leadingCoeff hk
  refine ⟨C L * ∏ α ∈ F.roots.toFinset, (X - C α) ^ n α, ?_⟩
  rw [mul_pow, ← map_pow, hL, ← Finset.prod_pow]
  refine (IsAlgClosed.splits F).eq_prod_roots.trans ?_
  rw [Finset.prod_multiset_map_count]
  congr 1
  apply Finset.prod_congr rfl
  intro α _
  rw [count_roots, hn α, Nat.mul_comm, pow_mul]

private theorem order_pow (P : ℂ[X]) (h : P ≠ 0) (α : ℂ) (k : ℕ) :
    (P ^ k).rootMultiplicity α = k * P.rootMultiplicity α := by
  induction k with
  | zero => rw [pow_zero, ← C_1, rootMultiplicity_C, zero_mul]
  | succ k ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ h) h), ih, Nat.succ_mul]

private theorem factor (P : ℂ[X]) (h : P ≠ 0) (α : ℂ) :
    ∃ Q : ℂ[X], Q.eval α ≠ 0 ∧ P = (X - C α) ^ P.rootMultiplicity α * Q := by
  obtain ⟨Q, hQ, h0⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h α
  exact ⟨Q, by rwa [dvd_iff_isRoot, IsRoot.def] at h0, hQ⟩

/-- Choose the y-translation to separate the orders of the two coefficients. -/
theorem choose_shift (U V : ℂ[X]) (hU : U ≠ 0)
    (hV : ∀ β : ℂ, V + C β * U ≠ 0) (α : ℂ) :
    ∃ β : ℂ, (V + C β * U).rootMultiplicity α ≠ U.rootMultiplicity α := by
  by_cases he : V.rootMultiplicity α = U.rootMultiplicity α
  · obtain ⟨U₀, hu, hu'⟩ := factor U hU α
    obtain ⟨V₀, _, hv'⟩ := factor V (by simpa using hV 0) α
    let β := -V₀.eval α / U₀.eval α
    have hw : X - C α ∣ V₀ + C β * U₀ := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_add, eval_mul, eval_C, div_mul_cancel₀ _ hu]
      exact add_neg_cancel _
    refine ⟨β, ne_of_gt ?_⟩
    apply (le_rootMultiplicity_iff (hV β)).mpr
    rw [pow_succ]
    convert mul_dvd_mul (dvd_refl ((X - C α) ^ U.rootMultiplicity α)) hw using 1
    rw [he] at hv'
    conv_lhs =>
      rw [hu', hv']
    ring
  · exact ⟨0, by simpa using he⟩

private theorem eval_scaled (P : ℂ[X]) (h : P ≠ 0) (α : ℂ) :
    ∃ Q : ℂ[X], Q.eval α ≠ 0 ∧ ∀ t x : ℂ,
      P.eval (α + t * x) =
        t ^ P.rootMultiplicity α * x ^ P.rootMultiplicity α * Q.eval (α + t * x) := by
  obtain ⟨Q, h0, hQ⟩ := factor P h α
  refine ⟨Q, h0, fun t x => ?_⟩
  conv_lhs => rw [hQ]
  simp [mul_pow]

private theorem shift_pow (t : ℂ) (ht : t ≠ 0) (b c : ℕ) :
    t ^ b * t ^ ((c : ℤ) - b) = t ^ c := by
  rw [zpow_sub₀ ht, zpow_natCast, zpow_natCast]
  field_simp

private theorem eval_outer {n : ℕ} (R : MvPolynomial (Fin n) ℂ) (P : ℂ[X]) (v : Fin n → ℂ) :
    MvPolynomial.eval v (aeval R P) = P.eval (MvPolynomial.eval v R) := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

/-- Polynomial expression for the initial form, valid even at x = 0.
For negative p the factor x^(-p) clears the denominator. -/
noncomputable def model (k ℓ d : ℕ) (p : ℤ) (L u x y : ℂ) : ℂ :=
  if 0 ≤ p then L * x ^ ℓ * (y - u * x ^ p.toNat) ^ k
  else L * x ^ d * (x ^ (-p).toNat * y - u) ^ k

/-- The signed-exponent expression on the open set x ≠ 0. -/
theorem model_eq {k ℓ d : ℕ} {p : ℤ} (hd : (d : ℤ) = ℓ + k * p)
    (L u x y : ℂ) (hx : x ≠ 0) :
    model k ℓ d p L u x y = L * x ^ ℓ * (y - u * x ^ p) ^ k := by
  unfold model
  split_ifs with hp
  · rw [← zpow_natCast x p.toNat, Int.toNat_of_nonneg hp]
  · have he : ℓ = d + (-p).toNat * k := by
      have hn : ((-p).toNat : ℤ) = -p := by omega
      zify
      rw [hd, hn]
      ring
    have hv : x ^ (-p).toNat * (y - u * x ^ p) = x ^ (-p).toNat * y - u := by
      rw [mul_sub, mul_left_comm _ u, ← zpow_natCast x (-p).toNat,
        Int.toNat_of_nonneg (by omega), ← zpow_add₀ hx, neg_add_cancel, zpow_zero, mul_one]
    rw [← hv, he, pow_add, pow_mul, mul_pow]
    ring

private theorem model_factor (k a b c : ℕ) (A U W x y : ℂ) (hu : U ≠ 0) :
    x ^ a * A * (x ^ b * U * y + x ^ c * W) ^ k =
      model k (a + k * b) (a + k * c) ((c : ℤ) - b) (A * U ^ k) (-W / U) x y := by
  unfold model
  split_ifs with hp
  · have he : x ^ c = x ^ b * x ^ ((c : ℤ) - b).toNat := by
      rw [← pow_add, show b + ((c : ℤ) - b).toNat = c by omega]
    have inner : x ^ b * U * y + x ^ c * W =
        x ^ b * U * (y - -W / U * x ^ ((c : ℤ) - b).toNat) := by
      rw [he]
      field_simp
      ring
    rw [inner, pow_add, Nat.mul_comm k b, pow_mul, mul_pow, mul_pow (x ^ b)]
    ring
  · have he : x ^ b = x ^ c * x ^ (-((c : ℤ) - b)).toNat := by
      rw [← pow_add, show c + (-((c : ℤ) - b)).toNat = b by omega]
    have inner : x ^ b * U * y + x ^ c * W =
        x ^ c * U * (x ^ (-((c : ℤ) - b)).toNat * y - -W / U) := by
      rw [he]
      field_simp
      ring
    rw [inner, pow_add, Nat.mul_comm k c, pow_mul, mul_pow, mul_pow (x ^ c)]
    ring

/-- The normalized polynomial in t, x, y extends to t = 0. -/
def Initial (f : ℂ → ℂ → ℂ) (k : ℕ) (α β : ℂ) (ℓ d : ℕ) (p : ℤ) (L u : ℂ) : Prop :=
  ∃ Q : MvPolynomial (Fin 3) ℂ, ∀ x y : ℂ,
    (∀ t : ℂ, t ≠ 0 →
      f (α + t * x) (β + t ^ p * y) = t ^ d * MvPolynomial.eval ![t, x, y] Q) ∧
    MvPolynomial.eval ![0, x, y] Q = model k ℓ d p L u x y

/-- Exact extraction of the leading term for arbitrary orders, including
a pole of V/U at α. -/
theorem initial_form (A U V : ℂ[X]) (k : ℕ) (α β : ℂ)
    (hA : A ≠ 0) (hU : U ≠ 0) (hW : V + C β * U ≠ 0) :
    ∃ L u : ℂ, L ≠ 0 ∧ u ≠ 0 ∧
      Initial (fun x y => A.eval x * (U.eval x * y + V.eval x) ^ k) k α β
        (A.rootMultiplicity α + k * U.rootMultiplicity α)
        (A.rootMultiplicity α + k * (V + C β * U).rootMultiplicity α)
        (((V + C β * U).rootMultiplicity α : ℤ) - U.rootMultiplicity α) L u := by
  let W := V + C β * U
  let a := A.rootMultiplicity α
  let b := U.rootMultiplicity α
  let c := W.rootMultiplicity α
  obtain ⟨A₀, ha, ea⟩ := eval_scaled A hA α
  obtain ⟨U₀, hb, eb⟩ := eval_scaled U hU α
  obtain ⟨W₀, hc, ec⟩ := eval_scaled W hW α
  refine ⟨A₀.eval α * U₀.eval α ^ k, -W₀.eval α / U₀.eval α,
    mul_ne_zero ha (pow_ne_zero _ hb), div_ne_zero (neg_ne_zero.mpr hc) hb, ?_⟩
  let X₀ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0
  let X₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1
  let X₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2
  let R := MvPolynomial.C α + X₀ * X₁
  let Q := X₁ ^ a * aeval R A₀ *
    (X₁ ^ b * aeval R U₀ * X₂ + X₁ ^ c * aeval R W₀) ^ k
  refine ⟨Q, fun x y => ?_⟩
  have eqQ (t : ℂ) : MvPolynomial.eval ![t, x, y] Q =
      x ^ a * A₀.eval (α + t * x) *
      (x ^ b * U₀.eval (α + t * x) * y + x ^ c * W₀.eval (α + t * x)) ^ k := by
    simp only [Q, R, X₀, X₁, X₂, map_mul, map_pow, map_add, eval_outer,
      MvPolynomial.eval_C, MvPolynomial.eval_X]
    rfl
  constructor
  · intro t ht
    have inner : U.eval (α + t * x) * (β + t ^ ((c : ℤ) - b) * y) + V.eval (α + t * x) =
        t ^ c * (x ^ b * U₀.eval (α + t * x) * y + x ^ c * W₀.eval (α + t * x)) := by
      calc
        _ = U.eval (α + t * x) * (t ^ ((c : ℤ) - b) * y) + W.eval (α + t * x) := by
          simp only [W, eval_add, eval_mul, eval_C]
          ring
        _ = (t ^ b * t ^ ((c : ℤ) - b)) * (x ^ b * U₀.eval (α + t * x) * y) +
              t ^ c * (x ^ c * W₀.eval (α + t * x)) := by
          rw [eb, ec]
          unfold b c
          ring
        _ = _ := by rw [shift_pow t ht, mul_add]
    change A.eval (α + t * x) *
      (U.eval (α + t * x) * (β + t ^ ((c : ℤ) - b) * y) + V.eval (α + t * x)) ^ k =
      t ^ (a + k * c) * MvPolynomial.eval ![t, x, y] Q
    rw [inner, eqQ, ea, pow_add, Nat.mul_comm k c, pow_mul, mul_pow (t ^ c)]
    unfold a
    ring
  · rw [eqQ, zero_mul, add_zero]
    exact model_factor k a b c _ _ _ x y hb

/-- The normalized leading limit follows from the polynomial extension. -/
theorem Initial.tendsto {f : ℂ → ℂ → ℂ} {k : ℕ} {α β : ℂ} {ℓ d : ℕ}
    {p : ℤ} {L u : ℂ} (h : Initial f k α β ℓ d p L u) (x y : ℂ) :
    Tendsto (fun t : ℂ => f (α + t * x) (β + t ^ p * y) / t ^ d)
      (𝓝[≠] 0) (𝓝 (model k ℓ d p L u x y)) := by
  obtain ⟨Q, he⟩ := h
  obtain ⟨e, e0⟩ := he x y
  have hvec : Continuous fun t : ℂ => ![t, x, y] := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hc : Continuous fun t : ℂ => MvPolynomial.eval ![t, x, y] Q :=
    Q.continuous_eval.comp hvec
  rw [← e0]
  apply ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [e t ht', mul_div_cancel_left₀ _ (pow_ne_zero _ ht')]

/-- For a nonpower leading coefficient, the shifted model has the two
strictly positive orders and nonzero signed exponent required in §8.1. -/
theorem nonpower_case (A U V : ℂ[X]) (k : ℕ) (hk : 0 < k)
    (h : ¬ ∃ Q : ℂ[X], A * U ^ k = Q ^ k)
    (hV : ∀ β : ℂ, V + C β * U ≠ 0) :
    ∃ (α β : ℂ) (ℓ d : ℕ) (p : ℤ) (L u : ℂ),
      ℓ = (A * U ^ k).rootMultiplicity α ∧ ¬ k ∣ ℓ ∧
      0 < ℓ ∧ 0 < d ∧ p ≠ 0 ∧ (d : ℤ) = ℓ + k * p ∧ L ≠ 0 ∧ u ≠ 0 ∧
      Initial (fun x y => A.eval x * (U.eval x * y + V.eval x) ^ k) k α β ℓ d p L u := by
  have hF : A * U ^ k ≠ 0 := fun he => h ⟨0, by rw [he, zero_pow hk.ne']⟩
  have hA : A ≠ 0 := left_ne_zero_of_mul hF
  have hU : U ≠ 0 := by
    intro he
    apply hF
    rw [he, zero_pow hk.ne', mul_zero]
  obtain ⟨α, hℓ, hdv⟩ := exists_bad_root _ k hk h
  obtain ⟨β, hne⟩ := choose_shift U V hU hV α
  obtain ⟨L, u, hL, hu, hi⟩ := initial_form A U V k α β hA hU (hV β)
  have he := rootMultiplicity_mul (x := α) hF
  rw [order_pow _ hU] at he
  rw [he] at hℓ hdv
  have ha : 0 < A.rootMultiplicity α := by
    by_contra! hn
    have ha := Nat.eq_zero_of_le_zero hn
    exact hdv (by rw [ha, zero_add]; exact dvd_mul_right _ _)
  refine ⟨α, β, _, _, _, L, u, he.symm, hdv, hℓ, Nat.add_pos_left ha _, ?_, ?_, hL, hu, hi⟩
  · exact sub_ne_zero.mpr (by exact_mod_cast hne)
  · push_cast
    ring

/-- The linear-in-y case uses an additional translation by q(α).
Non-affinity ensures that the shifted coefficient is nonzero. -/
theorem linear_case (F q : ℂ[X]) (hF : 0 < F.natDegree)
    (hq : ¬ ∃ a b : ℂ, q = C a * F + C b) :
    ∃ (α β : ℂ) (ℓ d : ℕ) (p : ℤ) (L u : ℂ),
      ℓ = F.rootMultiplicity α ∧ 0 < ℓ ∧ 0 < d ∧ p ≠ 0 ∧
      (d : ℤ) = ℓ + p ∧ L ≠ 0 ∧ u ≠ 0 ∧
      Initial (fun x y => F.eval x * y + q.eval x - q.eval α) 1 α β ℓ d p L u := by
  obtain ⟨α, hr⟩ := IsAlgClosed.exists_root F (natDegree_pos_iff_degree_pos.mp hF).ne'
  have hf : F ≠ 0 := by
    intro he
    simp [he] at hF
  have hℓ := (rootMultiplicity_pos hf).mpr hr
  let V := q - C (q.eval α)
  have hV (β : ℂ) : V + C β * F ≠ 0 := by
    intro he
    apply hq
    refine ⟨-β, q.eval α, ?_⟩
    rw [map_neg]
    unfold V at he
    linear_combination he
  obtain ⟨β, hne⟩ := choose_shift F V hf hV α
  have hd : 0 < (V + C β * F).rootMultiplicity α := by
    apply (rootMultiplicity_pos (hV β)).mpr
    rw [IsRoot.def] at hr ⊢
    simp [V, hr]
  obtain ⟨L, u, hL, hu, hi⟩ := initial_form 1 F V 1 α β one_ne_zero hf (hV β)
  have ho : (1 : ℂ[X]).rootMultiplicity α = 0 := by rw [← C_1, rootMultiplicity_C]
  rw [ho, one_mul, one_mul, zero_add, zero_add] at hi
  refine ⟨α, β, _, _, ((V + C β * F).rootMultiplicity α : ℤ) - F.rootMultiplicity α, L, u, rfl, hℓ, hd, ?_, ?_, hL, hu, ?_⟩
  · exact sub_ne_zero.mpr (by exact_mod_cast hne)
  · omega
  · simpa only [V, eval_one, one_mul, pow_one, eval_sub, eval_C,
      ← add_sub_assoc] using hi

/-- Cancellation of kth powers in the univariate polynomial ring over ℂ.
This also supplies the normality argument in case (I). -/
theorem cancel_power (A U R : ℂ[X]) (k : ℕ) (hk : 0 < k)
    (hU : U ≠ 0) (he : A * U ^ k = R ^ k) : ∃ B : ℂ[X], A = B ^ k := by
  by_contra hn
  obtain ⟨α, _, hdv⟩ := exists_bad_root A k hk hn
  have hA : A ≠ 0 := fun ha => hn ⟨0, by rw [ha, zero_pow hk.ne']⟩
  have hF := mul_ne_zero hA (pow_ne_zero k hU)
  have hR : R ≠ 0 := fun hr => hF (by rw [he, hr, zero_pow hk.ne'])
  have ho := rootMultiplicity_mul (x := α) hF
  rw [he, order_pow _ hR, order_pow _ hU] at ho
  apply hdv
  apply (Nat.dvd_add_left (dvd_mul_right k (U.rootMultiplicity α))).mp
  rw [← ho]
  exact dvd_mul_right _ _

/-- Case (I) before changing the vertical variable by Q. -/
noncomputable def row (A U V Q : ℂ[X]) (z : ℂ) (k : ℕ) :
    MvPolynomial (Fin 2) ℂ :=
  let x := MvPolynomial.X (0 : Fin 2)
  let y := MvPolynomial.X (1 : Fin 2)
  MvPolynomial.C z + aeval x A * (aeval x U * aeval y Q + aeval x V) ^ k

theorem row_eval (A U V Q : ℂ[X]) (z : ℂ) (k : ℕ) (x y : ℂ) :
    MvPolynomial.eval ![x, y] (row A U V Q z k) =
    z + A.eval x * (U.eval x * Q.eval y + V.eval x) ^ k := by
  simp only [row, map_add, map_mul, map_pow, MvPolynomial.eval_C, eval_outer,
    MvPolynomial.eval_X]
  rfl

private theorem row_nonpower (A U V Q : ℂ[X]) (z : ℂ) (k : ℕ) (hk : 1 < k)
    (hU : U ≠ 0)
    (hi : ¬ ∃ (G : MvPolynomial (Fin 2) ℂ) (P : ℂ[X]),
      1 < P.natDegree ∧ row A U V Q z k = aeval G P) :
    ¬ ∃ R : ℂ[X], A * U ^ k = R ^ k := by
  rintro ⟨R, he⟩
  obtain ⟨B, hB⟩ := cancel_power A U R k (by omega) hU he
  let x : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0
  let y : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1
  let G := aeval x B * (aeval x U * aeval y Q + aeval x V)
  apply hi
  refine ⟨G, C z + X ^ k, by rwa [natDegree_C_add, natDegree_X_pow], ?_⟩
  rw [hB, map_add, aeval_C, aeval_X_pow]
  simp only [G, row, x, y, map_pow, mul_pow, ← MvPolynomial.C_eq_algebraMap]

/-- From the complex indecomposable and nonspecial hypotheses directly,
produce the regular family of §8.1 in the coordinate T = Q(y). The constant
removed from the output may differ from z when k is one. -/
theorem form_I (A U V Q : ℂ[X]) (z : ℂ) (k : ℕ) (hk : 0 < k)
    (hi : ¬ ∃ (G : MvPolynomial (Fin 2) ℂ) (P : ℂ[X]),
      1 < P.natDegree ∧ row A U V Q z k = aeval G P)
    (ha : ¬ ∃ P R S : ℂ[X], ∀ x y : ℂ,
      MvPolynomial.eval ![x, y] (row A U V Q z k) = P.eval (R.eval x + S.eval y))
    (hm : ¬ ∃ P R S : ℂ[X], ∀ x y : ℂ,
      MvPolynomial.eval ![x, y] (row A U V Q z k) = P.eval (R.eval x * S.eval y)) :
    ∃ (z' α β : ℂ) (ℓ d : ℕ) (p : ℤ) (L u : ℂ),
      0 < ℓ ∧ 0 < d ∧ p ≠ 0 ∧ (d : ℤ) = ℓ + k * p ∧ L ≠ 0 ∧ u ≠ 0 ∧
      Initial (fun x y => z + A.eval x * (U.eval x * y + V.eval x) ^ k - z')
        k α β ℓ d p L u := by
  rcases eq_or_lt_of_le (show 1 ≤ k from hk) with hk | hk
  · subst k
    let F := A * U
    let q := A * V
    have hrow (x y : ℂ) : MvPolynomial.eval ![x, y] (row A U V Q z 1) =
        z + F.eval x * Q.eval y + q.eval x := by
      rw [row_eval, pow_one]
      simp only [F, q, eval_mul]
      ring
    have hF : 0 < F.natDegree := by
      by_contra! hn
      obtain ⟨w, hw⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
      apply ha
      refine ⟨C z + X, q, C w * Q, fun x y => ?_⟩
      rw [hrow, ← hw]
      simp only [eval_C, eval_add, eval_X, eval_mul]
      ring
    have hq : ¬ ∃ a b : ℂ, q = C a * F + C b := by
      rintro ⟨a, b, he⟩
      apply hm
      refine ⟨C (z + b) + X, F, Q + C a, fun x y => ?_⟩
      rw [hrow, he]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      ring
    obtain ⟨α, β, ℓ, d, p, L, u, _, hℓ, hd, hp, he, hL, hu, hlim⟩ := linear_case F q hF hq
    refine ⟨z + q.eval α, α, β, ℓ, d, p, L, u, hℓ, hd, hp, by simpa using he, hL, hu, ?_⟩
    convert hlim using 1
    funext x y
    simp only [F, q, eval_mul, pow_one]
    ring
  · have hU : U ≠ 0 := by
      intro hu
      apply ha
      refine ⟨C z + X, A * V ^ k, 0, fun x y => ?_⟩
      simp [row_eval, hu]
    have hV (β : ℂ) : V + C β * U ≠ 0 := by
      intro he
      apply hm
      refine ⟨C z + X, A * U ^ k, (Q - C β) ^ k, fun x y => ?_⟩
      rw [row_eval, eq_neg_of_add_eq_zero_left he]
      simp only [eval_add, eval_mul, eval_neg, eval_pow, eval_sub, eval_C, eval_X]
      rw [show U.eval x * Q.eval y + -(β * U.eval x) =
        U.eval x * (Q.eval y - β) by ring, mul_pow, mul_assoc]
    obtain ⟨α, β, ℓ, d, p, L, u, _, _, hℓ, hd, hp, he, hL, hu, hlim⟩ :=
      nonpower_case A U V k (by omega) (row_nonpower A U V Q z k hk hU hi) hV
    refine ⟨z, α, β, ℓ, d, p, L, u, hℓ, hd, hp, he, hL, hu, ?_⟩
    simpa only [add_sub_cancel_left] using hlim

end ER.BinomialLimit
