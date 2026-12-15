import ER.Separated

/-!
# Mixed irreducible factors of the reduced derivative quotient

A mixed polynomial here means that both formal partial derivatives are nonzero.
If neither reduced factor had a mixed irreducible factor, both would split
as products of univariate polynomials, giving a separated quotient.

There is a further consequence of equality of the two mixed partials. If an
irreducible mixed factor divides exactly one of the reduced polynomials, it
cannot divide their removed common factor. Thus it defines a critical curve
of one partial on which the other is generically nonzero.
-/

namespace ER.Separated

open MvPolynomial (pderiv)

variable {K : Type} [Field K] {F G R W P : Biv K}

/-- Dependence on both variables, expressed by nonzero formal partials. -/
def Mixed (P : Biv K) : Prop := pderiv 0 P ≠ 0 ∧ pderiv 1 P ≠ 0

/-- A mixed prime divisor of a polynomial. -/
def HasMixed (F : Biv K) : Prop :=
  ∃ P : Biv K, Irreducible P ∧ Mixed P ∧ P ∣ F

variable [CharZero K]

theorem mixed_iff (P : Biv K) :
    Mixed P ↔ P.degreeOf 0 ≠ 0 ∧ P.degreeOf 1 ≠ 0 := by
  have eq (i : Fin 2) : pderiv i P = 0 ↔ P.degreeOf i = 0 := by
    refine ⟨degree_zero_of_pderiv_zero i, ?_⟩
    intro hz
    apply MvPolynomial.pderiv_eq_zero_of_notMem_vars
    exact fun h => MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp h hz
  exact and_congr (not_congr (eq 0)) (not_congr (eq 1))

private theorem y_only (he : pderiv 0 P = 0) : ∃ Q : Polynomial K, P = yp Q := by
  have hz : Polynomial.derivative (row P) = 0 := by rw [← row_dx, he, map_zero]
  refine ⟨(row P).coeff 0, row_injective ?_⟩
  rw [row_yp]
  exact Polynomial.eq_C_of_derivative_eq_zero hz

private theorem pure_product (he : ¬ Mixed P) :
    ∃ A B : Polynomial K, P = xp A * yp B := by
  by_cases hx : pderiv 0 P = 0
  · obtain ⟨Q,hQ⟩ := y_only hx
    exact ⟨1,Q, by rw [map_one, one_mul, hQ]⟩
  · have hy : pderiv 1 P = 0 := by by_contra hn; exact he ⟨hx,hn⟩
    have hz : pderiv 0 (flip P) = 0 := by rw [flip_Xderiv, hy, map_zero]
    obtain ⟨Q,hQ⟩ := y_only hz
    have eq := congrArg flip hQ
    rw [flip_flip, flip_yp] at eq
    exact ⟨Q,1, by rw [map_one, mul_one, eq]⟩

/-- Factor the polynomial using only the distinction between pure and
mixed primes, without a splitting-field hypothesis. -/
theorem product_of_no_mixed (h : ¬ HasMixed F) :
    ∃ A B : Polynomial K, F = xp A * yp B := by
  induction F using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact ⟨0,0, by simp⟩
  | h₂ f hf =>
    obtain ⟨q, hq⟩ := (hf.dvd : f ∣ 1)
    have hn : q ≠ 0 := by intro hz; simp [hz] at hq
    have hd := congrArg MvPolynomial.totalDegree hq
    rw [MvPolynomial.totalDegree_one, MvPolynomial.totalDegree_mul_of_isDomain hf.ne_zero hn] at hd
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (by omega : f.totalDegree = 0)
    exact ⟨Polynomial.C (f.coeff 0), 1, by rw [xp_C, map_one, mul_one]; exact hc⟩
  | h₃ f p _ hp ih =>
    have hnp : ¬ Mixed p := fun hm => h ⟨p, hp.irreducible, hm, dvd_mul_right _ _⟩
    have hnf : ¬ HasMixed f := by
      rintro ⟨q,hq,hm,hd⟩
      exact h ⟨q,hq,hm,hd.trans (dvd_mul_left _ _)⟩
    obtain ⟨A,B,he⟩ := pure_product hnp
    obtain ⟨C,D,he'⟩ := ih hnf
    refine ⟨A*C, B*D, ?_⟩
    rw [map_mul, map_mul, he, he']
    ring

/-- For any cancellation of a common factor, at least one remaining factor
has an irreducible mixed divisor. In particular this applies to a gcd. -/
theorem mixed_after_cancel (hn : ¬ SpecialOver F)
    (hx : pderiv 0 F = G * R) (hy : pderiv 1 F = G * W) :
    HasMixed R ∨ HasMixed W := by
  by_contra! he
  obtain ⟨A,B,hr⟩ := product_of_no_mixed he.1
  obtain ⟨C,D,hw⟩ := product_of_no_mixed he.2
  have hne := partial_ne hn 1
  rw [hy, hw] at hne
  have hc : C ≠ 0 := by intro hz; simp [hz] at hne
  have hd : D ≠ 0 := by intro hz; simp [hz] at hne
  apply nonseparated hn
  refine ⟨A,B,C,D,hc,hd,fun x y => ?_⟩
  rw [hx, hy, hr, hw]
  simp only [map_mul, eval_xp, eval_yp]
  ring

/-- Existence of the reduced pair, without choosing a normalization of
the multivariate gcd. -/
theorem reduced_mixed (hn : ¬ SpecialOver F) :
    ∃ G R W : Biv K, G ≠ 0 ∧ pderiv 0 F = G * R ∧ pderiv 1 F = G * W ∧
      IsRelPrime R W ∧ (HasMixed R ∨ HasMixed W) := by
  let := UniqueFactorizationMonoid.toGCDMonoid (Biv K)
  obtain ⟨A,B,hx,hy,hcop⟩ := extract_gcd (pderiv 0 F) (pderiv 1 F)
  refine ⟨_,A,B,?_,hx,hy,?_,mixed_after_cancel hn hx hy⟩
  · intro hz
    rw [hz, zero_mul] at hx
    exact partial_ne hn 0 hx
  · intro d h₁ h₂
    exact isUnit_of_dvd_one ((dvd_gcd h₁ h₂).trans hcop.dvd)

end ER.Separated

namespace ER.Separated

open MvPolynomial (pderiv)

variable {K : Type} [Field K] [CharZero K] {F G R W P : Biv K}

omit [CharZero K] in
private theorem not_dvd_partial {i : Fin 2} (hi : pderiv i P ≠ 0) :
    ¬ P ∣ pderiv i P := by
  rintro ⟨Q,hQ⟩
  have hh := hi
  rw [hQ] at hh
  have hd := pderiv_degree_lt i hi
  rw [hQ, MvPolynomial.degreeOf_mul_eq (left_ne_zero_of_mul hh) (right_ne_zero_of_mul hh)] at hd
  omega

private theorem not_dvd_nat (hp : Irreducible P) (n : ℕ) :
    ¬ P ∣ ((n+1 : ℕ) : Biv K) := by
  have hu : IsUnit ((n+1 : ℕ) : K) := isUnit_iff_ne_zero.mpr (by exact_mod_cast n.succ_ne_zero)
  have hv : IsUnit ((n+1 : ℕ) : Biv K) := by
    simpa only [map_natCast] using hu.map (MvPolynomial.C : K →+* Biv K)
  exact fun hd => hp.not_isUnit (isUnit_of_dvd_one (hd.trans hv.dvd))

/-- If the differentiated products agree, a factor of R absent from W
cannot also occur in their common factor G unless its i-partial vanishes.
We cancel all but one copy of the common power before reducing modulo P. -/
theorem no_extra_common {i j : Fin 2}
    (hc : pderiv i (G * W) = pderiv j (G * R)) (hg : G ≠ 0)
    (hp : Irreducible P) (hi : pderiv i P ≠ 0)
    (hr : P ∣ R) (hw : ¬ P ∣ W) : ¬ P ∣ G := by
  intro hd
  obtain ⟨n,A,ha,hg'⟩ := WfDvdMonoid.max_power_factor hg hp
  cases n with
  | zero =>
    rw [hg', pow_zero, one_mul] at hd
    exact ha hd
  | succ n =>
    rw [hg', mul_assoc, mul_assoc, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul (g := A * R),
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow, Nat.add_sub_cancel, pow_succ] at hc
    have he :
        ((n+1 : ℕ) : Biv K) * pderiv i P * (A * W) + P * pderiv i (A * W) =
        ((n+1 : ℕ) : Biv K) * pderiv j P * (A * R) + P * pderiv j (A * R) := by
      apply mul_left_cancel₀ (pow_ne_zero n hp.ne_zero)
      linear_combination hc
    have hm : P ∣ ((n+1 : ℕ) : Biv K) * pderiv i P * (A * W) := by
      rw [← add_sub_cancel_right (((n+1 : ℕ) : Biv K) * pderiv i P * (A * W)) (P * pderiv i (A*W)), he]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hr _) _)
        (dvd_mul_right _ _)) (dvd_mul_right _ _)
    rcases hp.prime.dvd_or_dvd hm with h₁ | h₂
    · exact (hp.prime.dvd_or_dvd h₁).elim (not_dvd_nat hp n) (not_dvd_partial hi)
    · exact (hp.prime.dvd_or_dvd h₂).elim ha hw

theorem exclusive_left (hg : G ≠ 0) (hx : pderiv 0 F = G * R)
    (hy : pderiv 1 F = G * W) (hcop : IsRelPrime R W)
    (hp : Irreducible P) (hm : Mixed P) (hd : P ∣ R) :
    P ∣ pderiv 0 F ∧ ¬ P ∣ pderiv 1 F := by
  have hc := pderiv_commute F
  rw [hx,hy] at hc
  have hw : ¬ P ∣ W := fun h => hp.not_isUnit (hcop hd h)
  have hn := no_extra_common hc hg hp hm.1 hd hw
  rw [hx,hy]
  exact ⟨dvd_mul_of_dvd_right hd _, fun h => (hp.prime.dvd_or_dvd h).elim hn hw⟩

theorem exclusive_right (hg : G ≠ 0) (hx : pderiv 0 F = G * R)
    (hy : pderiv 1 F = G * W) (hcop : IsRelPrime R W)
    (hp : Irreducible P) (hm : Mixed P) (hd : P ∣ W) :
    P ∣ pderiv 1 F ∧ ¬ P ∣ pderiv 0 F := by
  have hc := pderiv_commute F
  rw [hx,hy] at hc
  have hr : ¬ P ∣ R := fun h => hp.not_isUnit (hcop h hd)
  have hn := no_extra_common hc.symm hg hp hm.2 hd hr
  rw [hx,hy]
  exact ⟨dvd_mul_of_dvd_right hd _, fun h => (hp.prime.dvd_or_dvd h).elim hn hr⟩

/-- A nonspecial polynomial has a mixed irreducible critical curve in at
least one direction, with the opposite derivative nonzero generically. -/
theorem mixed_critical (hn : ¬ SpecialOver F) :
    ∃ P : Biv K, Irreducible P ∧ Mixed P ∧
      ((P ∣ pderiv 0 F ∧ ¬ P ∣ pderiv 1 F) ∨ (P ∣ pderiv 1 F ∧ ¬ P ∣ pderiv 0 F)) := by
  obtain ⟨G,R,W,hg,hx,hy,hcop,h⟩ := reduced_mixed hn
  rcases h with ⟨P,hp,hm,hd⟩ | ⟨P,hp,hm,hd⟩
  · exact ⟨P,hp,hm,Or.inl (exclusive_left hg hx hy hcop hp hm hd)⟩
  · exact ⟨P,hp,hm,Or.inr (exclusive_right hg hx hy hcop hp hm hd)⟩

end ER.Separated
