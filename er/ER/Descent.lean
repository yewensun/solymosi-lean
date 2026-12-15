import ER.Outer

/-!
# Descent of polynomial decompositions and exceptional forms

A polynomial in two real variables may be viewed over the complex numbers.
The degree comparison below shows that a nontrivial outer decomposition over
the complex numbers descends to one of the same outer degree over the reals.
-/

namespace ER

open Polynomial

abbrev CPoly := MvPolynomial (Fin 2) ℂ

noncomputable def complexify (F : Poly) : CPoly := MvPolynomial.map Complex.ofRealHom F

def ComplexIndecomp (H : CPoly) : Prop :=
  ¬ ∃ (G : CPoly) (P : Polynomial ℂ), 1 < P.natDegree ∧ H = aeval G P

def ComplexSpecial (H : CPoly) : Prop :=
  (∃ P U V : Polynomial ℂ, ∀ x y : ℂ,
    MvPolynomial.eval ![x,y] H = P.eval (U.eval x + V.eval y)) ∨
  (∃ P U V : Polynomial ℂ, ∀ x y : ℂ,
    MvPolynomial.eval ![x,y] H = P.eval (U.eval x * V.eval y))

namespace Descent

local notation "MC" => (MvPolynomial.C : ℂ →+* CPoly)
local notation "cj" => (starRingEnd ℂ)
local notation "bar" => (MvPolynomial.map (starRingEnd ℂ) : CPoly →+* CPoly)

private theorem degree_prod {s : Finset CPoly} {f : CPoly → CPoly}
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).totalDegree = ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, MvPolynomial.totalDegree_mul_of_isDomain
      (hf i (by simp)) (Finset.prod_ne_zero_iff.mpr hs), ih hs]

/-- Among the n linear factors at most one can drop below the degree of Y.
If the product has degree at most (n-1) deg Y, that factor is constant. -/
theorem affine_of_power_gap {n : ℕ} (hn : 0 < n) (H Y : CPoly)
    (hY : 0 < Y.totalDegree)
    (hgap : (H ^ n - Y ^ n).totalDegree ≤ (n - 1) * Y.totalDegree) :
    ∃ z c : ℂ, H = MC z * Y + MC c := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n :=
    ⟨_, Complex.isPrimitiveRoot_exp n hn.ne'⟩
  have hp : IsPrimitiveRoot (MC ζ) n :=
    hζ.map_of_injective (MvPolynomial.C_injective (Fin 2) ℂ)
  let s := nthRootsFinset n (1 : CPoly)
  let f := fun a : CPoly => H - a * Y
  have hs : s.card = n := hp.card_nthRootsFinset
  have hf : (∏ a ∈ s, f a).totalDegree ≤ (n - 1) * Y.totalDegree := by
    rw [hp.pow_sub_pow_eq_prod_sub_mul H Y hn] at hgap
    exact hgap
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s (fun a => (f a).totalDegree)
    (Finset.card_pos.mp (by omega))
  have hzero : (f a).totalDegree = 0 := by
    by_contra h
    have hnz : ∀ x ∈ s, f x ≠ 0 := by
      intro x hx he
      have hh := hmin x hx
      rw [he, MvPolynomial.totalDegree_zero] at hh
      omega
    have hy : Y ≠ 0 := by intro he; simp [he] at hY
    have hcost : ∀ x ∈ s.erase a, Y.totalDegree ≤ (f x).totalDegree := by
      intro x hx
      obtain ⟨hne, hx'⟩ := Finset.mem_erase.mp hx
      have hd := MvPolynomial.totalDegree_sub (f a) (f x)
      have hsub : f a - f x = (x - a) * Y := by unfold f; ring
      rw [hsub, MvPolynomial.totalDegree_mul_of_isDomain (sub_ne_zero.mpr hne) hy,
        max_eq_right (hmin x hx')] at hd
      omega
    have hsum := Finset.sum_le_sum hcost
    rw [Finset.sum_const, Finset.card_erase_of_mem ha, hs, smul_eq_mul] at hsum
    rw [degree_prod hnz, ← Finset.sum_erase_add _ _ ha] at hf
    omega
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hzero
  obtain ⟨i, _, hi⟩ := hp.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hn 1).mp ha)
  refine ⟨ζ ^ i, (f a).coeff 0, ?_⟩
  rw [map_pow, hi, ← hc]
  unfold f
  ring

private theorem degree_nonzero {G : CPoly} (h : 0 < G.totalDegree) : G ≠ 0 := by
  intro hz
  simp [hz] at h

private theorem degree_outer (G : CPoly) (hG : 0 < G.totalDegree)
    (P : Polynomial ℂ) (hP : 0 < P.natDegree) :
    (aeval G P).totalDegree = G.totalDegree * P.natDegree := by
  have hg := degree_nonzero hG
  refine Polynomial.degree_pos_induction_on
    (P := fun Q => (aeval G Q).totalDegree = G.totalDegree * Q.natDegree)
    P (natDegree_pos_iff_degree_pos.mp hP) ?_ ?_ ?_
  · intro a ha
    rw [map_mul, aeval_C, ← MvPolynomial.C_eq_algebraMap, aeval_X,
      MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr ha) hg,
      MvPolynomial.totalDegree_C, natDegree_C_mul_X a ha, zero_add, mul_one]
  · intro Q hQ ih
    have hq := natDegree_pos_iff_degree_pos.mpr hQ
    have hq0 : Q ≠ 0 := by intro e; simp [e] at hq
    have hpos : 0 < (aeval G Q).totalDegree := ih.symm ▸ Nat.mul_pos hG hq
    rw [map_mul, aeval_X,
      MvPolynomial.totalDegree_mul_of_isDomain (degree_nonzero hpos) hg,
      ih, natDegree_mul_X hq0, Nat.mul_succ]
  · intro Q a hQ ih
    have hpos : 0 < (aeval G Q).totalDegree := by
      rw [ih]
      exact Nat.mul_pos hG (natDegree_pos_iff_degree_pos.mpr hQ)
    rw [map_add, aeval_C, ← MvPolynomial.C_eq_algebraMap, natDegree_add_C,
      MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by
        rw [MvPolynomial.totalDegree_C]; exact hpos), ih]

private theorem degree_tail {G : CPoly} (hG : 0 < G.totalDegree) (P : Polynomial ℂ) :
    (aeval G P.eraseLead).totalDegree ≤ (P.natDegree - 1) * G.totalDegree := by
  by_cases h : 0 < P.eraseLead.natDegree
  · rw [degree_outer G hG _ h, mul_comm]
    apply Nat.mul_le_mul_right
    rcases P.eraseLead_natDegree_lt_or_eraseLead_eq_zero with hl | hl
    · omega
    · simp [hl] at h
  · obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (show P.eraseLead.natDegree = 0 by omega)
    rw [← hc, aeval_C, ← MvPolynomial.C_eq_algebraMap, MvPolynomial.totalDegree_C]
    exact Nat.zero_le _

private theorem conj_real (F : Poly) : bar (complexify F) = complexify F := by
  unfold complexify
  rw [MvPolynomial.map_map]
  have h : (cj).comp Complex.ofRealHom = Complex.ofRealHom :=
    RingHom.ext fun x => Complex.conj_ofReal x
  rw [h]

private theorem conj_conj (H : CPoly) : bar (bar H) = H := by
  ext d
  simp [MvPolynomial.coeff_map]

private theorem degree_bar (H : CPoly) : (bar H).totalDegree = H.totalDegree := by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective H (cj).injective]

private theorem real_coeff {z : ℂ} (h : cj z = z) : Complex.ofRealHom z.re = z := by
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp h
  simp [hr]

private theorem fixed_inner {H : CPoly} (h : bar H = H) :
    ∃ J : Poly, complexify J = H := by
  classical
  refine ⟨∑ d ∈ H.support, MvPolynomial.monomial d (H.coeff d).re, ?_⟩
  unfold complexify
  rw [map_sum]
  refine Eq.trans ?_ H.as_sum.symm
  apply Finset.sum_congr rfl
  intro d _
  rw [MvPolynomial.map_monomial, real_coeff]
  simpa only [MvPolynomial.coeff_map] using congrArg (fun p : CPoly => p.coeff d) h

private theorem fixed_outer {P : Polynomial ℂ} (h : P.map cj = P) :
    ∃ Q : Polynomial ℝ, Q.map Complex.ofRealHom = P := by
  refine ⟨∑ d ∈ P.support, monomial d (P.coeff d).re, ?_⟩
  rw [Polynomial.map_sum]
  refine Eq.trans ?_ P.as_sum_support.symm
  apply Finset.sum_congr rfl
  intro d _
  rw [Polynomial.map_monomial, real_coeff]
  simpa only [coeff_map] using congrArg (fun p : Polynomial ℂ => p.coeff d) h

private theorem eval_inj {G : CPoly} (hG : 0 < G.totalDegree) :
    Function.Injective (aeval G : Polynomial ℂ →ₐ[ℂ] CPoly) := by
  intro P Q h
  have hzero : aeval G (P - Q) = 0 := by rw [map_sub, h, sub_self]
  by_cases hdeg : 0 < (P - Q).natDegree
  · have hh := degree_outer G hG (P - Q) hdeg
    rw [hzero, MvPolynomial.totalDegree_zero] at hh
    exact (Nat.mul_pos hG hdeg).ne hh |>.elim
  · obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (show (P - Q).natDegree = 0 by omega)
    rw [← hc, aeval_C, ← MvPolynomial.C_eq_algebraMap] at hzero
    have hh : c = 0 := (MvPolynomial.C_injective (Fin 2) ℂ) (hzero.trans (map_zero _).symm)
    exact sub_eq_zero.mp (hc.symm.trans (by rw [hh, map_zero]))

private theorem map_outer {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (G : MvPolynomial (Fin 2) K) (P : Polynomial K) :
    MvPolynomial.map f (aeval G P) =
      aeval (MvPolynomial.map f G) (P.map f) := by
  apply Polynomial.map_aeval_eq_aeval_map
  ext x
  simp

private theorem real_affine {G : CPoly} {ρ z c : ℂ} (hρ : ρ ≠ 0)
    (h : bar (MC ρ * G) = MC z * (MC ρ * G) + MC c) :
    ∃ a b : ℂ, a ≠ 0 ∧ bar (MC a * G + MC b) = MC a * G + MC b := by
  let Y := MC ρ * G
  by_cases hz : 1 + z = 0
  · refine ⟨Complex.I * (1 - z) * ρ, -(Complex.I * c),
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero ?_) hρ, ?_⟩
    · intro he
      have : (2 : ℂ) = 0 := by linear_combination hz + he
      norm_num at this
    · have hj : MC (Complex.I * (1 - z) * ρ) * G + MC (-(Complex.I * c)) =
          MC Complex.I * (Y - bar Y) := by
        unfold Y
        rw [h]
        simp only [map_mul, map_sub, map_one, map_neg]
        ring
      rw [hj, map_mul, map_sub, conj_conj, MvPolynomial.map_C, Complex.conj_I, map_neg]
      ring
  · refine ⟨(1 + z) * ρ, c, mul_ne_zero hz hρ, ?_⟩
    have hj : MC ((1 + z) * ρ) * G + MC c = Y + bar Y := by
      unfold Y
      rw [h]
      simp only [map_mul, map_add, map_one]
      ring
    rw [hj, map_add, conj_conj, add_comm]

private theorem find_affine {F : Poly} {G : CPoly} {P : Polynomial ℂ}
    (hG : 0 < G.totalDegree) (hP : 0 < P.natDegree) (he : complexify F = aeval G P) :
    ∃ a b : ℂ, a ≠ 0 ∧ bar (MC a * G + MC b) = MC a * G + MC b := by
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq P.leadingCoeff hP
  have hρ0 : ρ ≠ 0 := by
    intro hz
    rw [hz, zero_pow hP.ne'] at hρ
    have hp0 : P ≠ 0 := by intro h; simp [h] at hP
    exact (leadingCoeff_ne_zero.mpr hp0) hρ.symm
  let Y := MC ρ * G
  have hd : Y.totalDegree = G.totalDegree := by
    unfold Y
    rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr hρ0)
      (degree_nonzero hG), MvPolynomial.totalDegree_C, zero_add]
  have hs : complexify F = aeval G P.eraseLead + Y ^ P.natDegree := by
    have h := congrArg (aeval G) P.eraseLead_add_C_mul_X_pow
    rw [map_add, map_mul, map_pow, aeval_C, ← MvPolynomial.C_eq_algebraMap,
      aeval_X] at h
    unfold Y
    rw [mul_pow, ← map_pow, hρ, he, h]
  have hc := congrArg bar hs
  rw [conj_real, map_add, map_pow] at hc
  have hdif : (bar Y) ^ P.natDegree - Y ^ P.natDegree =
      aeval G P.eraseLead - bar (aeval G P.eraseLead) := by
    linear_combination hs - hc
  have hgap : ((bar Y) ^ P.natDegree - Y ^ P.natDegree).totalDegree ≤
      (P.natDegree - 1) * Y.totalDegree := by
    rw [hdif, hd]
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (degree_tail hG P) (by rw [degree_bar]; exact degree_tail hG P))
  obtain ⟨z, c, hz⟩ := affine_of_power_gap hP (bar Y) Y (hd.symm ▸ hG) hgap
  exact real_affine hρ0 hz

/-- A nonconstant inner polynomial can be replaced by a real affine change of
it without changing the degree of the univariate outer polynomial. -/
theorem decompose_affine {F : Poly} {G : CPoly} {P : Polynomial ℂ}
    (hG : 0 < G.totalDegree) (hP : 0 < P.natDegree) (he : complexify F = aeval G P) :
    ∃ (J : Poly) (Q : Polynomial ℝ), Q.natDegree = P.natDegree ∧ F = aeval J Q ∧
      ∃ a b : ℂ, a ≠ 0 ∧ complexify J = MC a * G + MC b := by
  obtain ⟨a, b, ha, hfix⟩ := find_affine hG hP he
  let H := MC a * G + MC b
  obtain ⟨J, hJ⟩ := fixed_inner hfix
  have hH : 0 < H.totalDegree := by
    have ham : 0 < (MC a * G).totalDegree := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr ha)
        (degree_nonzero hG), MvPolynomial.totalDegree_C, zero_add]
      exact hG
    unfold H
    rwa [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by
      rw [MvPolynomial.totalDegree_C]; exact ham)]
  let L := C a⁻¹ * X + C (-(a⁻¹ * b))
  have hL : aeval H L = G := by
    have hmul : MC a⁻¹ * MC a = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    unfold L H
    rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, ← MvPolynomial.C_eq_algebraMap,
      map_neg, map_mul, mul_add, ← mul_assoc, hmul, one_mul, add_neg_cancel_right]
  have hdeg : L.natDegree = 1 := by
    unfold L
    rw [natDegree_add_C, natDegree_C_mul_X _ (inv_ne_zero ha)]
  have hcomp : complexify F = aeval H (P.comp L) := by rw [aeval_comp, hL, he]
  have hQreal : (P.comp L).map cj = P.comp L := by
    apply eval_inj hH
    have hh := congrArg bar hcomp
    have hfix' : bar H = H := hfix
    rw [conj_real, map_outer, hfix', hcomp] at hh
    exact hh.symm
  obtain ⟨Q, hQ⟩ := fixed_outer hQreal
  refine ⟨J, Q, ?_, ?_, a, b, ha, hJ⟩
  · rw [← natDegree_map_eq_of_injective (f := Complex.ofRealHom)
      Complex.ofReal_injective Q, hQ, natDegree_comp, hdeg, mul_one]
  · apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [map_outer, hQ]
    change complexify F = aeval (complexify J) (P.comp L)
    rw [hJ]
    exact hcomp

theorem decompose {F : Poly} {G : CPoly} {P : Polynomial ℂ}
    (hG : 0 < G.totalDegree) (hP : 0 < P.natDegree) (he : complexify F = aeval G P) :
    ∃ (J : Poly) (Q : Polynomial ℝ), Q.natDegree = P.natDegree ∧ F = aeval J Q := by
  obtain ⟨J, Q, hQ, h, _⟩ := decompose_affine hG hP he
  exact ⟨J, Q, hQ, h⟩

end Descent

theorem totalDegree_complexify (F : Poly) : (complexify F).totalDegree = F.totalDegree := by
  unfold complexify MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective F (f := Complex.ofRealHom)
    Complex.ofReal_injective]

theorem eval_complexify (F : Poly) (x y : ℝ) :
    MvPolynomial.eval ![(x : ℂ), (y : ℂ)] (complexify F) =
      (MvPolynomial.eval ![x, y] F : ℂ) := by
  have hv : (Complex.ofRealHom ∘ ![x, y]) = ![(x : ℂ), (y : ℂ)] := by
    funext i
    fin_cases i <;> rfl
  unfold complexify
  rw [← hv, ← MvPolynomial.map_eval]
  rfl

namespace Descent

private theorem positive_inner {F : Poly} {G : CPoly} {P : Polynomial ℂ}
    (hF : 0 < F.totalDegree) (he : complexify F = aeval G P) :
    0 < G.totalDegree := by
  by_contra! h
  have hg := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  rw [← totalDegree_complexify, he, hg, MvPolynomial.C_eq_algebraMap,
    aeval_algebraMap_apply, ← MvPolynomial.C_eq_algebraMap,
    MvPolynomial.totalDegree_C] at hF
  exact (lt_irrefl _ hF)

private theorem positive_outer {F : Poly} {G : CPoly} {P : Polynomial ℂ}
    (hF : 0 < F.totalDegree) (he : complexify F = aeval G P) :
    0 < P.natDegree := by
  by_contra! h
  obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  rw [← totalDegree_complexify, he, ← hc, aeval_C, ← MvPolynomial.C_eq_algebraMap,
    MvPolynomial.totalDegree_C] at hF
  exact (lt_irrefl _ hF)

end Descent

/-- Indecomposability is preserved by passing from the reals to the complex numbers. -/
theorem Indecomp.complexify {F : Poly} (hi : Indecomp F) : ComplexIndecomp (ER.complexify F) := by
  rintro ⟨G, P, hP, he⟩
  have hF : 0 < F.totalDegree := by
    by_contra! h
    have hf := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    apply hi
    refine ⟨0, X ^ 2 + C (F.coeff 0), by rw [natDegree_add_C, natDegree_X_pow]; norm_num, ?_⟩
    rw [map_add, map_pow, aeval_X, aeval_C, ← MvPolynomial.C_eq_algebraMap,
      zero_pow (by norm_num : 2 ≠ 0), zero_add]
    exact hf
  obtain ⟨J, Q, hQ, h⟩ := Descent.decompose (Descent.positive_inner hF he)
    (by omega : 0 < P.natDegree) he
  exact hi ⟨J, Q, by omega, h⟩

namespace Descent

private theorem eval_outer {K : Type*} [Field K]
    (G : MvPolynomial (Fin 2) K) (P : Polynomial K) (v : Fin 2 → K) :
    MvPolynomial.eval v (aeval G P) = P.eval (MvPolynomial.eval v G) := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

private theorem compose_special (G : Poly) (P : Polynomial ℝ) (hg : Special G) :
    Special (aeval G P) := by
  rcases hg with ⟨Q, U, V, h⟩ | ⟨Q, U, V, h⟩
  · exact Or.inl ⟨P.comp Q, U, V, fun x y => by rw [eval_outer, h, eval_comp]⟩
  · exact Or.inr ⟨P.comp Q, U, V, fun x y => by rw [eval_outer, h, eval_comp]⟩

private noncomputable def val (F : Poly) (x y : ℝ) : ℝ := MvPolynomial.eval ![x,y] F

private theorem slices (F : Poly) (a b : ℝ) :
    ∃ U V : Polynomial ℝ, (∀ x, U.eval x = val F x b) ∧ (∀ y, V.eval y = val F a y) := by
  refine ⟨MvPolynomial.aeval ![X, C b] F, MvPolynomial.aeval ![C a, X] F, ?_, ?_⟩
  · intro x
    unfold val
    induction F using MvPolynomial.induction_on with
    | C c => simp [Polynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => fin_cases i <;> simp [hp]
  · intro y
    unfold val
    induction F using MvPolynomial.induction_on with
    | C c => simp [Polynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => fin_cases i <;> simp [hp]

private theorem additive (F : Poly)
    (h : ∀ x y, val F x y + val F 0 0 = val F x 0 + val F 0 y) :
    Special F := by
  obtain ⟨U, V, hu, hv⟩ := slices F 0 0
  left
  refine ⟨X - C (val F 0 0), U, V, ?_⟩
  intro x y
  rw [eval_sub, eval_X, eval_C, hu, hv, ← h, add_sub_cancel_right]
  rfl

/-- An affine multiple of a separated product has rank one after removing
the output shift. Any nonzero rectangular difference determines that shift
uniquely, so the shift is real. -/
private theorem product (F : Poly) (c : ℂ)
    (h : ∀ x y u v, ((val F x y : ℂ) - c) * ((val F u v : ℂ) - c) =
      ((val F x v : ℂ) - c) * ((val F u y : ℂ) - c)) : Special F := by
  by_cases hadd : ∀ x y, val F x y + val F 0 0 = val F x 0 + val F 0 y
  · exact additive F hadd
  push Not at hadd
  obtain ⟨x, y, hxy⟩ := hadd
  let D := val F x y + val F 0 0 - (val F x 0 + val F 0 y)
  let b := (val F x y * val F 0 0 - val F x 0 * val F 0 y) / D
  have hd : D ≠ 0 := sub_ne_zero.mpr hxy
  have hd' : (D : ℂ) ≠ 0 := by exact_mod_cast hd
  have hc : c = (b : ℂ) := by
    unfold b
    rw [Complex.ofReal_div, eq_div_iff hd']
    unfold D
    push_cast
    linear_combination -h x y 0 0
  have hr (i j u v : ℝ) :
      (val F i j - b) * (val F u v - b) = (val F i v - b) * (val F u j - b) := by
    apply Complex.ofReal_injective
    push_cast
    rw [← hc]
    exact h i j u v
  have hpivot : ∃ u v, val F u v - b ≠ 0 := by
    by_contra! hz
    exact hxy (by rw [sub_eq_zero.mp (hz x y), sub_eq_zero.mp (hz 0 0),
      sub_eq_zero.mp (hz x 0), sub_eq_zero.mp (hz 0 y)])
  obtain ⟨u, v, huv⟩ := hpivot
  obtain ⟨U, V, hu, hv⟩ := slices F u v
  right
  refine ⟨X * C (val F u v - b)⁻¹ + C b, U - C b, V - C b, ?_⟩
  intro i j
  rw [eval_add, eval_mul, eval_X, eval_C, eval_C, eval_sub, eval_sub, eval_C,
    hu, hv, eval_C, ← hr, mul_assoc, mul_inv_cancel₀ huv, mul_one, sub_add_cancel]
  rfl

private theorem affine_values {F : Poly} {H : CPoly} {a b : ℂ}
    (h : complexify F = MvPolynomial.C a * H + MvPolynomial.C b) (x y : ℝ) :
    (val F x y : ℂ) = a * MvPolynomial.eval ![(x : ℂ),(y : ℂ)] H + b := by
  unfold val
  rw [← eval_complexify, h, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C]

private theorem ext_eval {G H : CPoly}
    (h : ∀ x y, MvPolynomial.eval ![x,y] G = MvPolynomial.eval ![x,y] H) : G = H := by
  apply MvPolynomial.funext
  intro v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]
  exact h _ _

private theorem special_inner {H : CPoly} (hs : ComplexSpecial H) :
    ∃ (P : Polynomial ℂ) (G : CPoly), H = aeval G P ∧
      ∀ (J : Poly) (a b : ℂ), complexify J = MvPolynomial.C a * G + MvPolynomial.C b →
        Special J := by
  rcases hs with ⟨P, U, V, h⟩ | ⟨P, U, V, h⟩
  · let G : CPoly := aeval (MvPolynomial.X 0) U + aeval (MvPolynomial.X 1) V
    have hg (x y : ℂ) : MvPolynomial.eval ![x,y] G = U.eval x + V.eval y := by
      unfold G
      rw [map_add, eval_outer, eval_outer, MvPolynomial.eval_X, MvPolynomial.eval_X]
      rfl
    refine ⟨P, G, ext_eval (fun x y => by rw [eval_outer, hg, h]), ?_⟩
    intro J a b hJ
    apply additive
    intro x y
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_add, affine_values hJ, hg]
    ring
  · let G : CPoly := aeval (MvPolynomial.X 0) U * aeval (MvPolynomial.X 1) V
    have hg (x y : ℂ) : MvPolynomial.eval ![x,y] G = U.eval x * V.eval y := by
      unfold G
      rw [map_mul, eval_outer, eval_outer, MvPolynomial.eval_X, MvPolynomial.eval_X]
      rfl
    refine ⟨P, G, ext_eval (fun x y => by rw [eval_outer, hg, h]), ?_⟩
    intro J a b hJ
    apply product J b
    intro x y u v
    simp only [affine_values hJ, hg]
    ring

/-- Descent of both exceptional forms, with arbitrary outer composition. -/
theorem special_of_complex {F : Poly} (h : ComplexSpecial (complexify F)) : Special F := by
  by_cases hd : 0 < F.totalDegree
  · obtain ⟨P, G, he, hs⟩ := special_inner h
    obtain ⟨J, Q, _, hF, a, b, _, hJ⟩ :=
      decompose_affine (positive_inner hd he) (positive_outer hd he) he
    rw [hF]
    exact compose_special J Q (hs J a b hJ)
  · have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (show F.totalDegree = 0 by omega)
    apply additive
    intro x y
    unfold val
    rw [hc]
    simp

end Descent

/-- Nonspeciality survives extension of coefficients without any
indecomposability assumption. -/
theorem nonspecial_complexify {F : Poly} (h : ¬ Special F) : ¬ ComplexSpecial (complexify F) :=
  fun hs => h (Descent.special_of_complex hs)

end ER
