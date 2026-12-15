import ER.MixedPole

/-!
# Pole transitions with constant coordinate-leading coefficients

If only the jth coordinate has a pole, the pure power at the highest
j-degree dominates every other monomial. Every partial derivative drops at
least one unit of pole weight. This does not require the highest coordinate
degree to equal the total degree.
-/

namespace ER

open MvPolynomial DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {H U V : MvPolynomial (Fin 2) k} {i j : Fin 2}

/-- The leading coefficient in coordinate j is a nonzero scalar. -/
def Leading (H : MvPolynomial (Fin 2) k) (j : Fin 2) : Prop :=
  H ≠ 0 ∧ ∀ d ∈ H.support, d j = H.degreeOf j → d = Finsupp.single j (H.degreeOf j)

theorem PureTop.leading (h : PureTop H j) (hH : H ≠ 0) : Leading H j := by
  refine ⟨hH, ?_⟩
  intro d hd hj
  ext i
  by_cases hi : i = j
  · subst i
    simpa using hj
  rw [Finsupp.single_eq_of_ne hi]
  have hl := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hl
  rw [show H.degreeOf j = _ from h] at hj
  fin_cases i <;> fin_cases j <;> simp_all

theorem Leading.top_mem (h : Leading H j) :
    Finsupp.single j (H.degreeOf j) ∈ H.support := by
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h.1)
    (fun d => d j)
  have hj : d j = H.degreeOf j := by rw [degreeOf_eq_sup, he]
  exact h.2 d hd hj ▸ hd

private theorem pderiv_mem {r : Fin 2} {d : Fin 2 →₀ ℕ} (hd : d ∈ (pderiv r H).support) :
    d + Finsupp.single r 1 ∈ H.support := by
  rw [mem_support_iff, coeff_pderiv] at hd
  exact mem_support_iff.mpr (left_ne_zero_of_mul hd)

/-- All partial derivatives drop the coordinate degree, since the
highest power has no dependence on the other coordinate. -/
theorem Leading.degree_lt_of_pderiv_mem (h : Leading H j) {r : Fin 2}
    {d : Fin 2 →₀ ℕ} (hd : d ∈ (pderiv r H).support) :
    d j < H.degreeOf j := by
  have ht := pderiv_mem hd
  have hl := le_degreeOf_of_mem_support j ht
  by_cases hr : r = j
  · subst r
    simpa using hl
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hr), add_zero] at hl
  refine lt_of_le_of_ne hl (fun he => ?_)
  have hp := h.2 _ ht (by simpa [Finsupp.single_eq_of_ne (Ne.symm hr)] using he)
  have := congrArg (fun e : Fin 2 →₀ ℕ => e r) hp
  simp [Finsupp.single_eq_of_ne hr] at this

theorem Leading.pderiv [CharZero k] (h : Leading H j) (hj : H.degreeOf j ≠ 0) :
    Leading (MvPolynomial.pderiv j H) j := by
  refine ⟨pderiv_ne_zero_of_degreeOf hj, ?_⟩
  let p := Finsupp.single j (H.degreeOf j)
  let t := p - Finsupp.single j 1
  have ht : t + Finsupp.single j 1 = p :=
    Finsupp.sub_add_single_one_cancel (by simpa [p] using hj)
  have hm : t ∈ (MvPolynomial.pderiv j H).support := by
    rw [mem_support_iff, coeff_pderiv, ht]
    exact mul_ne_zero (mem_support_iff.mp h.top_mem)
      (by exact_mod_cast Nat.succ_ne_zero (t j))
  have hj' : t j + 1 = H.degreeOf j := by
    simpa [p] using congrArg (fun e : Fin 2 →₀ ℕ => e j) ht
  intro d hd he
  have hl := le_degreeOf_of_mem_support j hm
  have hu := h.degree_lt_of_pderiv_mem hd
  have htop := h.2 _ (pderiv_mem hd) (by simp; omega)
  ext i
  by_cases hi : i = j
  · subst i
    simpa using he
  have hh := congrArg (fun e : Fin 2 →₀ ℕ => e i) htop
  simpa [Finsupp.single_eq_of_ne hi] using hh

/-- On the top j-degree face, maximize the other exponent. -/
private theorem exists_corner (hV : V ≠ 0) (i j : Fin 2) :
    ∃ d ∈ V.support, d j = V.degreeOf j ∧
      ∀ d' ∈ V.support, d' j = V.degreeOf j → d' i ≤ d i := by
  obtain ⟨d₀,hd₀,he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hV) (fun d => d j)
  let S := V.support.filter fun d => d j = V.degreeOf j
  have hs : d₀ ∈ S := Finset.mem_filter.mpr ⟨hd₀, by rw [degreeOf_eq_sup, he]⟩
  obtain ⟨d,hd,hm⟩ := Finset.exists_max_image S (fun d => d i) ⟨_,hs⟩
  obtain ⟨hd,he⟩ := Finset.mem_filter.mp hd
  exact ⟨d,hd,he,fun d' hd' he' => hm d' (Finset.mem_filter.mpr ⟨hd',he'⟩)⟩

/-- On multiplication the two corner terms have a unique contribution
to the summed exponent, so no other terms can cancel their product. -/
private theorem corner_mul {d e : Fin 2 →₀ ℕ} (hij : i ≠ j)
    (hd : d ∈ V.support) (hjd : d j = V.degreeOf j)
    (hmd : ∀ d' ∈ V.support, d' j = V.degreeOf j → d' i ≤ d i)
    (he : e ∈ U.support) (hje : e j = U.degreeOf j)
    (hme : ∀ e' ∈ U.support, e' j = U.degreeOf j → e' i ≤ e i) :
    d + e ∈ (V * U).support := by
  rw [mem_support_iff, coeff_mul, Finset.sum_eq_single (d,e)]
  · exact mul_ne_zero (mem_support_iff.mp hd) (mem_support_iff.mp he)
  · rintro ⟨r,s⟩ hrs hne
    have hsum : r + s = d + e := Finset.HasAntidiagonal.mem_antidiagonal.mp hrs
    by_contra hn
    have hr : r ∈ V.support := mem_support_iff.mpr (left_ne_zero_of_mul hn)
    have hs : s ∈ U.support := mem_support_iff.mpr (right_ne_zero_of_mul hn)
    have hj : r j + s j = d j + e j := congrArg (fun p : Fin 2 →₀ ℕ => p j) hsum
    have hi : r i + s i = d i + e i := congrArg (fun p : Fin 2 →₀ ℕ => p i) hsum
    have hrj := le_degreeOf_of_mem_support j hr
    have hsj := le_degreeOf_of_mem_support j hs
    have hri := hmd _ hr (by omega)
    have hsi := hme _ hs (by omega)
    have hrd : r = d := by
      ext t
      rcases (show t = i ∨ t = j by omega) with rfl | rfl <;> omega
    subst r
    exact hne (Prod.ext rfl (add_left_cancel hsum))
  · intro hn
    exact (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

theorem Leading.of_dvd (h : Leading H j) (hv : V ∣ H) : Leading V j := by
  obtain ⟨W,rfl⟩ := hv
  obtain ⟨hV,hW⟩ := mul_ne_zero_iff.mp h.1
  refine ⟨hV, ?_⟩
  intro r hr hrj
  ext i
  by_cases hi : i = j
  · subst i
    simpa using hrj
  obtain ⟨d,hd,hjd,hmd⟩ := exists_corner hV i j
  obtain ⟨e,he,hje,hme⟩ := exists_corner hW i j
  have hcorner := corner_mul hi hd hjd hmd he hje hme
  have heq := h.2 _ hcorner (by rw [Finsupp.add_apply, hjd, hje, degreeOf_mul_eq hV hW])
  have hzero := congrArg (fun p : Fin 2 →₀ ℕ => p i) heq
  change (d + e) i = (Finsupp.single j ((V*W).degreeOf j)) i at hzero
  rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hi] at hzero
  rw [Finsupp.single_eq_of_ne hi]
  have := hmd _ hr hrj
  omega

variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
  {x : Fin 2 → E}

/-- At an integral i-coordinate, a monomial of smaller j-degree
contributes strictly less than the full j-degree times the pole. -/
private theorem lower_term_lt (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hij : i ≠ j) (hj : 0 < w O (x j)) (hi : w O (x i) ≤ 0)
    {d : Fin 2 →₀ ℕ} {D : ℕ} (hd : d j < D) (c : k) :
    w O (aeval x (monomial d c)) < (D : ℤ) * w O (x j) := by
  have hdeg : (d j : ℤ) < D := by exact_mod_cast hd
  by_cases hn : aeval x (monomial d c) = 0
  · rw [hn, w_zero]
    exact mul_pos ((Int.natCast_nonneg _).trans_lt hdeg) hj
  have he : aeval x (monomial d c) = algebraMap k E c * (x i ^ d i * x j ^ d j) := by
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · rfl
    · exact congrArg (fun t => algebraMap k E c * t) (mul_comm (x 0 ^ d 0) (x 1 ^ d 1))
    · exact (hij rfl).elim
  rw [he] at hn ⊢
  obtain ⟨hc,hp⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hp
  rw [w_mul O hc hp, w_const O hk, zero_add, w_mul O hx hy, w_pow, w_pow]
  exact lt_of_le_of_lt (add_le_of_nonpos_left
    (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) hi))
    (mul_lt_mul_of_pos_right hdeg hj)

theorem Leading.w_aeval_eq (h : Leading H j) (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hij : i ≠ j) (hj : 0 < w O (x j)) (hi : w O (x i) ≤ 0) :
    w O (aeval x H) = (H.degreeOf j : ℤ) * w O (x j) := by
  let t := Finsupp.single j (H.degreeOf j)
  let f := fun d => aeval x (monomial d (H.coeff d))
  have hx : x j ≠ 0 := fun he => (w_pos_iff O _).mp hj (he ▸ O.zero_mem)
  have hc : algebraMap k E (H.coeff t) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k E).injective).mpr (mem_support_iff.mp h.top_mem)
  have he : f t = algebraMap k E (H.coeff t) * x j ^ H.degreeOf j := by
    unfold f t
    rw [aeval_monomial, Finsupp.prod_single_index (h := fun i n => x i ^ n) (pow_zero _)]
  have hn : f t ≠ 0 := he.symm ▸ mul_ne_zero hc (pow_ne_zero _ hx)
  have hw : w O (f t) = (H.degreeOf j : ℤ) * w O (x j) := by
    rw [he, w_mul O hc (pow_ne_zero _ hx), w_const O hk, zero_add, w_pow]
  have hsum : aeval x H = ∑ d ∈ H.support, f d := by
    unfold f
    rw [← map_sum, ← H.as_sum]
  rw [hsum, ← hw]
  refine (dominant_term O h.top_mem hn ?_).2
  intro d hd hne
  rw [hw]
  exact lower_term_lt hk hij hj hi
    (lt_of_le_of_ne (le_degreeOf_of_mem_support j hd) (fun htop => hne (h.2 _ hd htop))) _

theorem Leading.w_pderiv_lt (h : Leading H j) (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hij : i ≠ j) (hj : 0 < w O (x j)) (hi : w O (x i) ≤ 0)
    (hd : H.degreeOf j ≠ 0) (r : Fin 2) :
    w O (aeval x (MvPolynomial.pderiv r H)) < w O (aeval x H) := by
  rw [h.w_aeval_eq hk hij hj hi]
  let P := MvPolynomial.pderiv r H
  by_cases hn : aeval x P = 0
  · rw [show aeval x (MvPolynomial.pderiv r H) = 0 from hn, w_zero]
    exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hd) hj
  have he : aeval x P = ∑ d ∈ P.support, aeval x (monomial d (P.coeff d)) := by
    rw [← map_sum, ← P.as_sum]
  change w O (aeval x P) < _
  rw [he] at hn ⊢
  refine w_sum_lt O hn (fun d hm => ?_)
  exact lower_term_lt hk hij hj hi (h.degree_lt_of_pderiv_mem hm) _

namespace Program

variable [CharZero k] {u : Rate}

theorem MixedPair.leading_U (h : MixedPair H U V) (hp : Leading H 1) : Leading U 1 := by
  have hn : pderiv 1 H ≠ 0 := fun he => h.ny (he ▸ dvd_zero V)
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  have hh := hp.degree_lt_of_pderiv_mem hd
  exact (hp.pderiv (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hh))).of_dvd h.hx

theorem MixedPair.leading_V (h : MixedPair H U V) (hp : Leading H 0) : Leading V 0 := by
  have hn : pderiv 0 H ≠ 0 := fun he => h.nx (he ▸ dvd_zero U)
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  have hh := hp.degree_lt_of_pderiv_mem hd
  exact (hp.pderiv (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hh))).of_dvd h.hy

theorem MixedPair.slotCharge_x_pole (h : MixedPair H U V) (hv : Leading V 0)
    (hk : ∀ c : k, algebraMap k E c ∈ O) (hf : FullRate O H x u)
    (hx : 0 < w O (x 0)) (hy : w O (x 1) ≤ 0) :
    1 + u.β ≤ slotCharge O U V x u := by
  have hw := hv.w_pderiv_lt hk one_ne_zero hx hy (h.dv 0) 1
  have hl := h.slotCharge_left_nonneg hf
  unfold slotCharge
  omega

theorem MixedPair.slotCharge_y_pole (h : MixedPair H U V) (hu : Leading U 1)
    (hk : ∀ c : k, algebraMap k E c ∈ O) (hf : FullRate O H x u)
    (hy : 0 < w O (x 1)) (hx : w O (x 0) ≤ 0) :
    1 + u.α ≤ slotCharge O U V x u := by
  have hw := hu.w_pderiv_lt hk zero_ne_one hy hx (h.du 1) 0
  have hr := h.slotCharge_right_nonneg hf
  unfold slotCharge
  omega

theorem MixedPair.slotCharge_transition (h : MixedPair H U V) (hu : Leading U 1)
    (hv : Leading V 0) (hk : ∀ c : k, algebraMap k E c ∈ O) (hf : FullRate O H x u)
    (ht : (0 < w O (x 0) ∧ w O (x 1) ≤ 0) ∨ (0 < w O (x 1) ∧ w O (x 0) ≤ 0)) :
    1 ≤ slotCharge O U V x u := by
  rcases ht with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · have hb := hf.my.coord
    have hw := h.slotCharge_x_pole hv hk hf hx hy
    omega
  · have ha := hf.mx.coord
    have hw := h.slotCharge_y_pole hu hk hf hy hx
    omega

end Program
end ER
