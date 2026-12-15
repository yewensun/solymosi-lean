import Mathlib
import ER.DiscreteOrder

/-!
# A pure power of top degree controls unequal poles

Over a valuation trivial on the coefficients, the clipped maximum of the
two input weights gives a general bound. If a single input realizes a
strictly larger positive pole and its pure top power occurs, this term
alone attains the bound. We allow zero inputs and constant polynomials.
-/

namespace ER

open MvPolynomial DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {H V : MvPolynomial (Fin 2) k} {i j : Fin 2}

/-- For a nonzero polynomial this says the pure power of the selected
variable at the total degree occurs with nonzero coefficient. -/
def PureTop (H : MvPolynomial (Fin 2) k) (j : Fin 2) : Prop :=
  H.degreeOf j = H.totalDegree

private theorem support_pair_le {d : Fin 2 →₀ ℕ} (hd : d ∈ H.support) (hij : i ≠ j) :
    d i + d j ≤ H.totalDegree := by
  have hl := le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hl
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hl
  · exact (add_comm _ _).le.trans hl
  · exact (hij rfl).elim

private theorem support_eq_single {d : Fin 2 →₀ ℕ} (hd : d ∈ H.support)
    (hj : d j = H.totalDegree) : d = Finsupp.single j H.totalDegree := by
  ext i
  by_cases hi : i = j
  · subst i
    simpa using hj
  rw [Finsupp.single_eq_of_ne hi]
  have hl := support_pair_le hd hi
  omega

theorem PureTop.top_mem (h : PureTop H j) (hH : H ≠ 0) :
    Finsupp.single j H.totalDegree ∈ H.support := by
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hH)
    (fun d => d j)
  have hj : d j = H.totalDegree := by rw [← he, ← degreeOf_eq_sup]; exact h
  exact support_eq_single hd hj ▸ hd

theorem PureTop.of_dvd (h : PureTop H j) (hH : H ≠ 0) (hv : V ∣ H) :
    PureTop V j := by
  obtain ⟨W, rfl⟩ := hv
  obtain ⟨hV,hW⟩ := mul_ne_zero_iff.mp hH
  unfold PureTop at *
  rw [degreeOf_mul_eq hV hW, totalDegree_mul_of_isDomain hV hW] at h
  have h₁ := degreeOf_le_totalDegree V j
  have h₂ := degreeOf_le_totalDegree W j
  omega

theorem totalDegree_pderiv_lt (hp : pderiv j H ≠ 0) :
    (pderiv j H).totalDegree < H.totalDegree := by
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hp)
    (fun s => s.sum fun _ e => e)
  rw [mem_support_iff, coeff_pderiv] at hd
  have hl := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hd))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at hl
  rw [totalDegree, he]
  exact hl

/-- The pure leading term survives differentiation in characteristic zero. -/
theorem PureTop.pderiv [CharZero k] (h : PureTop H j) :
    PureTop (MvPolynomial.pderiv j H) j := by
  by_cases hp : MvPolynomial.pderiv j H = 0
  · simp [hp, PureTop]
  have hlt := totalDegree_pderiv_lt hp
  have hH : H ≠ 0 := by
    intro he
    simp [he] at hlt
  let d := Finsupp.single j H.totalDegree
  have hd : d j = H.totalDegree := Finsupp.single_eq_same
  let t := d - Finsupp.single j 1
  have ht : t + Finsupp.single j 1 = d :=
    Finsupp.sub_add_single_one_cancel (by omega)
  have hmem : t ∈ (MvPolynomial.pderiv j H).support := by
    rw [mem_support_iff, coeff_pderiv, ht]
    exact mul_ne_zero (mem_support_iff.mp (h.top_mem hH))
      (by exact_mod_cast Nat.succ_ne_zero (t j))
  have htj : t j + 1 = d j := by
    simpa using congrArg (fun e : Fin 2 →₀ ℕ => e j) ht
  apply le_antisymm (degreeOf_le_totalDegree _ _)
  have hl := le_degreeOf_of_mem_support j hmem
  omega

variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
  {x : Fin 2 → E} {d : Fin 2 →₀ ℕ} {c : k}

/-- The nonvanishing condition matters because the assigned weight of zero
is zero, including when some factors have nonzero weight. -/
private theorem w_eval_monomial (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hn : aeval x (monomial d c) ≠ 0) (hij : i ≠ j) :
    w O (aeval x (monomial d c)) =
      (d i : ℤ) * w O (x i) + (d j : ℤ) * w O (x j) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two] at hn ⊢
  obtain ⟨hc,hp⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hp
  rw [w_mul O hc hp, w_const O hk, zero_add, w_mul O hx hy, w_pow, w_pow]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · rfl
  · exact add_comm _ _
  · exact (hij rfl).elim

theorem w_aeval_le (hk : ∀ c : k, algebraMap k E c ∈ O) (x : Fin 2 → E)
    (H : MvPolynomial (Fin 2) k) :
    w O (aeval x H) ≤ (H.totalDegree : ℤ) *
      max (max (w O (x 0)) 0) (max (w O (x 1)) 0) := by
  let M := max (max (w O (x 0)) 0) (max (w O (x 1)) 0)
  have hM : 0 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hpos : 0 ≤ (H.totalDegree : ℤ) * M := mul_nonneg (Int.natCast_nonneg _) hM
  by_cases hz : aeval x H = 0
  · rw [hz, w_zero]; exact hpos
  have he : aeval x H = ∑ d ∈ H.support, aeval x (monomial d (H.coeff d)) := by
    rw [← map_sum, ← H.as_sum]
  rw [he] at hz ⊢
  apply w_sum_le O hz
  intro d hd
  by_cases hn : aeval x (monomial d (H.coeff d)) = 0
  · rw [hn, w_zero]; exact hpos
  rw [w_eval_monomial hk hn (zero_ne_one : (0 : Fin 2) ≠ 1)]
  have h₀ : w O (x 0) ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have h₁ : w O (x 1) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hd' : (d 0 : ℤ) + d 1 ≤ H.totalDegree :=
    by exact_mod_cast support_pair_le hd (zero_ne_one : (0 : Fin 2) ≠ 1)
  apply le_trans _ (mul_le_mul_of_nonneg_right hd' hM)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₀ (Int.natCast_nonneg _))
    (mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg _))


/-- If the exponent of the dominant variable is not maximal, then the
monomial has strictly smaller weight, even if its evaluation vanishes. -/
private theorem other_monomial_lt (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hij : i ≠ j) (hpos : 0 < w O (x j)) (hlt : w O (x i) < w O (x j))
    (hd : d ∈ H.support) (hne : d ≠ Finsupp.single j H.totalDegree) :
    w O (aeval x (monomial d (H.coeff d))) < (H.totalDegree : ℤ) * w O (x j) := by
  have hs := support_pair_le hd hij
  have hj : d j < H.totalDegree :=
    lt_of_le_of_ne ((Nat.le_add_left _ _).trans hs) (fun he => hne (support_eq_single hd he))
  have hdeg : (d j : ℤ) < H.totalDegree := by exact_mod_cast hj
  by_cases hn : aeval x (monomial d (H.coeff d)) = 0
  · rw [hn, w_zero]
    exact mul_pos (lt_of_le_of_lt (Int.natCast_nonneg _) hdeg) hpos
  rw [w_eval_monomial hk hn hij]
  by_cases hi : d i = 0
  · rw [hi, Nat.cast_zero, zero_mul, zero_add]
    exact mul_lt_mul_of_pos_right hdeg hpos
  have hi' : (0 : ℤ) < d i := by exact_mod_cast Nat.pos_of_ne_zero hi
  have hs' : (d i : ℤ) + d j ≤ H.totalDegree := by exact_mod_cast hs
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hs' hpos.le)
  rw [add_mul]
  exact add_lt_add_left (mul_lt_mul_of_pos_left hlt hi') _

theorem PureTop.aeval_ne_zero_and_weight (h : PureTop H j)
    (hk : ∀ c : k, algebraMap k E c ∈ O) (hH : H ≠ 0) (hij : i ≠ j)
    (hpos : 0 < w O (x j)) (hlt : w O (x i) < w O (x j)) :
    aeval x H ≠ 0 ∧ w O (aeval x H) = (H.totalDegree : ℤ) * w O (x j) := by
  let t := Finsupp.single j H.totalDegree
  let f := fun d => aeval x (monomial d (H.coeff d))
  have ht : t ∈ H.support := h.top_mem hH
  have hx : x j ≠ 0 := fun he => (w_pos_iff O _).mp hpos (he ▸ O.zero_mem)
  have hc : algebraMap k E (H.coeff t) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k E).injective).mpr (mem_support_iff.mp ht)
  have he : f t = algebraMap k E (H.coeff t) * x j ^ H.totalDegree := by
    unfold f t
    rw [aeval_monomial, Finsupp.prod_single_index (h := fun i n => x i ^ n) (pow_zero _)]
  have hn : f t ≠ 0 := he.symm ▸ mul_ne_zero hc (pow_ne_zero _ hx)
  have hw : w O (f t) = (H.totalDegree : ℤ) * w O (x j) := by
    rw [he, w_mul O hc (pow_ne_zero _ hx), w_const O hk, zero_add, w_pow]
  have hsum : aeval x H = ∑ d ∈ H.support, f d := by
    unfold f
    rw [← map_sum, ← H.as_sum]
  rw [hsum, ← hw]
  apply dominant_term O ht hn
  intro d hd hne
  rw [hw]
  exact other_monomial_lt hk hij hpos hlt hd hne

theorem PureTop.w_aeval_eq (h : PureTop H j)
    (hk : ∀ c : k, algebraMap k E c ∈ O) (hH : H ≠ 0) (hij : i ≠ j)
    (hpos : 0 < w O (x j)) (hlt : w O (x i) < w O (x j)) :
    w O (aeval x H) = (H.totalDegree : ℤ) * w O (x j) :=
  (h.aeval_ne_zero_and_weight hk hH hij hpos hlt).2

/-- Any nonzero formal partial loses at least the largest pole weight.
The derivative may be taken in either variable. -/
theorem PureTop.w_pderiv_add_le (h : PureTop H j)
    (hk : ∀ c : k, algebraMap k E c ∈ O) {r : Fin 2} (hp : MvPolynomial.pderiv r H ≠ 0)
    (hij : i ≠ j) (hpos : 0 < w O (x j)) (hlt : w O (x i) < w O (x j)) :
    w O (aeval x (MvPolynomial.pderiv r H)) + w O (x j) ≤ w O (aeval x H) := by
  have hH : H ≠ 0 := fun he => hp (by rw [he, map_zero])
  have hw (a : Fin 2) : w O (x a) ≤ w O (x j) := by
    rcases (show a = i ∨ a = j by omega) with rfl | rfl
    · exact hlt.le
    · exact le_rfl
  have hu := (w_aeval_le hk x (MvPolynomial.pderiv r H)).trans
    (mul_le_mul_of_nonneg_left
      (max_le (max_le (hw 0) hpos.le) (max_le (hw 1) hpos.le)) (Int.natCast_nonneg _))
  have hd : ((MvPolynomial.pderiv r H).totalDegree : ℤ) + 1 ≤ H.totalDegree :=
    by exact_mod_cast Nat.succ_le_of_lt (totalDegree_pderiv_lt hp)
  rw [h.w_aeval_eq hk hH hij hpos hlt]
  apply le_trans _ (mul_le_mul_of_nonneg_right hd hpos.le)
  rw [add_mul, one_mul]
  exact add_le_add_left hu _

end ER
