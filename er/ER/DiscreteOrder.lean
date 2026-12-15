import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Integer pole weights for a discrete valuation subring

The multiplicative valuation used below is the normalized valuation of
the maximal ideal of O acting on its fraction field E. Its logarithm is
the negative of the order of vanishing, so poles have positive weight.
We take w O 0 = 0. The nonzero hypotheses in the comparison and
arithmetic rules account for this convention.
-/

noncomputable section

namespace ER.DiscreteOrder

open scoped WithZero
open IsDedekindDomain.HeightOneSpectrum

variable {E : Type*} [Field E] (O : ValuationSubring E) [IsDiscreteValuationRing O]
variable {a b : E}

/-- The maximal-ideal valuation in its canonical integer normalization. -/
def normalized : Valuation E ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal O).valuation E

/-- Pole weight, with zero assigned weight zero. -/
def w (a : E) : ℤ := WithZero.log (normalized O a)

@[simp] theorem w_zero : w O 0 = 0 := by simp [w]
@[simp] theorem w_one : w O 1 = 0 := by simp [w]
@[simp] theorem w_neg (a : E) : w O (-a) = w O a := by
  unfold w
  rw [(normalized O).map_neg]

theorem w_mul (ha : a ≠ 0) (hb : b ≠ 0) :
    w O (a*b) = w O a + w O b := by
  unfold w
  rw [map_mul,WithZero.log_mul ((normalized O).ne_zero_iff.mpr ha)
    ((normalized O).ne_zero_iff.mpr hb)]

theorem w_div (ha : a ≠ 0) (hb : b ≠ 0) :
    w O (a/b) = w O a - w O b := by
  unfold w
  rw [map_div₀,WithZero.log_div ((normalized O).ne_zero_iff.mpr ha)
    ((normalized O).ne_zero_iff.mpr hb)]

@[simp] theorem w_inv (a : E) : w O a⁻¹ = -w O a := by
  unfold w
  rw [map_inv₀,WithZero.log_inv]

theorem w_pow (a : E) (m : ℕ) : w O (a^m) = (m:ℤ)*w O a := by
  unfold w
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]

theorem w_zpow (a : E) (m : ℤ) : w O (a^m) = m*w O a := by
  unfold w
  rw [map_zpow₀, WithZero.log_zpow, zsmul_eq_mul, Int.cast_id]

theorem w_prod {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, f i ≠ 0) :
    w O (∏ i ∈ s, f i) = ∑ i ∈ s, w O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, w_mul O (h i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr hs), ih hs, Finset.sum_insert hi]

theorem normalized_le_one_iff (a : E) : normalized O a ≤ 1 ↔ a ∈ O := by
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one
      (A := O) (K := E) (x := a) h
    exact x.property
  · intro ha
    exact (IsDiscreteValuationRing.maximalIdeal O).valuation_le_one (⟨a,ha⟩ : O)

theorem w_nonpos_iff (a : E) : w O a ≤ 0 ↔ a ∈ O := by
  by_cases ha : a = 0
  · simp [ha]
  rw [w, WithZero.log_le_iff_le_exp ((normalized O).ne_zero_iff.mpr ha),
      WithZero.exp_zero, normalized_le_one_iff]

theorem w_pos_iff (a : E) : 0 < w O a ↔ a ∉ O := by
  rw [← not_le, w_nonpos_iff]

theorem w_le_iff_div_mem (ha : a ≠ 0) (hb : b ≠ 0) :
    w O a ≤ w O b ↔ a/b ∈ O := by
  rw [← w_nonpos_iff, w_div O ha hb, sub_nonpos]

/-- The normalized valuation gives precisely the order relation of the
canonical valuation of the subring, even on zero. -/
theorem normalized_le_iff (a b : E) :
    normalized O a ≤ normalized O b ↔ O.valuation a ≤ O.valuation b := by
  by_cases hb : b = 0
  · simp [hb]
  rw [← div_le_one₀ ((normalized O).pos_iff.mpr hb),
    ← div_le_one₀ (O.valuation.pos_iff.mpr hb), ← map_div₀, ← map_div₀,
    normalized_le_one_iff, O.valuation_le_one_iff]

theorem normalized_lt_iff (a b : E) :
    normalized O a < normalized O b ↔ O.valuation a < O.valuation b := by
  rw [← not_le,normalized_le_iff,not_le]

theorem normalized_eq_iff (a b : E) :
    normalized O a = normalized O b ↔ O.valuation a = O.valuation b := by
  rw [le_antisymm_iff,normalized_le_iff,normalized_le_iff,le_antisymm_iff]

theorem w_le_iff (ha : a ≠ 0) (hb : b ≠ 0) :
    w O a ≤ w O b ↔ O.valuation a ≤ O.valuation b := by
  unfold w
  rw [WithZero.log_le_log ((normalized O).ne_zero_iff.mpr ha)
    ((normalized O).ne_zero_iff.mpr hb), normalized_le_iff]

theorem w_lt_iff (ha : a ≠ 0) (hb : b ≠ 0) :
    w O a < w O b ↔ O.valuation a < O.valuation b := by
  rw [← not_le,w_le_iff O hb ha,not_le]

theorem w_eq_iff (ha : a ≠ 0) (hb : b ≠ 0) :
    w O a = w O b ↔ O.valuation a = O.valuation b := by
  rw [le_antisymm_iff,w_le_iff O ha hb,w_le_iff O hb ha,le_antisymm_iff]

theorem w_eq_zero_iff (ha : a ≠ 0) : w O a = 0 ↔ O.valuation a = 1 := by
  simpa using w_eq_iff O ha one_ne_zero

theorem w_lt_zero_iff (ha : a ≠ 0) : w O a < 0 ↔ a ∈ O.nonunits := by
  rw [O.mem_nonunits_iff]
  simpa using w_lt_iff O ha one_ne_zero

theorem w_lt_iff_div_nonunit (ha : a ≠ 0) (hb : b ≠ 0) :
    w O a < w O b ↔ a/b ∈ O.nonunits := by
  rw [← w_lt_zero_iff O (div_ne_zero ha hb),w_div O ha hb,sub_neg]

@[simp] theorem w_unit (u : Oˣ) : w O ((u:O):E) = 0 := by
  have hu : ((u:O):E) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
  exact (w_eq_zero_iff O hu).mpr (O.valuation_unit u)

theorem w_eq_zero_of_mem (ha : a ∈ O) (hi : a⁻¹ ∈ O) : w O a = 0 := by
  have h := (w_nonpos_iff O a).mpr ha
  have h' := (w_nonpos_iff O a⁻¹).mpr hi
  rw [w_inv] at h'
  omega

theorem w_const {k : Type*} [Field k] [Algebra k E]
    (hk : ∀ c : k, algebraMap k E c ∈ O) (c : k) :
    w O (algebraMap k E c) = 0 :=
  w_eq_zero_of_mem O (hk c) (by rw [← map_inv₀]; exact hk _)

theorem normalized_uniformizer {π : O} (hπ : Irreducible π) :
    normalized O (π:E) = WithZero.exp (-1) := by
  unfold normalized
  rw [← O.algebraMap_apply,valuation_of_algebraMap]
  exact (IsDiscreteValuationRing.maximalIdeal O).intValuation_singleton
    hπ.ne_zero hπ.maximalIdeal_eq

theorem w_uniformizer {π : O} (hπ : Irreducible π) : w O (π:E) = -1 := by
  rw [w, normalized_uniformizer O hπ, WithZero.log_exp]

theorem w_unit_mul_zpow {π : O} (hπ : Irreducible π) (u : Oˣ) (m : ℤ) :
    w O (((u:O):E)*(π:E)^m) = -m := by
  have hp : (π:E) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  have hu : ((u:O):E) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
  rw [w_mul O hu (zpow_ne_zero _ hp),w_unit,w_zpow,w_uniformizer O hπ]
  simp


/-- Express a field element as a unit times the corresponding power
of any chosen uniformizer. The exponent is exactly minus its weight. -/
theorem unit_factor (ha : a ≠ 0) {π : O} (hπ : Irreducible π) :
    ∃ u : Oˣ, a = ((u:O):E)*(π:E)^(-w O a) := by
  obtain ⟨m,u,hu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ ha
  rw [Units.smul_def,Algebra.smul_def,O.algebraMap_apply,O.algebraMap_apply] at hu
  refine ⟨u,?_⟩
  rw [hu,w_unit_mul_zpow O hπ,neg_neg]

theorem w_le_iff_dvd {x y : O} (hx : x ≠ 0) (hy : y ≠ 0) :
    w O (x:E) ≤ w O (y:E) ↔ y ∣ x := by
  have hx' : (x:E) ≠ 0 := fun h => hx (Subtype.ext h)
  have hy' : (y:E) ≠ 0 := fun h => hy (Subtype.ext h)
  rw [w_le_iff O hx' hy',O.valuation_le_iff]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,Subtype.ext (by change (x:E) = (y:E)*(b:E); rw [mul_comm,hb])⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,by rw [mul_comm,hb]; rfl⟩

theorem w_div_uniformizer_pow (ha : a ≠ 0) {π : O} (hπ : Irreducible π) (m : ℕ) :
    w O (a / (π:E)^m) = w O a + m := by
  have hp : (π:E) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  rw [w_div O ha (pow_ne_zero _ hp),w_pow,w_uniformizer O hπ]
  simp

theorem div_uniformizer_pow_mem_iff (ha : a ≠ 0) {π : O} (hπ : Irreducible π) (m : ℕ) :
    a / (π:E)^m ∈ O ↔ w O a ≤ -(m:ℤ) := by
  rw [← w_nonpos_iff,w_div_uniformizer_pow O ha hπ]
  omega

theorem uniformizer_pow_dvd_iff {x π : O} (hx : x ≠ 0) (hπ : Irreducible π) (m : ℕ) :
    π^m ∣ x ↔ w O (x:E) ≤ -(m:ℤ) := by
  rw [← w_le_iff_dvd O hx (pow_ne_zero m hπ.ne_zero)]
  have hp : ((π^m:O):E) = (π:E)^m := map_pow O.subtype π m
  rw [hp,w_pow,w_uniformizer O hπ]
  simp

/-! ## Sums and cancellation -/

/-- The ultrametric upper bound on the weight of a nonzero sum. -/
theorem w_add_le (hab : a+b ≠ 0) : w O (a+b) ≤ max (w O a) (w O b) := by
  apply (WithZero.log_le_iff_le_exp ((normalized O).ne_zero_iff.mpr hab)).mpr
  exact (normalized O).map_add_le
    (WithZero.le_exp_of_log_le (le_max_left (w O a) (w O b)))
    (WithZero.le_exp_of_log_le (le_max_right (w O a) (w O b)))

theorem w_sub_le (hab : a-b ≠ 0) : w O (a-b) ≤ max (w O a) (w O b) := by
  rw [sub_eq_add_neg] at hab ⊢
  simpa only [w_neg] using w_add_le O hab

/-- One can also solve the same inequality for either summand. -/
theorem w_le_max_add (ha : a ≠ 0) (b : E) :
    w O a ≤ max (w O (a+b)) (w O b) := by
  simpa using w_sub_le O (a := a+b) (b := b) (by simpa using ha)

theorem w_le_max_sub (ha : a ≠ 0) (b : E) :
    w O a ≤ max (w O (a-b)) (w O b) := by
  simpa using w_add_le O (a := a-b) (b := b) (by simpa using ha)

/-- A unique larger weight makes cancellation impossible. -/
theorem normalized_lt_of_w_lt (hb : b ≠ 0) (h : w O a < w O b) :
    normalized O a < normalized O b := by
  have t := WithZero.lt_exp_of_log_lt (x := normalized O a) h
  rwa [w,WithZero.exp_log ((normalized O).ne_zero_iff.mpr hb)] at t

theorem w_add_eq_of_lt (hb : b ≠ 0) (h : w O a < w O b) :
    w O (a+b) = w O b := by
  unfold w
  rw [(normalized O).map_add_eq_of_lt_right (normalized_lt_of_w_lt O hb h)]

theorem w_add_eq_of_gt (ha : a ≠ 0) (h : w O b < w O a) :
    w O (a+b) = w O a := by
  rw [add_comm,w_add_eq_of_lt O ha h]

theorem w_sub_eq_of_lt (hb : b ≠ 0) (h : w O a < w O b) :
    w O (a-b) = w O b := by
  unfold w
  rw [(normalized O).map_sub_eq_of_lt_right (normalized_lt_of_w_lt O hb h)]

theorem w_sub_eq_of_gt (ha : a ≠ 0) (h : w O b < w O a) :
    w O (a-b) = w O a := by
  unfold w
  rw [(normalized O).map_sub_eq_of_lt_left (normalized_lt_of_w_lt O ha h)]

theorem w_add_eq_max (ha : a ≠ 0) (hb : b ≠ 0) (h : w O a ≠ w O b) :
    w O (a+b) = max (w O a) (w O b) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [w_add_eq_of_lt O hb h,max_eq_right h.le]
  · rw [w_add_eq_of_gt O ha h,max_eq_left h.le]

theorem w_sub_eq_max (ha : a ≠ 0) (hb : b ≠ 0) (h : w O a ≠ w O b) :
    w O (a-b) = max (w O a) (w O b) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [w_sub_eq_of_lt O hb h,max_eq_right h.le]
  · rw [w_sub_eq_of_gt O ha h,max_eq_left h.le]

theorem add_ne_zero_of_w_ne (h : w O a ≠ w O b) : a+b ≠ 0 := by
  intro hab
  exact h (by rw [eq_neg_of_add_eq_zero_left hab,w_neg])

theorem sub_ne_zero_of_w_ne (h : w O a ≠ w O b) : a-b ≠ 0 :=
  sub_ne_zero.mpr (fun e => h (congrArg (w O) e))

theorem w_eq_of_add_lt (ha : a ≠ 0) (hb : b ≠ 0)
    (h : w O (a+b) < max (w O a) (w O b)) : w O a = w O b := by
  by_contra hn
  exact h.ne (w_add_eq_max O ha hb hn)

theorem w_eq_of_sub_lt (ha : a ≠ 0) (hb : b ≠ 0)
    (h : w O (a-b) < max (w O a) (w O b)) : w O a = w O b := by
  by_contra hn
  exact h.ne (w_sub_eq_max O ha hb hn)

section FiniteSum

variable {ι : Type*} {s : Finset ι} {f : ι → E} {m : ℤ}

theorem w_sum_le (hs : (∑ i ∈ s, f i) ≠ 0) (h : ∀ i ∈ s, w O (f i) ≤ m) :
    w O (∑ i ∈ s, f i) ≤ m := by
  apply (WithZero.log_le_iff_le_exp ((normalized O).ne_zero_iff.mpr hs)).mpr
  exact (normalized O).map_sum_le fun i hi => WithZero.le_exp_of_log_le (h i hi)

theorem w_sum_lt (hs : (∑ i ∈ s, f i) ≠ 0) (h : ∀ i ∈ s, w O (f i) < m) :
    w O (∑ i ∈ s, f i) < m := by
  have : w O (∑ i ∈ s, f i) ≤ m-1 := w_sum_le O hs fun i hi => by
    have := h i hi
    omega
  omega

/-- The summand of unique maximal weight determines both the nonvanishing
and the exact weight of the sum. -/
theorem dominant_term {j : ι} (hj : j ∈ s) (hne : f j ≠ 0)
    (h : ∀ i ∈ s, i ≠ j → w O (f i) < w O (f j)) :
    (∑ i ∈ s, f i) ≠ 0 ∧ w O (∑ i ∈ s, f i) = w O (f j) := by
  classical
  have eq := (normalized O).map_sum_eq_of_lt (f := f) hj (by
    intro i hi
    obtain ⟨hi,hij⟩ := Finset.mem_sdiff.mp hi
    exact normalized_lt_of_w_lt O hne (h i hi (by simpa using hij)))
  exact ⟨(normalized O).ne_zero_iff.mp
    (eq.symm ▸ ((normalized O).ne_zero_iff.mpr hne)),congrArg WithZero.log eq⟩

theorem dominant_term_of_zero_sum {j : ι} (hj : j ∈ s) (hne : f j ≠ 0)
    (hs : (∑ i ∈ s, f i) = 0) :
    ∃ i ∈ s, i ≠ j ∧ w O (f j) ≤ w O (f i) := by
  by_contra! h
  exact (dominant_term O hj hne h).1 hs

end FiniteSum

end ER.DiscreteOrder

