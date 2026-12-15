import Solymosi.AddWeightsDefs

/-!
# Pole, contact and multiplier estimates

A factorization into linear factors computes the weight of any polynomial
at a transcendental argument. Distinct critical points have unit difference,
so a bounded argument has at most one nonzero contact. These facts give the
multiplier inequality for both additive path constructions.
-/

namespace Solymosi.AddWeights

noncomputable section

open Polynomial ER.DiscreteOrder
open scoped Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
variable {O : ValuationSubring E} [IsDiscreteValuationRing O] {p : k[X]} {t : E}

theorem w_shift_nonpos (hk : ∀ c : k, algebraMap k E c ∈ O)
    (ht : w O t ≤ 0) (a : k) : w O (t - algebraMap k E a) ≤ 0 :=
  (w_nonpos_iff O _).mpr (sub_mem ((w_nonpos_iff O _).mp ht) (hk a))

theorem w_shift_pole (hk : ∀ c : k, algebraMap k E c ∈ O)
    (ht : 0 < w O t) (a : k) : w O (t - algebraMap k E a) = w O t :=
  w_sub_eq_of_gt O (by intro he; simp [he] at ht) (by rw [w_const O hk]; exact ht)

theorem w_shift_other (hk : ∀ c : k, algebraMap k E c ∈ O)
    {a : k} (ha : w O (t - algebraMap k E a) < 0)
    {b : k} (hb : b ≠ a) : w O (t - algebraMap k E b) = 0 := by
  have hne : algebraMap k E (b-a) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k E).injective).mpr (sub_ne_zero.mpr hb)
  have hw := w_const O hk (b-a)
  have he : t - algebraMap k E b = t - algebraMap k E a - algebraMap k E (b-a) := by
    rw [map_sub]
    abel
  rw [he, w_sub_eq_of_lt O hne (ha.trans_eq hw.symm), hw]

theorem W_pole (hk : ∀ c : k, algebraMap k E c ∈ O) :
    0 < W O p t ↔ 0 < w O t := by
  by_cases h : 0 < w O t
  · rw [W, ite_eq_left h]
  rw [W, ite_eq_right h]
  exact iff_of_false (not_lt.mpr (Finset.sum_nonpos fun a _ =>
    w_shift_nonpos hk (not_lt.mp h) a)) h

theorem W_contact (hk : ∀ c : k, algebraMap k E c ∈ O) (p : k[X]) (t : E) :
    ∃ a : k, W O p t = w O (t - algebraMap k E a) := by
  unfold W
  split_ifs with h
  · exact ⟨0, by simp⟩
  by_cases hex : ∃ a ∈ p.derivative.roots.toFinset, w O (t - algebraMap k E a) < 0
  · obtain ⟨a,ha,hwa⟩ := hex
    exact ⟨a, Finset.sum_eq_single_of_mem a ha (fun _ _ hne => w_shift_other hk hwa hne)⟩
  have hall (a : k) (ha : a ∈ p.derivative.roots.toFinset) :
      w O (t - algebraMap k E a) = 0 :=
    le_antisymm (w_shift_nonpos hk (not_lt.mp h) a)
      (not_lt.mp (fun hlt => hex ⟨a,ha,hlt⟩))
  rw [Finset.sum_eq_zero hall]
  by_cases hz : w O t = 0
  · exact ⟨0, by simp [hz]⟩
  refine ⟨1, ?_⟩
  rw [map_one, w_sub_eq_of_lt O one_ne_zero (by rw [w_one]; omega), w_one]

theorem w_radical (ht : Transcendental k t) (p : k[X]) :
    w O (aeval t (radical p)) =
      ∑ a ∈ p.derivative.roots.toFinset, w O (t - algebraMap k E a) := by
  simp only [radical, map_prod, map_sub, aeval_X, aeval_C]
  exact w_prod O _ _ (fun a _ => sub_ne ht a)

variable [IsAlgClosed k]

theorem w_aeval (hk : ∀ c : k, algebraMap k E c ∈ O)
    (ht : Transcendental k t) (hp : p ≠ 0) :
    w O (aeval t p) =
      ∑ a ∈ p.roots.toFinset, (p.rootMultiplicity a : ℤ) * w O (t - algebraMap k E a) := by
  have hn : algebraMap k E p.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k E).injective).mpr (leadingCoeff_ne_zero.mpr hp)
  have hn' (a : k) (_ : a ∈ p.roots.toFinset) :
      (t - algebraMap k E a) ^ p.rootMultiplicity a ≠ 0 :=
    pow_ne_zero _ (sub_ne ht a)
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots, prod_multiset_root_eq_finset_root]
  simp only [map_mul, map_prod, map_pow, map_sub, aeval_X, aeval_C]
  rw [w_mul O hn (Finset.prod_ne_zero_iff.mpr hn'), w_const O hk, zero_add, w_prod O _ _ hn']
  simp only [w_pow]

theorem w_aeval_nonpos (hk : ∀ c : k, algebraMap k E c ∈ O)
    (ht : Transcendental k t) (hp : p ≠ 0) (h : w O t ≤ 0) : w O (aeval t p) ≤ 0 := by
  rw [w_aeval hk ht hp]
  exact Finset.sum_nonpos fun a _ => mul_nonpos_of_nonneg_of_nonpos
    (Int.natCast_nonneg _) (w_shift_nonpos hk h a)

theorem w_aeval_pole (hk : ∀ c : k, algebraMap k E c ∈ O)
    (ht : Transcendental k t) (hp : p ≠ 0) (h : 0 < w O t) :
    w O (aeval t p) = (p.natDegree : ℤ) * w O t := by
  have hn : ∑ a ∈ p.roots.toFinset, p.rootMultiplicity a = p.natDegree := by
    have hm := Multiset.sum_count_eq_card (s := p.roots.toFinset) (m := p.roots)
      (fun _ hx => Multiset.mem_toFinset.mpr hx)
    simp only [count_roots] at hm
    exact hm.trans (splits_iff_card_roots.mp (IsAlgClosed.splits p))
  rw [w_aeval hk ht hp]
  simp only [w_shift_pole hk h]
  rw [← Finset.sum_mul, ← Nat.cast_sum, hn]

variable [CharZero k]

theorem critical_nonempty (hp : 2 ≤ p.natDegree) :
    p.derivative.roots.toFinset.Nonempty := by
  have hd : derivative p ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hdeg : (derivative p).degree ≠ 0 := by
    intro he
    have hz : (derivative p).natDegree = 0 := natDegree_eq_of_degree_eq_some he
    rw [natDegree_derivative] at hz
    omega
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root _ hdeg
  exact ⟨a, Multiset.mem_toFinset.mpr ((mem_roots hd).mpr ha)⟩

theorem w_radical_ge (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hp : 2 ≤ p.natDegree) (ht : Transcendental k t) :
    W O p t ≤ w O (aeval t (radical p)) := by
  rw [w_radical ht, W]
  split_ifs with h
  · obtain ⟨a,ha⟩ := critical_nonempty hp
    rw [← w_shift_pole hk h a]
    exact Finset.single_le_sum (f := fun b => w O (t - algebraMap k E b))
      (fun b _ => (w_shift_pole hk h b).symm ▸ h.le) ha
  exact le_rfl

theorem w_deriv_split (hp : 2 ≤ p.natDegree) (ht : Transcendental k t) :
    w O (aeval t (derivative p)) =
      w O (aeval t (radical p)) + w O (aeval t (L p)) := by
  have hn : aeval t (radical p) ≠ 0 := fun he =>
    radical_ne_zero p (transcendental_iff.mp ht _ he)
  rw [← radical_mul_L hp, map_mul, w_mul O hn (L_ne hp ht)]

theorem w_deriv_zero (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hp : 2 ≤ p.natDegree) (ht : Transcendental k t) (h : W O p t = 0) :
    w O (aeval t (derivative p)) = 0 := by
  have ht0 : ¬ 0 < w O t := fun hw => by have := (W_pole (p := p) hk).mpr hw; omega
  have hd : derivative p ≠ 0 := derivative_ne_zero.mpr (by omega)
  rw [w_aeval hk ht hd]
  apply Finset.sum_eq_zero
  intro a ha
  have ha0 : w O (t - algebraMap k E a) = 0 := by
    by_contra hn
    have hneg := lt_of_le_of_ne (w_shift_nonpos hk (not_lt.mp ht0) a) hn
    rw [W, ite_eq_right ht0, Finset.sum_eq_single_of_mem a ha
      (fun _ _ hne => w_shift_other hk hneg hne)] at h
    exact hn h
  rw [ha0, mul_zero]

theorem data (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hp : 2 ≤ p.natDegree) (ht : Transcendental k t) : Data O p t := by
  have hp' : p ≠ 0 := by intro he; simp [he] at hp
  have hd : derivative p ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hsplit := w_deriv_split (O := O) hp ht
  have hpole := W_pole (p := p) (t := t) hk
  have hc := W_contact hk p t
  refine ⟨hc, hpole, ?_, ?_, w_deriv_zero hk hp ht, ?_, ?_, deriv_ne hp ht, L_ne hp ht, ?_, ?_⟩
  · intro h
    have hpz := hpole.mp h
    rw [M, w_aeval_pole hk ht hd hpz, natDegree_derivative, Nat.cast_sub (by omega),
      Nat.cast_one, W, ite_eq_left hpz]
    ring
  · intro h
    have ht0 : ¬ 0 < w O t := fun hw => by have := hpole.mpr hw; omega
    have hR : W O p t = w O (aeval t (radical p)) := by
      rw [W, ite_eq_right ht0, w_radical ht]
    have hL := w_aeval_nonpos hk ht (L_ne_zero hp) (not_lt.mp ht0)
    unfold M
    omega
  · have hR := w_radical_ge hk hp ht
    unfold M
    omega
  · rw [hpole]
    constructor
    · exact fun h => not_le.mp fun h0 => (not_lt.mpr (w_aeval_nonpos hk ht hp' h0)) h
    · intro h
      rw [w_aeval_pole hk ht hp' h]
      exact mul_pos (by omega) h
  · intro h
    have ht0 : ¬ 0 < w O t := fun hw => by have := hpole.mpr hw; omega
    have hR : W O p t = w O (aeval t (radical p)) := by
      rw [W, ite_eq_right ht0, w_radical ht]
    have := w_deriv_zero hk hp ht h
    omega
  · intro hb
    obtain ⟨a,ha⟩ := hc
    exact ha.trans (hb a)

end

end Solymosi.AddWeights
