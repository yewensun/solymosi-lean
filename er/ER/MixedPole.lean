import ER.TopPole
import ER.MixedCharge

/-!
# Unequal poles for a polynomial with both pure top powers

At a transition the common level has a pole, so the opposite pair cannot
be integral. The mixed factors of the partial derivatives control the
variation of the clipped weights within each slot.
-/

namespace ER.Program

open MvPolynomial DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
variable {H U V : MvPolynomial (Fin 2) k} {x y : Fin 2 → E} {u : Rate}

private theorem eval_nonpos (hk : ∀ c : k, algebraMap k E c ∈ O)
    (ho : ∀ i, x i ∈ O) (P : MvPolynomial (Fin 2) k) : w O (aeval x P) ≤ 0 := by
  have h₀ := (w_nonpos_iff O _).mpr (ho 0)
  have h₁ := (w_nonpos_iff O _).mpr (ho 1)
  simpa only [max_eq_right h₀, max_eq_right h₁, max_self, mul_zero] using w_aeval_le hk x P

theorem FullRate.partials_nonpos (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hx : FullRate O H x u) (ho : ∀ i, x i ∈ O) :
    u.A ≤ 0 ∧ u.B ≤ 0 := by
  rw [← hx.wx, ← hx.wy]
  exact ⟨eval_nonpos hk ho _, eval_nonpos hk ho _⟩

theorem level_pole_of_transition (hH : ∀ i, H.degreeOf i ≠ 0)
    (hp : ∀ j, PureTop H j) (hk : ∀ c : k, algebraMap k E c ∈ O)
    (ht : (0 < w O (x 0) ∧ w O (x 1) ≤ 0) ∨ (0 < w O (x 1) ∧ w O (x 0) ≤ 0)) :
    0 < w O (aeval x H) := by
  have hdeg : 0 < (H.totalDegree : ℤ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.pos_of_ne_zero (hH 0)) (degreeOf_le_totalDegree H 0)
  have hn : H ≠ 0 := by
    intro he
    simp [he] at hdeg
  rcases ht with ⟨h₀,h₁⟩ | ⟨h₁,h₀⟩
  · rw [(hp 0).w_aeval_eq hk hn one_ne_zero h₀ (h₁.trans_lt h₀)]
    exact mul_pos hdeg h₀
  · rw [(hp 1).w_aeval_eq hk hn zero_ne_one h₁ (h₀.trans_lt h₁)]
    exact mul_pos hdeg h₁

theorem pole_of_transition (hH : ∀ i, H.degreeOf i ≠ 0)
    (hp : ∀ j, PureTop H j) (hk : ∀ c : k, algebraMap k E c ∈ O)
    (he : aeval x H = aeval y H)
    (ht : (0 < w O (x 0) ∧ w O (x 1) ≤ 0) ∨ (0 < w O (x 1) ∧ w O (x 0) ≤ 0)) :
    0 < w O (y 0) ∨ 0 < w O (y 1) := by
  have h := level_pole_of_transition hH hp hk ht
  rw [he] at h
  by_contra! hy
  apply h.not_ge (eval_nonpos hk _ H)
  intro i
  apply (w_nonpos_iff O _).mp
  fin_cases i
  · exact hy.1
  · exact hy.2

variable [CharZero k]

theorem MixedPair.pureTop_U (h : MixedPair H U V) (hp : PureTop H 1) :
    PureTop U 1 :=
  hp.pderiv.of_dvd (fun he => h.ny (he ▸ dvd_zero V)) h.hx

theorem MixedPair.pureTop_V (h : MixedPair H U V) (hp : PureTop H 0) :
    PureTop V 0 :=
  hp.pderiv.of_dvd (fun he => h.nx (he ▸ dvd_zero U)) h.hy

/-- One of the two logarithmic derivative tests supplies the weight
difference, while the other contributes a nonnegative quantity. -/
theorem MixedPair.variation_le_slotCharge (h : MixedPair H U V) (hp : ∀ j, PureTop H j)
    (hk : ∀ c : k, algebraMap k E c ∈ O) (hx : FullRate O H x u) :
    |max (w O (x 0)) 0 - max (w O (x 1)) 0| ≤ slotCharge O U V x u := by
  rcases lt_trichotomy (max (w O (x 0)) 0) (max (w O (x 1)) 0) with hlt | he | hgt
  · have h₁ : 0 < w O (x 1) := by omega
    have hd := (h.pureTop_U (hp 1)).w_pderiv_add_le hk (pderiv_ne_zero_of_degreeOf (h.du 0))
      zero_ne_one h₁ (show w O (x 0) < w O (x 1) by omega)
    have hm := hx.mx.coord
    have hr := h.slotCharge_right_nonneg hx
    rw [abs_of_neg (sub_neg.mpr hlt), slotCharge]
    omega
  · rw [he, sub_self, abs_zero]
    exact h.slotCharge_nonneg hx
  · have h₀ : 0 < w O (x 0) := by omega
    have hd := (h.pureTop_V (hp 0)).w_pderiv_add_le hk (pderiv_ne_zero_of_degreeOf (h.dv 1))
      one_ne_zero h₀ (show w O (x 1) < w O (x 0) by omega)
    have hm := hx.my.coord
    have hl := h.slotCharge_left_nonneg hx
    rw [abs_of_pos (sub_pos.mpr hgt), slotCharge]
    omega

end ER.Program
