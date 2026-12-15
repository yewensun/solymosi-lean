import ER.GridCharge

/-!
# Mixed irreducible factors and the charge of one gate

The two directional logarithmic derivatives give nonnegative individual
contributions. The polynomial multiplier replaces their denominators by
complementary factors of the two partial derivatives of the input.
-/

noncomputable section

namespace ER.Program

open MvPolynomial DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E]

structure MixedPair (H U V : MvPolynomial (Fin 2) k) : Prop where
  hx : U ∣ pderiv 1 H
  hy : V ∣ pderiv 0 H
  nx : ¬ U ∣ pderiv 0 H
  ny : ¬ V ∣ pderiv 1 H
  iu : Irreducible U
  iv : Irreducible V
  du : ∀ i, U.degreeOf i ≠ 0
  dv : ∀ i, V.degreeOf i ≠ 0

/-- A polynomial quotient used only when divisibility is known. -/
private def quotientFactor (P Q : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 2) k := by
  classical
  exact if h : Q ∣ P then Classical.choose h else 0

private theorem quotientFactor_mul {P Q : MvPolynomial (Fin 2) k} (h : Q ∣ P) :
    Q * quotientFactor P Q = P := by
  classical
  unfold quotientFactor
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).symm

def mixedMultiplier (H U V : MvPolynomial (Fin 2) k) : MvPolynomial (Fin 2) k :=
  (quotientFactor (pderiv 1 H) U * pderiv 0 U) *
    (quotientFactor (pderiv 0 H) V * pderiv 1 V)

def slotCharge (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (U V : MvPolynomial (Fin 2) k) (x : Fin 2 → E) (u : Rate) : ℤ :=
  (u.α + w O (aeval x U) - w O (aeval x (pderiv 0 U))) +
    (u.β + w O (aeval x V) - w O (aeval x (pderiv 1 V)))

variable {H U V : MvPolynomial (Fin 2) k}
variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
variable {x y : Fin 2 → E} {u v : Rate}

theorem MixedPair.multiplier_mul (h : MixedPair H U V) :
    U * V * mixedMultiplier H U V = (pderiv 1 H * pderiv 0 U) * (pderiv 0 H * pderiv 1 V) := by
  unfold mixedMultiplier
  conv_rhs => rw [← quotientFactor_mul h.hx, ← quotientFactor_mul h.hy]
  ring

theorem charge_comm (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (M : MvPolynomial (Fin 2) k) (n : ℕ) (x y : Fin 2 → E) (u v : Rate) :
    charge O M n x y u v = charge O M n y x v u := by
  unfold charge Rate.cost
  rw [add_comm (u.forward v), add_comm (w O (aeval x M))]

theorem w_aeval_nonpos (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hx : ∀ i, x i ∈ O) (M : MvPolynomial (Fin 2) k) :
    w O (aeval x M) ≤ 0 := by
  rw [w_nonpos_iff]
  induction M using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hk a
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | mul_X f i hf => rw [map_mul, aeval_X]; exact mul_mem hf (hx i)

/-- A single gate pays four when the first slot has both logarithmic
slopes at least one and both opposite partial derivatives are units. -/
theorem four_le_charge (M : MvPolynomial (Fin 2) k)
    (hk : ∀ c : k, algebraMap k E c ∈ O) (hx : ∀ i, x i ∈ O) (hy : ∀ i, y i ∈ O)
    (hα : 1 ≤ u.α) (hβ : 1 ≤ u.β) (hA : v.A = 0) (hB : v.B = 0) :
    4 ≤ charge O M 2 x y u v := by
  have ha := w_aeval_nonpos hk hx M
  have hb := w_aeval_nonpos hk hy M
  unfold charge Rate.cost Rate.forward
  norm_num
  omega

theorem four_le_charge_rev (M : MvPolynomial (Fin 2) k)
    (hk : ∀ c : k, algebraMap k E c ∈ O) (hx : ∀ i, x i ∈ O) (hy : ∀ i, y i ∈ O)
    (hα : 1 ≤ v.α) (hβ : 1 ≤ v.β) (hA : u.A = 0) (hB : u.B = 0) :
    4 ≤ charge O M 2 x y u v := by
  rw [charge_comm]
  exact four_le_charge M hk hy hx hα hβ hA hB

variable [CharZero k]

theorem MixedPair.multiplier_ne_zero (h : MixedPair H U V) (hH : ∀ i, H.degreeOf i ≠ 0) :
    mixedMultiplier H U V ≠ 0 := by
  apply right_ne_zero_of_mul (a := U * V)
  rw [h.multiplier_mul]
  exact mul_ne_zero
    (mul_ne_zero (pderiv_ne_zero_of_degreeOf (hH 1)) (pderiv_ne_zero_of_degreeOf (h.du 0)))
    (mul_ne_zero (pderiv_ne_zero_of_degreeOf (hH 0)) (pderiv_ne_zero_of_degreeOf (h.dv 1)))

theorem MixedPair.slotCharge_left_nonneg (h : MixedPair H U V) (hx : FullRate O H x u) :
    0 ≤ u.α + w O (aeval x U) - w O (aeval x (pderiv 0 U)) := by
  have hd := pderiv_ne_zero_of_degreeOf (h.du 0)
  have ht := hx.mx.le U hd
  rw [w_div O (eval_ne_of_indep hx.hi hd) (eval_ne_of_indep hx.hi h.iu.ne_zero)] at ht
  omega

theorem MixedPair.slotCharge_right_nonneg (h : MixedPair H U V) (hx : FullRate O H x u) :
    0 ≤ u.β + w O (aeval x V) - w O (aeval x (pderiv 1 V)) := by
  have hd := pderiv_ne_zero_of_degreeOf (h.dv 1)
  have ht := hx.my.le V hd
  rw [w_div O (eval_ne_of_indep hx.hi hd) (eval_ne_of_indep hx.hi h.iv.ne_zero)] at ht
  omega

theorem MixedPair.slotCharge_nonneg (h : MixedPair H U V) (hx : FullRate O H x u) :
    0 ≤ slotCharge O U V x u :=
  add_nonneg (h.slotCharge_left_nonneg hx) (h.slotCharge_right_nonneg hx)

/-- The weight identity for one slot follows from a product equality, so
there is no choice of a representative for a rational function here. -/
theorem MixedPair.slotCharge_add_weight (h : MixedPair H U V) (hx : FullRate O H x u) :
    slotCharge O U V x u + w O (aeval x (mixedMultiplier H U V)) =
      u.α + u.β + u.A + u.B := by
  have hnU := eval_ne_of_indep hx.hi h.iu.ne_zero
  have hnV := eval_ne_of_indep hx.hi h.iv.ne_zero
  have hnU' := eval_ne_of_indep hx.hi (pderiv_ne_zero_of_degreeOf (h.du 0))
  have hnV' := eval_ne_of_indep hx.hi (pderiv_ne_zero_of_degreeOf (h.dv 1))
  have he := congrArg (aeval x) h.multiplier_mul
  simp only [map_mul] at he
  have hn₁ := mul_ne_zero hx.ny hnU'
  have hn₂ := mul_ne_zero hx.nx hnV'
  have hn : aeval x (mixedMultiplier H U V) ≠ 0 := by
    apply right_ne_zero_of_mul (a := aeval x U * aeval x V)
    rw [he]
    exact mul_ne_zero hn₁ hn₂
  have hw := congrArg (w O) he
  rw [w_mul O (mul_ne_zero hnU hnV) hn, w_mul O hnU hnV, w_mul O hn₁ hn₂,
    w_mul O hx.ny hnU', w_mul O hx.nx hnV', hx.wx, hx.wy] at hw
  unfold slotCharge
  omega

/-- Combine the two directional bounds at one gate. -/
theorem MixedPair.slotCharge_add_le (h : MixedPair H U V) (hx : FullRate O H x u)
    (hy : FullRate O H y v) :
    slotCharge O U V x u + slotCharge O U V y v ≤
      charge O (mixedMultiplier H U V) 2 x y u v := by
  have hw := h.slotCharge_add_weight hx
  have hw' := h.slotCharge_add_weight hy
  unfold charge Rate.cost Rate.forward
  norm_num
  omega

theorem MixedPair.charge_nonneg (h : MixedPair H U V) (hx : FullRate O H x u)
    (hy : FullRate O H y v) :
    0 ≤ charge O (mixedMultiplier H U V) 2 x y u v :=
  (add_nonneg (h.slotCharge_nonneg hx) (h.slotCharge_nonneg hy)).trans
    (h.slotCharge_add_le hx hy)

end ER.Program
