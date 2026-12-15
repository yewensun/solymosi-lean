import ER.BinomialDeriv
import ER.BinomialSlot

/-!
# Local charges of a one-root model

Both partials have a common polynomial factor. Removing its weight from
the second partial leaves precisely the monomial and affine factor tested
by the first logarithmic slope. The two directed maxima then pay for the
two slots of each gate.
-/

noncomputable section
namespace ER.OneRoot

open MvPolynomial DiscreteOrder Program

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {H : MvPolynomial (Fin 2) k} {e : ℕ} {B s : ℤ} {c : k}
variable {x y : Fin 2 → E} {u v : Rate}

theorem Model.multiplier_ne_zero (_h : Model H e B s c) :
    binomialMultiplier e B s c ≠ 0 :=
  binomialMultiplier_ne_zero e B s c

theorem Model.diff_ne_zero (h : Model H e B s c) (hi : AlgebraicIndependent k x) :
    Valued.monomial 1 s (x 0) (x 1) - algebraMap k E c ≠ 0 :=
  (Valued.nonzero_slot (by norm_num : (0 : ℤ) < 1)
    (show (0 : ℤ) < e by exact_mod_cast h.he) h.hB (h.nonzero hi)).2.2

variable [CharZero k]

theorem Model.partials (h : Model H e B s c) (hi : AlgebraicIndependent k x) :
    aeval x (pderiv 0 H) =
      algebraMap k E (-(e:k) * c) * aeval x (binomialMultiplier e B s c) * x 1 ∧
    aeval x (pderiv 1 H) =
      aeval x (binomialMultiplier e B s c) * x 0 *
        (algebraMap k E ((B + (e:ℤ)*s : ℤ):k) * Valued.monomial 1 s (x 0) (x 1) -
          algebraMap k E ((B:k) * c)) := by
  rw [binomialMultiplier_eval h.hB h.hb c (hi.ne_zero 0) (hi.ne_zero 1)]
  exact binomial_partials hi h.he (h.eval hi)

variable {O : ValuationSubring E} [IsDiscreteValuationRing O]

theorem Model.slot_le (h : Model H e B s c) (hk : ∀ t : k, algebraMap k E t ∈ O)
    (hx : FullRate O H x u) :
    slotCost O s (algebraMap k E c) (x 0) (x 1) ≤
      u.α + u.B - w O (aeval x (binomialMultiplier e B s c)) := by
  have ha : ((B + (e:ℤ)*s : ℤ):k) ≠ 0 := Int.cast_ne_zero.mpr h.hb.ne'
  have hb : (B:k) * c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr h.hB.ne') h.hc
  have hac : ((B + (e:ℤ)*s : ℤ):k) * c ≠ (B:k) * c := by
    intro he
    have he' : B + (e:ℤ)*s = B := Int.cast_injective (α := k) (mul_right_cancel₀ h.hc he)
    exact mul_ne_zero (Int.ofNat_ne_zero.mpr h.he.ne') h.hs (by omega)
  have ht := slot_slope_le hk hx.mx hx.hi s ha hb h.hc hac (h.diff_ne_zero hx.hi)
  have hn := hx.ny
  have hw := hx.wy
  rw [(h.partials hx.hi).2] at hn hw
  rw [w_mul O (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    w_mul O (eval_ne_of_indep hx.hi h.multiplier_ne_zero) (hx.hi.ne_zero 0)] at hw
  omega

/-- Unit coordinates and no excess yield a unit first partial. -/
theorem Model.partial_unit (h : Model H e B s c) (hk : ∀ t : k, algebraMap k E t ∈ O)
    (hx : FullRate O H x u) (h₀ : w O (x 0) = 0) (h₁ : w O (x 1) = 0)
    (hz : w O (Valued.monomial 1 s (x 0) (x 1) - algebraMap k E c) = 0) :
    u.A = 0 := by
  have hn := hx.nx
  rw [(h.partials hx.hi).1] at hn
  have hm := left_ne_zero_of_mul hn
  rw [← hx.wx, (h.partials hx.hi).1, w_mul O hm (hx.hi.ne_zero 1),
    w_mul O (left_ne_zero_of_mul hm) (right_ne_zero_of_mul hm), w_const O hk,
    binomialMultiplier_eval h.hB h.hb c (hx.hi.ne_zero 0) (hx.hi.ne_zero 1)]
  have h₁' := zpow_ne_zero (B - 1) (hx.hi.ne_zero 1)
  have h₀' := pow_ne_zero (e - 1) (hx.hi.ne_zero 0)
  rw [w_mul O (mul_ne_zero h₀' h₁') (pow_ne_zero _ (h.diff_ne_zero hx.hi)),
    w_mul O h₀' h₁', w_pow, w_zpow, w_pow, h₀, h₁, hz]
  simp

theorem Model.charge_le (h : Model H e B s c) (hk : ∀ t : k, algebraMap k E t ∈ O)
    (hx : FullRate O H x u) (hy : FullRate O H y v) :
    slotCost O s (algebraMap k E c) (x 0) (x 1) +
      slotCost O s (algebraMap k E c) (y 0) (y 1) ≤
        charge O (binomialMultiplier e B s c) 1 x y u v := by
  have h₁ := h.slot_le hk hx
  have h₂ := h.slot_le hk hy
  unfold charge Rate.cost Rate.forward
  norm_num
  omega

theorem Model.gridCharge_le (h : Model H e B s c) (hk : ∀ t : k, algebraMap k E t ∈ O)
    {a b m : ℕ} {g : Program a b m} {z : Fin (size a b m) → E}
    {r : Fin m → Bool → Rate}
    (hu : ∀ i t, FullRate O H (g.pairAt z i t) (r i t)) (i : Fin m) :
    slotCost O s (algebraMap k E c) (g.pairAt z i true 0) (g.pairAt z i true 1) +
      slotCost O s (algebraMap k E c) (g.pairAt z i false 0) (g.pairAt z i false 1) ≤
        g.gridCharge O (binomialMultiplier e B s c) 1 z r i :=
  h.charge_le hk (hu i true) (hu i false)

end ER.OneRoot
