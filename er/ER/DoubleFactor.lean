import ER.DoubleModel
import ER.GridCharge
import ER.OneValuation

/-!
# Polynomial multiplier and root depths for a two-root slot

Both root differences have the same power of the vertical coordinate as
denominator. Keeping the polynomial factors separate makes the multiplier
valid for either sign of the difference between the exponents.
-/

noncomputable section
namespace ER.TwoRoot

open MvPolynomial DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {a b d m n : ℕ} {c f : k} {x : Fin 2 → E}

def ratio (b d : ℕ) (x : Fin 2 → E) : E := x 0 * x 1 ^ ((b : ℤ) - d)

def depth (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (b d : ℕ) (c f : E) (x : Fin 2 → E) : ℤ :=
  OneRoot.Valued.excess (normalized O) c (ratio b d x) +
    OneRoot.Valued.excess (normalized O) f (ratio b d x)

def multiplier (a b d m n : ℕ) (c f : k) : MvPolynomial (Fin 2) k :=
  X 1 ^ (a + b + d - 1) * (X 0 * X 1 ^ b - C c * X 1 ^ d) ^ (m - 1) *
    (X 0 * X 1 ^ b - C f * X 1 ^ d) ^ (n - 1)

theorem ratio_ne_zero (b d : ℕ) (hi : AlgebraicIndependent k x) : ratio b d x ≠ 0 :=
  mul_ne_zero (hi.ne_zero 0) (zpow_ne_zero _ (hi.ne_zero 1))

theorem w_ratio (O : ValuationSubring E) [IsDiscreteValuationRing O] (b d : ℕ)
    (hi : AlgebraicIndependent k x) :
    w O (ratio b d x) = w O (x 0) + ((b : ℤ) - d) * w O (x 1) := by
  rw [ratio, w_mul O (hi.ne_zero 0) (zpow_ne_zero _ (hi.ne_zero 1)), w_zpow]

theorem factor_eq (b d : ℕ) (c : E) (hy : x 1 ≠ 0) :
    x 0 * x 1 ^ b - c * x 1 ^ d = (ratio b d x - c) * x 1 ^ d := by
  rw [ratio, zpow_sub₀ hy, zpow_natCast, zpow_natCast, sub_mul, mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ hy)]

private theorem factor_ne (b d : ℕ) {c : k} (hc : c ≠ 0) :
    (X 0 * X 1 ^ b - C c * X 1 ^ d : MvPolynomial (Fin 2) k) ≠ 0 := by
  intro h
  have he := congrArg (eval ![(0 : k), 1]) h
  simp [hc] at he

theorem Data.multiplier_ne_zero (h : Data a b d m n c f) : multiplier a b d m n c f ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (factor_ne b d h.hc)))
    (pow_ne_zero _ (factor_ne b d h.hf))

theorem Data.diff_ne_zero (h : Data a b d m n c f) (hi : AlgebraicIndependent k x) :
    ratio b d x - algebraMap k E c ≠ 0 ∧ ratio b d x - algebraMap k E f ≠ 0 := by
  have hn {u : k} (hu : u ≠ 0) : ratio b d x - algebraMap k E u ≠ 0 := by
    have he := Program.eval_ne_of_indep hi (factor_ne b d hu)
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, aeval_C,
      factor_eq b d _ (hi.ne_zero 1)] at he
    exact left_ne_zero_of_mul he
  exact ⟨hn h.hc, hn h.hf⟩

theorem aeval_multiplier (a b d m n : ℕ) (c f : k) (x : Fin 2 → E) :
    aeval x (multiplier a b d m n c f) =
      x 1 ^ (a + b + d - 1) *
        (x 0 * x 1 ^ b - algebraMap k E c * x 1 ^ d) ^ (m - 1) *
        (x 0 * x 1 ^ b - algebraMap k E f * x 1 ^ d) ^ (n - 1) := by
  simp [multiplier]

end ER.TwoRoot
