import ER.GridCharge
import ER.BinomialModel

/-!
# Logarithmic tests for a binomial slot

Multiplication by the negative part of the vertical exponent clears the
denominator in each test. Thus both tests use ordinary polynomial slopes,
even when the monomial has a negative vertical exponent.
-/

noncomputable section
namespace ER.OneRoot

open MvPolynomial DiscreteOrder Program

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {B s : ℤ} {e : ℕ} {c : k} {x : Fin 2 → E}

private def slotFactor (s : ℤ) (a b : k) : MvPolynomial (Fin 2) k :=
  C a * X 1 ^ s.toNat - C b * X 0 * X 1 ^ (-s).toNat

private theorem slotFactor_eval (a b : k) (s : ℤ) (h₀ : x 0 ≠ 0) (h₁ : x 1 ≠ 0) :
    aeval x (slotFactor s a b) = x 0 * x 1 ^ (-s).toNat *
      (algebraMap k E a * Valued.monomial 1 s (x 0) (x 1) - algebraMap k E b) := by
  have he : x 1 ^ s.toNat = x 1 ^ (-s).toNat * x 1 ^ s := by
    rw [← zpow_natCast, ← zpow_natCast (x 1) (-s).toNat, ← zpow_add₀ h₁]
    congr 1
    omega
  simp only [slotFactor, map_sub, map_mul, aeval_C, map_pow, aeval_X, Valued.monomial, zpow_neg_one]
  rw [he]
  field_simp

private theorem slotFactor_ne (s : ℤ) {a : k} (ha : a ≠ 0) (b : k) :
    slotFactor s a b ≠ 0 := by
  intro h
  have he := congrArg (eval ![(0:k), 1]) h
  simp [slotFactor, ha] at he

private theorem slotFactor_partial (a b : k) (s : ℤ) (x : Fin 2 → E) :
    aeval x (pderiv 0 (slotFactor s a b)) = -(algebraMap k E b * x 1 ^ (-s).toNat) := by
  simp [slotFactor, mul_comm]

/-- The remaining power of Y after clearing all the binomials at the slot. -/
private def residual (e : ℕ) (B s : ℤ) : ℤ :=
  B - 1 - ((-s).toNat : ℤ) * ((e - 1 : ℕ) : ℤ)

private theorem residual_nonneg (hB : 0 < B) (hb : 0 < B + (e : ℤ) * s) :
    0 ≤ residual e B s := by
  unfold residual
  by_cases hs : 0 ≤ s
  · rw [Int.toNat_of_nonpos (neg_nonpos.mpr hs)]
    simp
    omega
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ -s)]
  have ht : (((e - 1 : ℕ) : ℤ)) ≤ (e : ℤ) := by omega
  nlinarith only [hb, mul_le_mul_of_nonneg_left ht (by omega : 0 ≤ -s)]

/-- A single polynomial multiplier for both directions of the slope. -/
def binomialMultiplier (e : ℕ) (B s : ℤ) (c : k) : MvPolynomial (Fin 2) k :=
  X 1 ^ (residual e B s).toNat * slotFactor s 1 c ^ (e - 1)

theorem binomialMultiplier_ne_zero (e : ℕ) (B s : ℤ) (c : k) :
    binomialMultiplier e B s c ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (slotFactor_ne s one_ne_zero c))

theorem binomialMultiplier_eval (hB : 0 < B) (hb : 0 < B + (e : ℤ) * s)
    (c : k) (h₀ : x 0 ≠ 0) (h₁ : x 1 ≠ 0) :
    aeval x (binomialMultiplier e B s c) = x 0 ^ (e-1) * x 1 ^ (B-1) *
      (Valued.monomial 1 s (x 0) (x 1) - algebraMap k E c) ^ (e-1) := by
  have he : x 1 ^ (residual e B s).toNat * (x 1 ^ (-s).toNat) ^ (e-1) =
      x 1 ^ (B-1) := by
    rw [← pow_mul, ← pow_add, ← zpow_natCast, Int.natCast_add, Int.natCast_mul,
      Int.toNat_of_nonneg (residual_nonneg hB hb)]
    unfold residual
    rw [sub_add_cancel]
  simp only [binomialMultiplier, map_mul, map_pow, aeval_X, slotFactor_eval _ _ _ h₀ h₁,
    map_one, one_mul, mul_pow]
  rw [← he]
  ring

variable {O : ValuationSubring E} [IsDiscreteValuationRing O]

private theorem slotFactor_slope (hk : ∀ t : k, algebraMap k E t ∈ O)
    {α : ℤ} (hm : Slope.Maximal (k := k) O x 0 α) (hi : AlgebraicIndependent k x)
    (s : ℤ) {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 ≤ α + w O (x 0) +
      w O (algebraMap k E a * Valued.monomial 1 s (x 0) (x 1) - algebraMap k E b) := by
  have h₀ := hi.ne_zero 0
  have h₁ := hi.ne_zero 1
  have ht := pow_ne_zero (-s).toNat h₁
  have hn : algebraMap k E b ≠ 0 := (map_ne_zero_iff _ (algebraMap k E).injective).mpr hb
  have hp : aeval x (pderiv 0 (slotFactor s a b)) ≠ 0 := by
    rw [slotFactor_partial]
    exact neg_ne_zero.mpr (mul_ne_zero hn ht)
  have hd := hm.le (slotFactor s a b) (fun h => hp (by rw [h, map_zero]))
  have hq := eval_ne_of_indep hi (slotFactor_ne s ha b)
  rw [w_div O hp hq, slotFactor_partial, w_neg, w_mul O hn ht, w_const O hk,
    slotFactor_eval a b s h₀ h₁] at hd
  rw [slotFactor_eval a b s h₀ h₁] at hq
  rw [w_mul O (mul_ne_zero h₀ ht) (right_ne_zero_of_mul hq), w_mul O h₀ ht] at hd
  omega

/-- The polynomial tests at two distinct roots cannot both have a loss.
At a pole of the monomial both linear factors have the same weight as the
monomial, and the coordinate test alone suffices. -/
theorem slot_slope_le (hk : ∀ t : k, algebraMap k E t ∈ O)
    {α : ℤ} (hm : Slope.Maximal (k := k) O x 0 α) (hi : AlgebraicIndependent k x)
    (s : ℤ) {a b c : k} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hac : a * c ≠ b)
    (hf : Valued.monomial 1 s (x 0) (x 1) - algebraMap k E c ≠ 0) :
    slotCost O s (algebraMap k E c) (x 0) (x 1) ≤ α + w O (x 0) +
      w O (algebraMap k E a * Valued.monomial 1 s (x 0) (x 1) - algebraMap k E b) := by
  let z := Valued.monomial 1 s (x 0) (x 1)
  let f := z - algebraMap k E c
  let g := algebraMap k E a * z - algebraMap k E b
  change max (w O z) 0 + (max (w O z) 0 - w O f) ≤ α + w O (x 0) + w O g
  have hA : algebraMap k E a ≠ 0 := (map_ne_zero_iff _ (algebraMap k E).injective).mpr ha
  by_cases hz : 0 < w O z
  · have hn : z ≠ 0 := by intro h; simp [h] at hz
    have hwf : w O f = w O z := by
      exact w_sub_eq_of_gt O hn (by rw [w_const O hk]; exact hz)
    have hwg : w O g = w O z := by
      have h₁ := w_mul O hA hn
      rw [w_const O hk, zero_add] at h₁
      unfold g
      rw [w_sub_eq_of_gt O (mul_ne_zero hA hn) (by rw [w_const O hk, h₁]; exact hz), h₁]
    have hcoord := hm.coord
    omega
  have h₁ : 0 ≤ α + w O (x 0) + w O f := by
    simpa only [map_one, one_mul] using slotFactor_slope hk hm hi s one_ne_zero hc
  have h₂ : 0 ≤ α + w O (x 0) + w O g := slotFactor_slope hk hm hi s ha hb
  have he : g - algebraMap k E a * f = algebraMap k E (a * c - b) := by
    unfold f g
    rw [map_sub, map_mul]
    ring
  have hn : g - algebraMap k E a * f ≠ 0 := by
    rw [he]
    exact (map_ne_zero_iff _ (algebraMap k E).injective).mpr (sub_ne_zero.mpr hac)
  have hl := w_sub_le O hn
  rw [he, w_const O hk, w_mul O hA (show f ≠ 0 from hf), w_const O hk] at hl
  omega

end ER.OneRoot
