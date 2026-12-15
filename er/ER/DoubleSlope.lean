import ER.DoubleFactor

/-!
# Root depths and the vertical logarithmic derivative

Each root difference is a polynomial divided by a power of Y. Testing
that quotient gives the depth of one root. Distinct constant roots cannot
simultaneously have positive depth at a unit value of the monomial.
-/

noncomputable section
namespace ER.TwoRoot

open MvPolynomial DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {a b d m n : ℕ} {c f : k} {x : Fin 2 → E}
variable {O : ValuationSubring E} [IsDiscreteValuationRing O]

private theorem log_div (D : Derivation k E E) {P Q : E} (hp : P ≠ 0) (hq : Q ≠ 0) :
    D P / P - D Q / Q = D (P / Q) / (P / Q) := by
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

variable [CharZero k]

private theorem diff_slope (hk : ∀ t : k, algebraMap k E t ∈ O)
    (hi : AlgebraicIndependent k x) {β : ℤ} (hm : Slope.Maximal (k := k) O x 1 β)
    (hbd : b ≠ d) (hc : ratio b d x - algebraMap k E c ≠ 0) :
    w O (ratio b d x) - w O (x 1) - w O (ratio b d x - algebraMap k E c) ≤ β := by
  let P : MvPolynomial (Fin 2) k := X 0 * X 1 ^ b - C c * X 1 ^ d
  let Q : MvPolynomial (Fin 2) k := X 1 ^ d
  have hp : aeval x P = (ratio b d x - algebraMap k E c) * x 1 ^ d := by
    simpa [P] using (factor_eq b d (algebraMap k E c) (hi.ne_zero 1))
  have hq : aeval x Q = x 1 ^ d := by simp [Q]
  have hy := hi.ne_zero 1
  have hq' := pow_ne_zero d hy
  have hnP : aeval x P ≠ 0 := hp.symm ▸ (mul_ne_zero hc hq')
  have hnQ : aeval x Q ≠ 0 := hq.symm ▸ hq'
  obtain ⟨D, hD⟩ := Slope.extend_pderiv hi 1
  have h₀ : D (x 0) = 0 := by simpa using hD (X 0)
  have h₁ : D (x 1) = 1 := by simpa using hD (X 1)
  let A : k := (((b : ℤ) - d : ℤ) : k)
  have hA : A ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast hbd))
  have ha : algebraMap k E A ≠ 0 := (map_ne_zero_iff _ (algebraMap k E).injective).mpr hA
  have hz : D (ratio b d x) = algebraMap k E A * ratio b d x / x 1 := by
    rw [ratio, D.leibniz, D.leibniz_zpow, h₀, h₁, zpow_sub_one₀ hy]
    simp only [smul_eq_mul, zsmul_eq_mul, A, map_intCast]
    ring
  have he : aeval x (pderiv 1 P) / aeval x P - aeval x (pderiv 1 Q) / aeval x Q =
      algebraMap k E A * ratio b d x / x 1 / (ratio b d x - algebraMap k E c) := by
    rw [← hD, ← hD, log_div D hnP hnQ, hp, hq, mul_div_cancel_right₀ _ hq',
      map_sub, D.map_algebraMap, sub_zero, hz]
  have hn := mul_ne_zero ha (ratio_ne_zero b d hi)
  have ht := hm.rational_le P Q (by rw [he]; exact div_ne_zero (div_ne_zero hn hy) hc)
  rw [he, w_div O (div_ne_zero hn hy) hc, w_div O hn hy,
    w_mul O ha (ratio_ne_zero b d hi), w_const O hk, zero_add] at ht
  exact ht

theorem Data.depth_slope (h : Data a b d m n c f) (hk : ∀ t : k, algebraMap k E t ∈ O)
    (hi : AlgebraicIndependent k x) {β : ℤ} (hm : Slope.Maximal (k := k) O x 1 β)
    (ht : w O (ratio b d x) = 0) :
    depth O b d (algebraMap k E c) (algebraMap k E f) x ≤ β + w O (x 1) := by
  obtain ⟨hc,hf⟩ := h.diff_ne_zero hi
  have h₁ := diff_slope hk hi hm h.hbd hc
  have h₂ := diff_slope hk hi hm h.hbd hf
  have he : (ratio b d x - algebraMap k E c) - (ratio b d x - algebraMap k E f) =
      algebraMap k E (f - c) := by rw [map_sub]; ring
  have hn : algebraMap k E (f - c) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k E).injective).mpr (sub_ne_zero.mpr h.hcf.symm)
  have hl := w_sub_le O (he.symm ▸ hn)
  rw [he, w_const O hk] at hl
  change max (w O (ratio b d x)) 0 - w O (ratio b d x - algebraMap k E c) +
    (max (w O (ratio b d x)) 0 - w O (ratio b d x - algebraMap k E f)) ≤ _
  omega

end ER.TwoRoot
