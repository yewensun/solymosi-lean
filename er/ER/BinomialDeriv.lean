import ER.LogSlope
import ER.OneValuation

/-!
# Partial derivatives of a binomial on the torus

Differentiate the Laurent expression in independent coordinates. Factoring
the same monomial out of both derivatives leaves one constant coefficient
and one affine expression in the torus monomial.
-/
namespace ER.OneRoot

open MvPolynomial

variable {k E : Type} [Field k] [Field E] [Algebra k E]
    {H : MvPolynomial (Fin 2) k} {x : Fin 2 → E} {B s : ℤ} {e : ℕ} {c : k}

private theorem derive_binomial (D : Derivation k E E) {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0) (he : 0 < e) (B s : ℤ) (c : k) :
    let z := Valued.monomial 1 s a b
    let M := a ^ (e-1) * b ^ (B-1) * (z - algebraMap k E c) ^ (e-1)
    D (Valued.binomial 1 (e:ℤ) B s (algebraMap k E c) a b) =
      algebraMap k E (-(e:k) * c) * M * b * D a +
      M * a * (algebraMap k E ((B + (e:ℤ)*s : ℤ):k) * z -
        algebraMap k E ((B:k) * c)) * D b := by
  let z := Valued.monomial 1 s a b
  have hz : D z = -z * a⁻¹ * D a + (s:E) * z * b⁻¹ * D b := by
    unfold z Valued.monomial
    rw [zpow_neg_one, D.leibniz, D.leibniz_zpow, D.leibniz_inv, zpow_sub_one₀ hb]
    simp only [smul_eq_mul, zsmul_eq_mul]
    ring
  simp only [Valued.binomial, mul_one, zpow_natCast]
  rw [D.leibniz, D.leibniz_pow, map_sub, hz, D.map_algebraMap, sub_zero,
    D.leibniz, D.leibniz_zpow, D.leibniz_pow]
  simp only [smul_eq_mul, zsmul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_neg, map_natCast,
    map_intCast, Int.cast_add, Int.cast_mul, Int.cast_natCast, zpow_sub_one₀ hb B]
  rw [← pow_sub_one_mul he.ne' a, ← pow_sub_one_mul he.ne' (z - algebraMap k E c)]
  unfold z
  field_simp
  ring

/-- The two partials share a factor even when the Laurent exponent `s` is
negative and the binomial difference vanishes. -/
theorem binomial_partials [CharZero k] (hx : AlgebraicIndependent k x) (he : 0 < e)
    (h : aeval x H = Valued.binomial 1 (e:ℤ) B s (algebraMap k E c) (x 0) (x 1)) :
    let z := Valued.monomial 1 s (x 0) (x 1)
    let M := x 0 ^ (e-1) * x 1 ^ (B-1) * (z - algebraMap k E c) ^ (e-1)
    aeval x (pderiv 0 H) = algebraMap k E (-(e:k) * c) * M * x 1 ∧
    aeval x (pderiv 1 H) = M * x 0 * (algebraMap k E ((B + (e:ℤ)*s : ℤ):k) * z -
      algebraMap k E ((B:k) * c)) := by
  dsimp only
  constructor
  · obtain ⟨D, hD⟩ := Slope.extend_pderiv hx 0
    have hx₀ : D (x 0) = 1 := by simpa using hD (X 0)
    have hx₁ : D (x 1) = 0 := by simpa using hD (X 1)
    rw [← hD, h, derive_binomial D (hx.ne_zero 0) (hx.ne_zero 1) he B s c]
    simp only [hx₀, hx₁, mul_one, mul_zero, add_zero]
  · obtain ⟨D, hD⟩ := Slope.extend_pderiv hx 1
    have hx₀ : D (x 0) = 0 := by simpa using hD (X 0)
    have hx₁ : D (x 1) = 1 := by simpa using hD (X 1)
    rw [← hD, h, derive_binomial D (hx.ne_zero 0) (hx.ne_zero 1) he B s c]
    simp only [hx₀, hx₁, mul_one, mul_zero, zero_add]

end ER.OneRoot
