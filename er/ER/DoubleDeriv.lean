import ER.LogSlope
import ER.DoubleModel

/-!
# Partial derivatives of the two-root initial polynomial

Multiply derivatives by the second coordinate before differentiating the
powers. This also covers zero exponents on each monomial. The weighted
relation between the two roots cancels the constant in the first partial.
-/
namespace ER.TwoRoot

open MvPolynomial

variable {k E : Type} [Field k] [Field E] [Algebra k E]
    {a b d m n : ℕ} {c f : k} {x : Fin 2 → E}

private theorem scaled_pow (D : Derivation k E E) (y : E) (a : ℕ) :
    y * D (y ^ a) = (a:E) * y ^ a * D y := by
  rw [D.leibniz_pow]
  cases a with
  | zero => simp
  | succ a =>
    rw [Nat.succ_sub_one, nsmul_eq_mul, smul_eq_mul, pow_succ]
    ring

private theorem scaled_product (D : Derivation k E E) (y U V : E)
    (a : ℕ) (hm : 0 < m) (hn : 0 < n) :
    y * D (y ^ a * U ^ m * V ^ n) =
      y ^ a * U ^ (m-1) * V ^ (n-1) *
        ((a:E) * D y * U * V + (m:E) * (y * D U) * V + (n:E) * U * (y * D V)) := by
  rw [D.leibniz, D.leibniz, D.leibniz_pow U, D.leibniz_pow V,
    ← pow_sub_one_mul hm.ne' U, ← pow_sub_one_mul hn.ne' V]
  simp only [nsmul_eq_mul, smul_eq_mul]
  linear_combination U ^ (m-1) * U * V ^ (n-1) * V * scaled_pow D y a

private theorem scaled_factor (D : Derivation k E E) (c : k) {X Y z : E}
    (hz : X * Y ^ b = z * Y ^ d) :
    Y * D (X * Y ^ b - algebraMap k E c * Y ^ d) =
      Y ^ b * Y * D X + Y ^ d * ((b:E) * z - (d:E) * algebraMap k E c) * D Y := by
  rw [map_sub, D.leibniz, D.leibniz, D.map_algebraMap]
  simp only [smul_eq_mul]
  linear_combination X * scaled_pow D Y b - algebraMap k E c * scaled_pow D Y d +
    (b:E) * D Y * hz

private theorem combine (a b d m n c f z t r Y p q U V : E)
    (hu : U = r * (z-c)) (hv : V = r * (z-f)) (hrel : m*f + n*c = 0) :
    a * q * U * V + m * (t * Y * p + r * (b*z - d*c) * q) * V +
        n * U * (t * Y * p + r * (b*z - d*f) * q) =
      t * r * Y * ((m+n) * z) * p +
        r * r * ((a+(m+n)*d) * (z-c) * (z-f) - (d-b)*(m+n)*z^2) * q := by
  rw [hu, hv]
  linear_combination (r*r*(d-b)*z*q - t*r*Y*p) * hrel

private theorem scaled_derivative (h : Data a b d m n c f)
    (D : Derivation k E E) (X Y : E) (hy : Y ≠ 0) :
    let p := (d:ℤ) - b
    let z := X * Y ^ (-p)
    let U := X * Y ^ b - algebraMap k E c * Y ^ d
    let V := X * Y ^ b - algebraMap k E f * Y ^ d
    let M := Y ^ (a+b+d-1) * U ^ (m-1) * V ^ (n-1)
    D (Y ^ a * U ^ m * V ^ n) =
      M * Y * (algebraMap k E ((m:k)+n) * z) * D X +
      M * Y ^ p * (algebraMap k E (((a+(m+n)*d:ℕ):k)) * (z - algebraMap k E c) *
        (z - algebraMap k E f) - algebraMap k E ((p:k) * ((m:k)+n)) * z ^ 2) * D Y := by
  intro p z U V M
  have hy' : Y ^ b * Y ^ p = Y ^ d := by
    unfold p
    rw [zpow_sub₀ hy, zpow_natCast, zpow_natCast]
    field_simp
  have hz : X * Y ^ b = z * Y ^ d := by
    unfold z
    rw [← hy', zpow_neg]
    have hp := zpow_ne_zero p hy
    field_simp
  have hu : U = Y ^ d * (z - algebraMap k E c) := by unfold U; rw [hz]; ring
  have hv : V = Y ^ d * (z - algebraMap k E f) := by unfold V; rw [hz]; ring
  have hr := congrArg (algebraMap k E) h.hrel
  simp only [map_add, map_mul, map_natCast, map_zero] at hr
  have hM : M * Y = Y ^ a * Y ^ b * Y ^ d * U ^ (m-1) * V ^ (n-1) := by
    have hne : a+b+d ≠ 0 := by have := h.hbd; omega
    unfold M
    rw [mul_right_comm, mul_right_comm (Y ^ (a+b+d-1)), pow_sub_one_mul hne, pow_add, pow_add]
  apply mul_left_cancel₀ hy
  rw [scaled_product D Y U V a h.hm h.hn, scaled_factor D c hz, scaled_factor D f hz,
    combine (a:E) b d m n _ _ z (Y ^ b) (Y ^ d) Y (D X) (D Y) U V hu hv hr]
  have hcast : (p:E) = (d:E) - b := by simp [p]
  simp only [map_add, map_mul, map_natCast, map_intCast, hcast,
    Nat.cast_add, Nat.cast_mul]
  rw [mul_add Y, ← mul_assoc Y, ← mul_assoc Y, ← mul_assoc Y, mul_comm Y M, hM,
    ← mul_assoc Y, ← mul_assoc Y, ← mul_assoc Y, mul_comm Y M, hM]
  linear_combination -(Y ^ a * Y ^ d * U ^ (m-1) * V ^ (n-1) *
    (((a:E)+(m+n)*(d:E)) * (z - algebraMap k E c) * (z - algebraMap k E f) -
    ((d:E)-b)*(m+n)*z^2) * D Y) * hy'

/-- Factoring the common monomial leaves a linear and a quadratic expression
in the transformed coordinate. -/
theorem Data.partials_raw [CharZero k] (h : Data a b d m n c f)
    (hx : AlgebraicIndependent k x) :
    let p := (d:ℤ) - b
    let z := x 0 * x 1 ^ (-p)
    let M := x 1 ^ (a+b+d-1) * (x 0 * x 1 ^ b - algebraMap k E c * x 1 ^ d) ^ (m-1) *
      (x 0 * x 1 ^ b - algebraMap k E f * x 1 ^ d) ^ (n-1)
    aeval x (pderiv 0 (initial a b d m n c f)) = M * x 1 * (algebraMap k E ((m:k)+n) * z) ∧
    aeval x (pderiv 1 (initial a b d m n c f)) =
      M * x 1 ^ p * (algebraMap k E (((a+(m+n)*d:ℕ):k)) * (z - algebraMap k E c) *
        (z - algebraMap k E f) - algebraMap k E ((p:k) * ((m:k)+n)) * z ^ 2) := by
  dsimp only
  constructor
  · obtain ⟨D, hD⟩ := Slope.extend_pderiv hx 0
    have hx₀ : D (x 0) = 1 := by simpa using hD (X 0)
    have hx₁ : D (x 1) = 0 := by simpa using hD (X 1)
    rw [← hD]
    simp only [initial, map_mul, map_pow, map_sub, aeval_X, aeval_C]
    rw [scaled_derivative h D (x 0) (x 1) (hx.ne_zero 1)]
    simp only [hx₀,hx₁,mul_one,mul_zero,add_zero,map_mul]
  · obtain ⟨D, hD⟩ := Slope.extend_pderiv hx 1
    have hx₀ : D (x 0) = 0 := by simpa using hD (X 0)
    have hx₁ : D (x 1) = 1 := by simpa using hD (X 1)
    rw [← hD]
    simp only [initial, map_mul, map_pow, map_sub, aeval_X, aeval_C]
    rw [scaled_derivative h D (x 0) (x 1) (hx.ne_zero 1)]
    simp only [hx₀,hx₁,mul_one,mul_zero,zero_add,map_mul]

end ER.TwoRoot
