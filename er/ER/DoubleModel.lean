import Mathlib

/-!
# The two-root initial polynomial in Form II

Both factors use the same pair of powers of the second variable.
Their two distinct nonzero coefficients satisfy the weighted relation
coming from the first-coordinate derivative at zero.
-/

namespace ER.TwoRoot

open MvPolynomial

variable {k : Type} [Field k]

/-- The polynomial in flipped coordinates, including the case of negative slope. -/
noncomputable def initial (a b d m n : ℕ) (c f : k) : MvPolynomial (Fin 2) k :=
  X 1 ^ a * (X 0 * X 1 ^ b - C c * X 1 ^ d) ^ m *
    (X 0 * X 1 ^ b - C f * X 1 ^ d) ^ n

/-- Numerical data for the two distinct roots and the two multiplicities. -/
structure Data (a b d m n : ℕ) (c f : k) : Prop where
  hc : c ≠ 0
  hf : f ≠ 0
  hcf : c ≠ f
  hm : 0 < m
  hn : 0 < n
  hmn : m ≠ n
  hbd : b ≠ d
  hD : 0 < a + (m + n) * d
  hrel : (m : k) * f + (n : k) * c = 0

theorem aeval_initial {E : Type} [Field E] [Algebra k E] (a b d m n : ℕ) (c f : k) (x y : E) :
    aeval ![x,y] (initial a b d m n c f) =
      y ^ a * (x * y ^ b - algebraMap k E c * y ^ d) ^ m *
        (x * y ^ b - algebraMap k E f * y ^ d) ^ n := by
  simp [initial]

theorem eval_initial (a b d m n : ℕ) (c f x y : k) :
    eval ![x,y] (initial a b d m n c f) =
      y ^ a * (x * y ^ b - c * y ^ d) ^ m * (x * y ^ b - f * y ^ d) ^ n := by
  simp [initial]

end ER.TwoRoot
