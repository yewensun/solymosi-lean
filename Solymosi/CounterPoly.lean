import Solymosi.Statement

/-! The counterexample's polynomial has degree two and belongs to neither
exceptional family, even over the complex numbers. -/

namespace Solymosi.Counter

open MvPolynomial

noncomputable def poly : MvPolynomial (Fin 2) ℂ := X 0 ^ 2 + X 1

theorem eval_poly (x y : ℂ) : eval ![x,y] poly = x ^ 2 + y := by
  simp [poly]

theorem degree : poly.totalDegree = 2 := by
  unfold poly
  rw [totalDegree_add_eq_left_of_totalDegree_lt, totalDegree_X_pow]
  simp [totalDegree_X_pow]

/-- The points (b,-a) and (-b,a) are on the same level of aX+bY. -/
private theorem not_linear (g : ℂ → ℂ) (a b : ℂ)
    (h : ∀ x y : ℂ, x ^ 2 + y = g (a * x + b * y)) : False := by
  have he : b ^ 2 + -a = (-b) ^ 2 + a := by
    rw [h, h, show a * b + b * -a = a * -b + b * a by ring]
  have ha : a = 0 := by linear_combination -he / 2
  subst a
  have h₀ := h 0 0
  have h₁ := h 1 0
  simp at h₀ h₁
  exact zero_ne_one (h₀.trans h₁.symm)

/-- Every shifted-power product is constant on the line X=-a. -/
private theorem not_product (g : ℂ → ℂ) (a b : ℂ) (m n : ℕ) (hm : 0 < m)
    (h : ∀ x y : ℂ, x ^ 2 + y = g ((x + a) ^ m * (y + b) ^ n)) : False := by
  have he : (-a) ^ 2 + 0 = (-a) ^ 2 + 1 := by
    rw [h, h]
    simp [zero_pow hm.ne']
  exact zero_ne_one (add_left_cancel he)

theorem notExceptional : ¬ Exceptional poly := by
  rintro (⟨P, a, b, h⟩ | ⟨P, a, b, m, n, hm, _, h⟩)
  · exact not_linear P.eval a b (by simpa only [eval_poly] using h)
  · exact not_product P.eval a b m n hm (by simpa only [eval_poly] using h)

end Solymosi.Counter
