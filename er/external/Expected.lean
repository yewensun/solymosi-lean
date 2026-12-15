import Mathlib

/-!
An independent statement of Theorem 1.1. This file imports neither ER
nor the arithmetic project. The last step of the replay checks a term
with exactly this type in the kernel.
-/

def ExpectedNumberFieldBound : Prop :=
  ∀ d l : ℕ, 0 < d → 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
  ∀ f : MvPolynomial (Fin 2) ℂ, f.totalDegree ≤ d →
    ¬ ((∃ p u v : Polynomial ℂ, ∀ x y : ℂ,
        MvPolynomial.eval ![x,y] f = p.eval (u.eval x + v.eval y)) ∨
       (∃ p u v : Polynomial ℂ, ∀ x y : ℂ,
        MvPolynomial.eval ![x,y] f = p.eval (u.eval x * v.eval y))) →
  ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ l →
  ∀ A B : Finset ℂ, (∀ x ∈ A, x ∈ K) → (∀ y ∈ B, y ∈ K) →
    0 < A.card → A.card = B.card →
    c * (A.card : ℝ) ^ (2 - ε) ≤
      (((A ×ˢ B).image (fun z => MvPolynomial.eval ![z.1,z.2] f)).card : ℝ)
