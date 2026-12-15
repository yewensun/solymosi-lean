import ER.NF.Statement

/-! Exact statements of the three expansion estimates and the diagonal theorem. -/
namespace Solymosi
open ER.NF

def Exceptional (F : MvPolynomial (Fin 2) ℂ) : Prop :=
  (∃ (P : Polynomial ℂ) (a b : ℂ), ∀ x y : ℂ,
    MvPolynomial.eval ![x,y] F = P.eval (a * x + b * y)) ∨
  (∃ (P : Polynomial ℂ) (a b : ℂ) (r s : ℕ), 0 < r ∧ 0 < s ∧ ∀ x y : ℂ,
    MvPolynomial.eval ![x,y] F = P.eval ((x + a)^r * (y + b)^s))

def Diagonal : Prop :=
  ∀ d l : ℕ, 0 < d → 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ F : MvPolynomial (Fin 2) ℂ, F.totalDegree ≤ d → ¬ Exceptional F →
    ∀ A : Finset ℂ, Inputs l A A → 0 < A.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤ (imageSize F A A : ℝ)

def NonlinearSum : Prop :=
  ∀ d l : ℕ, 0 < d → 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ u v : Polynomial ℂ, u.natDegree ≤ d → v.natDegree ≤ d →
    2 ≤ u.natDegree → 2 ≤ v.natDegree →
    ∀ A B : Finset ℂ, Inputs l A B → 0 < A.card → A.card = B.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A ×ˢ B).image (fun z => u.eval z.1 + v.eval z.2)).card : ℝ)

def LinearSum : Prop :=
  ∀ d l : ℕ, 0 < d → 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ q : Polynomial ℂ, q.natDegree ≤ d → 2 ≤ q.natDegree →
    ∀ A : Finset ℂ, Inputs l A A → 0 < A.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A ×ˢ A).image (fun z => z.1 + q.eval z.2)).card : ℝ)

def TwoRoots (u : Polynomial ℂ) : Prop :=
  ∃ a b : ℂ, a ≠ b ∧ u.eval a = 0 ∧ u.eval b = 0

def Product : Prop :=
  ∀ d l : ℕ, 0 < d → 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ u v : Polynomial ℂ, u.natDegree ≤ d → v.natDegree ≤ d →
    0 < u.natDegree → 0 < v.natDegree → TwoRoots u →
    ∀ A B : Finset ℂ, Inputs l A B → 0 < A.card → A.card = B.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A ×ˢ B).image (fun z => u.eval z.1 * v.eval z.2)).card : ℝ)

end Solymosi
