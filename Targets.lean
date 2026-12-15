import Mathlib

/-! Independent statements of the results. This file uses only Mathlib.
The final replay checks the compiled proof terms against these types. -/
namespace Targets
open scoped Pointwise

def Diagonal : Prop :=
  ∀ d l : ℕ, 0 < d → 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ F : MvPolynomial (Fin 2) ℂ, F.totalDegree ≤ d →
      ¬ ((∃ (P : Polynomial ℂ) (a b : ℂ), ∀ x y : ℂ,
          MvPolynomial.eval ![x,y] F = P.eval (a * x + b * y)) ∨
         (∃ (P : Polynomial ℂ) (a b : ℂ) (r s : ℕ), 0 < r ∧ 0 < s ∧ ∀ x y : ℂ,
          MvPolynomial.eval ![x,y] F = P.eval ((x + a)^r * (y + b)^s))) →
    ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ l →
    ∀ A : Finset ℂ, (∀ x ∈ A, x ∈ K) → 0 < A.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A ×ˢ A).image (fun z => MvPolynomial.eval ![z.1,z.2] F)).card : ℝ)

def Sums : Prop :=
  ∀ d l : ℕ, 0 < d → 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ u v : Polynomial ℂ, u.natDegree ≤ d → v.natDegree ≤ d →
    2 ≤ u.natDegree → 2 ≤ v.natDegree →
    ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ l →
    ∀ A B : Finset ℂ, (∀ x ∈ A, x ∈ K) → (∀ y ∈ B, y ∈ K) →
    0 < A.card → A.card = B.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A ×ˢ B).image (fun z => u.eval z.1 + v.eval z.2)).card : ℝ)

def Products : Prop :=
  ∀ d l : ℕ, 0 < d → 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ u v : Polynomial ℂ, u.natDegree ≤ d → v.natDegree ≤ d →
    0 < u.natDegree → 0 < v.natDegree →
    ((∃ a b : ℂ, a ≠ b ∧ u.eval a = 0 ∧ u.eval b = 0) ∨
     (∃ a b : ℂ, a ≠ b ∧ v.eval a = 0 ∧ v.eval b = 0)) →
    ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ l →
    ∀ A B : Finset ℂ, (∀ x ∈ A, x ∈ K) → (∀ y ∈ B, y ∈ K) →
    0 < A.card → A.card = B.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A ×ˢ B).image (fun z => u.eval z.1 * v.eval z.2)).card : ℝ)

def Squares : Prop :=
  ∀ l : ℕ, 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K], Module.finrank ℚ K ≤ l →
    ∀ E : Finset K, 0 < E.card → (∀ x ∈ E, IsSquare x) →
      c * (E.card : ℝ) ^ (2 - ε) ≤ ((E + E).card : ℝ) ∧
      c * (E.card : ℝ) ^ (2 - ε) ≤ ((E - E).card : ℝ)

def IntegerSquares : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ E : Finset ℤ, 0 < E.card → (∀ x ∈ E, IsSquare x) →
      c * (E.card : ℝ) ^ (2 - ε) ≤ ((E + E).card : ℝ) ∧
      c * (E.card : ℝ) ^ (2 - ε) ≤ ((E - E).card : ℝ)

def Obstruction : Prop :=
  ∀ R : ℕ, ∃ n : ℕ, R < n ∧ ∃ A B : Finset ℤ, A.card = n ∧ B.card = n ∧
    (((A ×ˢ B).image (fun z => z.1^2 + z.2)).card : ℝ) ≤ 65 * (n : ℝ)^(7/4 : ℝ)

def Exceptional {K : Type} [Field K] (F : MvPolynomial (Fin 2) K) : Prop :=
  (∃ (g : Polynomial K) (a b : K), ∀ x y : K,
    MvPolynomial.eval ![x,y] F = g.eval (a * x + b * y)) ∨
  (∃ (g : Polynomial K) (a b : K) (r s : ℕ), 0 < r ∧ 0 < s ∧ ∀ x y : K,
    MvPolynomial.eval ![x,y] F = g.eval ((x + a)^r * (y + b)^s))

def Descent : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [Algebra K ℂ] (F : MvPolynomial (Fin 2) K),
    Exceptional (MvPolynomial.map (algebraMap K ℂ) F) ↔ Exceptional F

def Rational : Prop :=
  ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ F : MvPolynomial (Fin 2) ℚ, F.totalDegree ≤ d → ¬ Exceptional F →
    ∀ A : Finset ℚ, 0 < A.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A ×ˢ A).image (fun z => MvPolynomial.eval ![z.1,z.2] F)).card : ℝ)

def Nonexceptional : Prop :=
  ¬ Exceptional (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)

def DegreeTwo : Prop :=
  (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).totalDegree = 2

def LinearForm : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [Algebra K ℂ] (F : MvPolynomial (Fin 2) K),
    (∃ (g : Polynomial ℂ) (a b : ℂ), ∀ x y : ℂ,
      MvPolynomial.eval ![x,y] (MvPolynomial.map (algebraMap K ℂ) F) =
        g.eval (a * x + b * y)) ↔
    (∃ (g : Polynomial K) (a b : K), ∀ x y : K,
      MvPolynomial.eval ![x,y] F = g.eval (a * x + b * y))

def ShiftedPowers : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] [Algebra K ℂ] (F : MvPolynomial (Fin 2) K),
    (∃ (g : Polynomial ℂ) (a b : ℂ) (r s : ℕ), 0 < r ∧ 0 < s ∧ ∀ x y : ℂ,
      MvPolynomial.eval ![x,y] (MvPolynomial.map (algebraMap K ℂ) F) =
        g.eval ((x + a)^r * (y + b)^s)) ↔
    (∃ (g : Polynomial K) (a b : K) (r s : ℕ), 0 < r ∧ 0 < s ∧ ∀ x y : K,
      MvPolynomial.eval ![x,y] F = g.eval ((x + a)^r * (y + b)^s))

end Targets
