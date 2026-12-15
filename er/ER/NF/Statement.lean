import ER.GenericOrientation

/-!
# The number-field theorem of Elekes-Ronyai.tex, Theorem 1.1

A number field inside the complex numbers is represented by a finite
intermediate field of the extension of the rationals by the complex
numbers. Neither its discriminant nor the heights of its elements enter
the statement. The coefficients of the polynomial are arbitrary complex
numbers, and both forbidden representations are tested over the complex numbers.
-/
namespace ER
namespace NF

abbrev Poly := CPoly
abbrev Special := ComplexSpecial
abbrev Indecomp := ComplexIndecomp

noncomputable def table (F : Poly) (x y : ℂ) : ℂ := MvPolynomial.eval ![x,y] F

noncomputable def imageSize (F : Poly) (A B : Finset ℂ) : ℕ :=
  ((A ×ˢ B).image (fun p => table F p.1 p.2)).card

noncomputable abbrev swapPoly (F : Poly) := flipOver F
noncomputable def orientation (t : Bool) (F : Poly) := if t then swapPoly F else F

/-- The two input sets lie in a single number field of degree at most l. -/
def Inputs (l : ℕ) (A B : Finset ℂ) : Prop :=
  ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ Module.finrank ℚ K ≤ l ∧
    (∀ a ∈ A, a ∈ K) ∧ (∀ b ∈ B, b ∈ K)

variable {l l' : ℕ} {A B A' B' : Finset ℂ}

theorem Inputs.swap (h : Inputs l A B) : Inputs l B A := by
  obtain ⟨K,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨K,h₁,h₂,h₄,h₃⟩

theorem Inputs.mono (h : Inputs l A B) (he : l ≤ l') : Inputs l' A B := by
  obtain ⟨K,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨K,h₁,h₂.trans he,h₃,h₄⟩

theorem Inputs.subset (h : Inputs l A B) (ha : A' ⊆ A) (hb : B' ⊆ B) : Inputs l A' B' := by
  obtain ⟨K,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨K,h₁,h₂,fun a ha' => h₃ _ (ha ha'),fun b hb' => h₄ _ (hb hb')⟩

end NF

/-- The lower bound is uniform in the field, the polynomial and the sets. -/
def NumberFieldER : Prop :=
  ∀ d l : ℕ, 0 < d → 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ F : MvPolynomial (Fin 2) ℂ, F.totalDegree ≤ d → ¬ ComplexSpecial F →
    ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ l →
    ∀ A B : Finset ℂ, (∀ a ∈ A, a ∈ K) → (∀ b ∈ B, b ∈ K) →
      0 < A.card → A.card = B.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A ×ˢ B).image (fun z => MvPolynomial.eval ![z.1,z.2] F)).card : ℝ)

end ER
