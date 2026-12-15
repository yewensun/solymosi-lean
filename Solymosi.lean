import ElekesRonyai
import Solymosi.Forms
import Solymosi.TwoSet
import Solymosi.LinearGT
import Solymosi.Flip
import Solymosi.Reduction
import Solymosi.Corollaries
import Solymosi.Counter

/-!
# Near-quadratic expansion on the diagonal

This module supplies the arithmetic and geometric theorems and assembles
the three separated cases with the Elekes–Rónyai bound. All the public
results below are unconditional.
-/

namespace Solymosi
open ER.Project04
open scoped Pointwise

theorem nonlinearSum : NonlinearSum :=
  nonlinearSum_of_geometry w823025.w765667 limitGT restrictGT strictAbsoluteGT

theorem product : Product :=
  product_of_geometry w823025.w765667 limitGT restrictGT strictAbsoluteGT

theorem linearSum : LinearSum :=
  linearSum_of_flip w823025.w765667 limitGT restrictGT (flipGT strictAbsoluteGT)

theorem diagonal : Diagonal :=
  diagonal_of_cases ER.numberFieldER nonlinearSum linearSum product

theorem numberField : DiagonalOver.{0} := diagonal.over
theorem rational : RationalDiagonal := diagonal.rational
theorem ruzsa : Ruzsa.{0} := nonlinearSum.ruzsa
theorem integerRuzsa : IntegerRuzsa := nonlinearSum.integerRuzsa

theorem descent {K : Type} [Field K] [CharZero K] [Algebra K ℂ] (F : MvPolynomial (Fin 2) K) :
    Exceptional (MvPolynomial.map (algebraMap K ℂ) F) ↔ ExceptionalOver F :=
  exceptional_map_iff F

theorem solymosi :
  ∀ d l : ℕ, 0 < d → 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ F : MvPolynomial (Fin 2) ℂ, F.totalDegree ≤ d →
      ¬ ((∃ (P : Polynomial ℂ) (a b : ℂ), ∀ x y : ℂ,
          MvPolynomial.eval ![x,y] F = P.eval (a * x + b * y)) ∨
         (∃ (P : Polynomial ℂ) (a b : ℂ) (r s : ℕ), 0 < r ∧ 0 < s ∧ ∀ x y : ℂ,
          MvPolynomial.eval ![x,y] F = P.eval ((x + a)^r * (y + b)^s))) →
    ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ l →
    ∀ A : Finset ℂ, (∀ x ∈ A, x ∈ K) → 0 < A.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A ×ˢ A).image (fun z => MvPolynomial.eval ![z.1,z.2] F)).card : ℝ) := by
  intro d l hd hl ε hε
  obtain ⟨c,hc,H⟩ := diagonal d l hd hl ε hε
  refine ⟨c,hc,?_⟩
  intro F hf hn K hK hk A ha hp
  exact H F hf hn A ⟨K,hK,hk,ha,ha⟩ hp

theorem sums :
  ∀ d l : ℕ, 0 < d → 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ u v : Polynomial ℂ, u.natDegree ≤ d → v.natDegree ≤ d →
    2 ≤ u.natDegree → 2 ≤ v.natDegree →
    ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ l →
    ∀ A B : Finset ℂ, (∀ x ∈ A, x ∈ K) → (∀ y ∈ B, y ∈ K) →
    0 < A.card → A.card = B.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A ×ˢ B).image (fun z => u.eval z.1 + v.eval z.2)).card : ℝ) := by
  intro d l hd hl ε hε
  obtain ⟨c,hc,H⟩ := nonlinearSum d l hd hl ε hε
  refine ⟨c,hc,?_⟩
  intro u v du dv hu hv K hK hk A B ha hb hp he
  exact H u v du dv hu hv A B ⟨K,hK,hk,ha,hb⟩ hp he

theorem products :
  ∀ d l : ℕ, 0 < d → 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ u v : Polynomial ℂ, u.natDegree ≤ d → v.natDegree ≤ d →
    0 < u.natDegree → 0 < v.natDegree →
    ((∃ a b : ℂ, a ≠ b ∧ u.eval a = 0 ∧ u.eval b = 0) ∨
     (∃ a b : ℂ, a ≠ b ∧ v.eval a = 0 ∧ v.eval b = 0)) →
    ∀ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K → Module.finrank ℚ K ≤ l →
    ∀ A B : Finset ℂ, (∀ x ∈ A, x ∈ K) → (∀ y ∈ B, y ∈ K) →
    0 < A.card → A.card = B.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A ×ˢ B).image (fun z => u.eval z.1 * v.eval z.2)).card : ℝ) := by
  intro d l hd hl ε hε
  obtain ⟨c,hc,H⟩ := product.either_factor d l hd hl ε hε
  refine ⟨c,hc,?_⟩
  intro u v du dv hu hv hr K hK hk A B ha hb hp he
  exact H u v du dv hu hv hr A B ⟨K,hK,hk,ha,hb⟩ hp he

end Solymosi
