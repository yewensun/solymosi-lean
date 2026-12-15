import ER.GenericPolynomial
import ER.RectangleRank
import ER.SeparatedBalanced
import ER.SeparatedStrict

/-!
# A separated derivative quotient forces a special form

We work over every characteristic-zero field. After clearing denominators
the equation is S(x) T(y) F_x = U(x) V(y) F_y. The degree comparisons
in the two variables are either both strict or both equalities. Strict
comparisons give the additive case. Equality gives the multiplicative case.
No outer indecomposability or splitting-field hypothesis is required.
-/

namespace ER.Separated

open MvPolynomial (pderiv)
open Polynomial

section Field

variable {K : Type} [Field K] [CharZero K] {F : Biv K}

/-- Both derivatives of a nonspecial polynomial are nonzero. -/
theorem partial_ne (h : ¬ SpecialOver F) (i : Fin 2) : pderiv i F ≠ 0 :=
  fun hz => not_special_degreeOf_ne_zero h i (degree_zero_of_pderiv_zero i hz)

/-- The principal classification statement, including the case where
one partial derivative vanishes. -/
theorem special_of_separates (h : Separates F) : SpecialOver F := by
  by_contra hn
  have hf := partial_ne hn 0
  obtain ⟨S,U,V,T,hs,hu,hv,ht,he⟩ := from_separates h hf
  apply hn
  rcases (he.degree_le hs ht hf).eq_or_lt with h₁ | h₁
  · exact Or.inr (he.multiplicative_case hs ht hf h₁)
  · have hy : pderiv 0 (flip F) ≠ 0 := by
      rw [flip_Xderiv]
      exact fun hz => partial_ne hn 1 (flip_injective (hz.trans (map_zero flip).symm))
    have h₂ : V.natDegree < T.natDegree + 1 := by
      apply lt_of_le_of_ne (he.flip_eq.degree_le hv hu hy)
      intro hbal
      exact h₁.ne (he.flip_eq.other_balanced hv hu hy hbal)
    exact Or.inl (he.additive_case hs ht hf h₁ h₂)

theorem nonseparated (h : ¬ SpecialOver F) : ¬ Separates F :=
  fun hs => h (special_of_separates hs)

end Field

section Normed

variable {K : Type} [NontriviallyNormedField K] [CharZero K] {F : Biv K}

/-- The precise nonseparation input of the rectangular rank calculation. -/
theorem not_rationallySeparated (h : ¬ SpecialOver F) :
    ¬ RectangleRank.RationallySeparated (pderiv 0 F) (pderiv 1 F) :=
  nonseparated h

/-- Nonspeciality alone suffices for the rectangular full rank witness.
An arbitrary nonzero polynomial Q can specify the open chart at each slot. -/
theorem rectangle_witness (h : ¬ SpecialOver F)
    (Q : Biv K) (hq : Q ≠ 0) (m n : ℕ) :
    ∃ x : Fin (m+2) → K, ∃ y : Fin (n+2) → K,
      (∀ i j, RectangleRank.value (pderiv 0 F) (x i) (y j) ≠ 0 ∧
        RectangleRank.value (pderiv 1 F) (x i) (y j) ≠ 0 ∧
        RectangleRank.value Q (x i) (y j) ≠ 0) ∧
      (∀ g e, RectangleRank.gateAlong (RectangleRank.value F) x y g e 0 = 0) ∧
      (RectangleRank.jacobian (RectangleRank.value F) x y).rank = (m+2) * (n+2) :=
  RectangleRank.nonseparated_witness F Q (partial_ne h 0) (partial_ne h 1)
    (not_rationallySeparated h) hq m n

end Normed

end ER.Separated
