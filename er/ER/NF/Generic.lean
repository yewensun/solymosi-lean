import ER.NF.Statement
import ER.Generic

/-!
# Coefficient families for complex polynomials

Index coefficients in the same finite exponent box used by the generic
polynomial over a field of germs. No restriction is made on the coefficient
field of the input polynomials inside the complex numbers.
-/

namespace ER.NF

open Filter

noncomputable def coefficients (d : ℕ) (F : Poly) (a : Exponents d) : ℂ :=
  F.coeff (Finsupp.equivFunOnFinite.symm fun j => (a j).val)

lemma coefficients_injective {d : ℕ} {F G : Poly} (hF : F.totalDegree ≤ d)
    (hG : G.totalDegree ≤ d) (he : coefficients d F = coefficients d G) : F = G := by
  apply MvPolynomial.ext
  intro s
  by_cases hs : ∀ j, s j ≤ d
  · let a : Exponents d := fun j => ⟨s j, Nat.lt_succ_of_le (hs j)⟩
    have hv : Finsupp.equivFunOnFinite.symm (fun j => (a j).val) = s := by
      apply Finsupp.equivFunOnFinite.injective
      rw [Equiv.apply_symm_apply]
      rfl
    simpa only [coefficients,hv] using congrFun he a
  push Not at hs
  obtain ⟨j,hj⟩ := hs
  have hz (P : Poly) (hP : P.totalDegree ≤ d) : P.coeff s = 0 := by
    by_contra h
    have hmem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr h
    exact (not_le.mpr hj) ((MvPolynomial.le_degreeOf_of_mem_support j hmem).trans
      ((MvPolynomial.degreeOf_le_totalDegree P j).trans hP))
  rw [hz F hF,hz G hG]

/-- The irreducible coefficient locus and eventual avoidance of every
fixed proper algebraic subset of that locus. -/
def GenericFamily (d : ℕ) (F : ℕ → Poly) : Prop :=
  (MvPolynomial.vanishingIdeal ℂ (Set.range (coefficients d ∘ F))).IsPrime ∧
  ∀ P : MvPolynomial (Exponents d) ℂ,
    (∀ i, MvPolynomial.eval (coefficients d (F i)) P = 0) ∨
      ∀ᶠ i in atTop, MvPolynomial.eval (coefficients d (F i)) P ≠ 0

end ER.NF
