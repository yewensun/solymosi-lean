import Mathlib

namespace ER

open Filter MvPolynomial

/-- The polynomial relations of a generic point over the field of germs
are exactly those holding on all moving points of the family. -/
def LimitGeneric {I : Type} (U : Ultrafilter I) {N : ℕ}
    (Z : I → Set (Fin N → ℂ)) {E : Type} [Field E]
    [Algebra (Germ (U : Filter I) ℂ) E] (ξ : Fin N → E) : Prop :=
  ∀ P : MvPolynomial (Fin N) (Germ (U : Filter I) ℂ), aeval ξ P = 0 ↔
    ∀ x : I → Fin N → ℂ, (∀ᶠ i in (U : Filter I), x i ∈ Z i) →
      eval (fun j => (Germ.ofFun (fun i => x i j) : Germ (U : Filter I) ℂ)) P = 0

end ER
