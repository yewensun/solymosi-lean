import ER.SeparatedDegree

/-!
# Data for degeneration of Form I

The variables are interchanged so the coefficients depend on the second
coordinate. The polynomial V includes the translation of the first
coordinate. When e = 1 the output translation may change as well.
-/

namespace ER.FormILimit

open Polynomial ER.Separated

variable {k : Type} [Field k]

structure Prepared (W : MvPolynomial (Fin 2) k) (e : ℕ) where
  α : k
  β : k
  γ : k
  A : k[X]
  U : k[X]
  V : k[X]
  he : 0 < e
  hA : A ≠ 0
  hU : U ≠ 0
  hV : V ≠ 0
  hW : W = MvPolynomial.C γ + yp A * (yp U * (MvPolynomial.X 0 - MvPolynomial.C β) + yp V)^e
  hB : 0 < A.rootMultiplicity α + e * U.rootMultiplicity α
  hD : 0 < A.rootMultiplicity α + e * V.rootMultiplicity α
  hs : V.rootMultiplicity α ≠ U.rootMultiplicity α

/-- The initial polynomial, valid for either sign of d − b. -/
noncomputable def initial (a b d e : ℕ) (c : k) : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 1 ^ a *
    (MvPolynomial.X 1 ^ d - MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1 ^ b)^e

end ER.FormILimit
