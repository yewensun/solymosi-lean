import ER.NF.Statement

namespace Solymosi
open MvPolynomial
variable {k : Type} [Field k]

noncomputable def addPoly (u v : Polynomial k) : MvPolynomial (Fin 2) k :=
  Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) u +
  Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) v

noncomputable def mulPoly (u v : Polynomial k) : MvPolynomial (Fin 2) k :=
  Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) u *
  Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) v

end Solymosi
