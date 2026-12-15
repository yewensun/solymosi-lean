import ER.SeparatedSecond

/-!
# Coefficient data for the second row family

The original polynomial is transposed. Its linear factors use two
distinct signed constants u and v, proportional to m and −n.
-/

namespace ER.FormIILimit

open Polynomial ER.Separated

variable {k : Type} [Field k]

structure Prepared (W : MvPolynomial (Fin 2) k) where
  R : k[X]
  D : k[X]
  P : k[X]
  γ : k
  κ : k
  u : k
  v : k
  m : ℕ
  n : ℕ
  hR : R ≠ 0
  hD : D ≠ 0
  hP : P ≠ 0
  hu : u ≠ 0
  hv : v ≠ 0
  huv : u ≠ v
  hm : 0 < m
  hn : 0 < n
  hmn : m ≠ n
  hrel : (m : k)*v + (n : k)*u = 0
  hp : 0 < R.natDegree + (m + n)*P.natDegree
  hnc : ∀ c : k, P ≠ C c * D
  hW : W = MvPolynomial.C κ +
    yp R * (yp D * (MvPolynomial.X 0 - MvPolynomial.C γ) - MvPolynomial.C u * yp P)^m *
      (yp D * (MvPolynomial.X 0 - MvPolynomial.C γ) - MvPolynomial.C v * yp P)^n

end ER.FormIILimit
