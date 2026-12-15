import Mathlib

/-!
# Affine equivalence of a polynomial family away from zero

Each input is translated and rescaled by a signed power of the
parameter. The output has one fixed translation, one nonzero scalar
and a signed power of the same parameter. The identity holds in every
field extension of the coefficient field.
-/

namespace ER

variable {k : Type} [Field k]

structure AffineFamily (W : MvPolynomial (Fin 2) k)
    (P : MvPolynomial (Fin 2) (Polynomial k)) where
  α : k
  β : k
  γ : k
  scale : k
  r : ℤ
  s : ℤ
  D : ℤ
  ne : scale ≠ 0
  eval : ∀ (L : Type) [Field L] [Algebra k L] (t x y : L), t ≠ 0 →
    MvPolynomial.aeval ![algebraMap k L α + t ^ r * x,algebraMap k L β + t ^ s * y] W =
      algebraMap k L γ + t ^ D * algebraMap k L scale *
        MvPolynomial.eval ![x,y] (MvPolynomial.map (Polynomial.aeval t).toRingHom P)

end ER
