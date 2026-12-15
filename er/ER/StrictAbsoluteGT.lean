import ER.AbsoluteGT

/-!
# From strict vanishing along the poles to a uniform exponent

Use an arbitrary valuation overring in which infinitesimal changes of value
relative to a given pole become units. No bound on the pole orders is needed.
-/

namespace ER
open UniformBombieriLang.BirationalTypes IntermediateField

namespace AbsoluteFrame

variable {k E : Type} [Field k] [Field E] [Algebra k E] {n l : ℕ}

/-- The same integral coordinates certify regularity and, at any divisor
where a listed generator has a pole, strict vanishing. -/
def StrictBound (O : ValuationSubring E) (D : Fin n → Derivation k E E)
    (m : ℕ) (G : E) (f : Fin l → E) : Prop :=
  ∃ u : Fin n → O,
    O.valuation G ≤ O.valuation (Matrix.of fun i j => D i (u j : E)).det ^ m ∧
    (1 < height O f →
      O.valuation G < O.valuation (Matrix.of fun i j => D i (u j : E)).det ^ m)

end AbsoluteFrame

/-- Strict vanishing on the pole locus suffices. -/
def StrictAbsoluteGT : Prop :=
  ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E]
    (A : Type) [Field A] [Algebra k A] [Algebra A E] [IsScalarTower k A E]
    (n l m : ℕ) (z : Fin n → E)
    (D : Fin n → Derivation k E E) (f : Fin l → E) (G : E),
    (⊤ : IntermediateField k E).FG → IsTranscendenceBasis k z →
    (Matrix.of fun i j => D i (z j)) = 1 →
    Algebra.IsAlgebraic (adjoin A (Set.range f)) E →
    0 < m → G ≠ 0 →
    (∀ O : ValuationSubring E, IsDiscreteValuationRing O →
      (∀ a : A, algebraMap A E a ∈ O) → AbsoluteFrame.Divisorial k n O →
      AbsoluteFrame.StrictBound O D m G f) →
    GeneralType A E

end ER
