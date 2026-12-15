import ER.AltWiring
import ER.VertexProjection
import ER.BoundaryGT

/-! Alternating wire orientations for a linear and a nonlinear summand. -/
namespace Solymosi

open ER.Program MvPolynomial UniformBombieriLang.BirationalTypes

def FlipGT : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {K L s a b m : ℕ} [NeZero s] (D : ER.Alternating.Grid.Layout K L s a b m),
    L < s → ∀ q : Polynomial k, 2 ≤ q.natDegree →
    ∀ (E : Type) [Field E] [Algebra k E] (x : Vertex a b m → E),
      (∀ i, aeval x (D.g.vertexPoly (fun i =>
        if (D.e i).val.1.2 % 2 = 0 then X 0 + Polynomial.aeval (X 1 : MvPolynomial (Fin 2) k) q
        else X 1 + Polynomial.aeval (X 0 : MvPolynomial (Fin 2) k) q) i) = 0) →
      IntermediateField.adjoin k (Set.range x) = ⊤ →
      AlgebraicIndependent k (D.g.cutProjection (D.g.trajectory x)) →
      (∀ j, Transcendental k (x j)) →
      GeneralType (boundaryField k (D.g.trajectory x)) E

end Solymosi
