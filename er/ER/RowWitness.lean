import ER.MovingRowGT
import ER.RelativeGT

/-!
# A general-type geometric component of a generic row collision
All arguments use the ground field of the two independent parameters.
-/
namespace ER
open IntermediateField UniformBombieriLang.BirationalTypes MvPolynomial

def DescendGT : Prop :=
  ∀ (k F L K : Type) [Field k] [CharZero k] [Field F] [Field L] [Field K]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]
    (j : K →ₐ[k] L), (⊤ : IntermediateField k K).FG →
      adjoin F (Set.range j) = ⊤ → Algebra.trdeg F L = Algebra.trdeg k K →
      GeneralType F L → GeneralType k K

variable {k : Type} [Field k]

def RowWitness (H : MvPolynomial (Fin 2) k) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L] (x y : L),
    AlgebraicIndependent k ![x,y] →
    ∃ (E : Type) (_ : Field E) (_ : Algebra L E) (_ : Algebra k E) (_ : IsScalarTower k L E)
      (z w : E), aeval ![algebraMap L E x,z] H = aeval ![algebraMap L E y,w] H ∧
      Transcendental L z ∧ adjoin L ({z,w} : Set E) = ⊤ ∧ GeneralType L E

def PlaneMatching (H : MvPolynomial (Fin 2) k) : Prop :=
  ∀ (L E M : Type) [Field L] [Field E] [Field M] [Algebra k L] [Algebra L E] [Algebra L M]
    [Algebra k E] [Algebra k M] [IsScalarTower k L E] [IsScalarTower k L M]
    (x y : L) (z w : E) (z' w' : M),
    AlgebraicIndependent k ![x,y] →
    aeval ![algebraMap L E x,z] H = aeval ![algebraMap L E y,w] H →
    aeval ![algebraMap L M x,z'] H = aeval ![algebraMap L M y,w'] H →
    Transcendental L z → Transcendental L z' →
    let T := adjoin k ({x,y} : Set L)
    let P := adjoin T ({z,w} : Set E)
    ∃ j : P →ₐ[T] M,
      j ⟨z,subset_adjoin T _ (by simp)⟩ = z' ∧ j ⟨w,subset_adjoin T _ (by simp)⟩ = w'

end ER
