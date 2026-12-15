import ER.LimitGeneric
import ER.Dominates
import ER.GenericField

/-!
Interfaces to the function-field results from project 04. Concrete proofs
are compiled from the replayed export and adapted source in external/.
-/

namespace ER
open UniformBombieriLang.BirationalTypes UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition
open Filter IntermediateField

/-- Pluricanonical forms restrict to a generically immersed moving subvariety.
The constants on the target may have larger transcendence degree. -/
def RestrictGT : Prop :=
  ∀ (k F L K : Type) [Field k] [CharZero k] [Field F] [Field L] [Field K]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]
    (j : K →ₐ[k] L), GeneralType k K → (⊤ : IntermediateField F L).FG →
      Algebra.IsAlgebraic (adjoin F (Set.range j)) L → GeneralType F L

/-- Subadditivity for the case of a general-type base and generic fiber. -/
def TowerGT : Prop :=
  ∀ (k F L : Type) [Field k] [CharZero k] [Field F] [Field L]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L],
    GeneralType k F → GeneralType F L → GeneralType k L

/-- A special component of the expected dimension over a one-dimensional
parameter, given by its center and residue field. -/
def SpecialGT : Prop :=
  ∀ (k F L : Type) [Field k] [CharZero k] [Field F] [Field L]
    [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L],
    (⊤ : IntermediateField k L).FG → Algebra.trdeg k F = 1 →
    ∀ (O : ValuationSubring L) (S : Type) [Field S] [Algebra k S] (φ : O →+* S),
      Function.Surjective φ → IsLocalHom φ →
      (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) →
      (∃ t : F, algebraMap F L t ∉ O) → Algebra.trdeg k S = Algebra.trdeg F L →
      GeneralType k S → GeneralType F L

/-- A bounded family of irreducible subvarieties without pluricanonical
data gives a generic point over the ultrapower, still not of general type. -/
def LimitGT : Prop :=
  ∀ {I : Type} (U : Ultrafilter I) {N B : ℕ} (Z : I → Set (Fin N → ℂ)),
    (∀ᶠ i in (U : Filter I), (∃ X, Irred X (Z i)) ∧ CutOutInWeight B (Z i) ∧
      ¬ HasCoordinateForms (Z i)) →
    ∃ (E : Type) (_ : Field E) (_ : Algebra (Germ (U : Filter I) ℂ) E)
      (ξ : Fin N → E), adjoin (Germ (U : Filter I) ℂ) (Set.range ξ) = ⊤ ∧
      LimitGeneric U Z ξ ∧ ¬ GeneralType (Germ (U : Filter I) ℂ) E

end ER
