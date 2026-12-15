import ER.NF.Moving
import ER.Spread

/-!
# Complex incidence families

The ambient coordinate tuple, the equations defining a moving locus and the
marked point all have the same types as in the general incidence construction.
Only the collision polynomial and its coefficient family change.
-/

namespace ER.NF.Program

open Filter MvPolynomial
open UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition
open scoped ER.JointlyGeneric

variable {a b m B d : ℕ}

abbrev Base := ER.Program.Base
abbrev Incidence := ER.Program.Incidence

def Incident (g : Program a b m) (G : Poly) (v : Base a b m → ℂ)
    (w : Incidence a b m B) : Prop :=
  Irred (g.fiber G w.left w.right) w.locus ∧ w.locus.Nontrivial ∧
  w.point ∈ w.locus ∧ g.project w.point = v

theorem formsAt_iff (g : Program a b m) (G : Poly) (v : Base a b m → ℂ) :
    g.FormsAt G B v ↔
    ∀ w : Incidence a b m B, g.Incident G v w → HasCoordinateForms w.locus := by
  constructor
  · intro h w hw
    exact h w.left w.right w.locus hw.1
      (cutOutInWeight_iff_equation_parameters.mpr ⟨w.coeffs,rfl⟩)
      hw.2.1 w.point hw.2.2.1 hw.2.2.2
  intro h l r Z hi hd hn z hz he
  obtain ⟨u,rfl⟩ := exists_equation_parameters hd
  exact h ⟨l,r,u,z⟩ ⟨hi,hn,hz,he⟩

/-- Test arbitrary families of marked subvarieties with a single moving tuple. -/
theorem moving_test (g : Program a b m) (G F : ℕ → Poly) :
    AtGeneric d F (fun i => g.FormsAt (G i) B) ↔
    ∀ U : Ultrafilter (JointlyGeneric.Index (Base a b m)),
      JointlyGeneric (coefficients d ∘ F) U →
      ∀ w : JointlyGeneric.Index (Base a b m) → Incidence a b m B,
        (∀ᶠ t in (U : Filter (JointlyGeneric.Index (Base a b m))),
          g.Incident (G t.1) t.2 (w t)) →
        ∃ᶠ t in (U : Filter (JointlyGeneric.Index (Base a b m))),
          HasCoordinateForms (w t).locus := by
  unfold AtGeneric
  simp only [formsAt_iff, frequently_forall_witness]

/-- Equivalently, over a generic coefficient sequence, a marked position is
generic precisely when its germ tuple is algebraically independent over
the coefficient field in the algebraically closed ultrapower. -/
theorem moving_field_test (g : Program a b m) (G F : ℕ → Poly) (hg : GenericFamily d F) :
    AtGeneric d F (fun i => g.FormsAt (G i) B) ↔
    ∀ U : Ultrafilter (JointlyGeneric.Index (Base a b m)),
      (Tendsto Prod.fst (U : Filter (JointlyGeneric.Index (Base a b m))) atTop ∧
       AlgebraicIndependent (JointlyGeneric.coefficientField (coefficients d ∘ F) U)
         (JointlyGeneric.point U)) →
      ∀ w : JointlyGeneric.Index (Base a b m) → Incidence a b m B,
        (∀ᶠ t in (U : Filter (JointlyGeneric.Index (Base a b m))),
          g.Incident (G t.1) t.2 (w t)) →
        ∃ᶠ t in (U : Filter (JointlyGeneric.Index (Base a b m))),
          HasCoordinateForms (w t).locus := by
  rw [moving_test]
  simp only [JointlyGeneric.iff_independent (c:=coefficients d ∘ F) hg.2]

end ER.NF.Program
