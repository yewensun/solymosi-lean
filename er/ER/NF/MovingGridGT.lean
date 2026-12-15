import ER.NF.GeometricModel
import ER.NF.LimitHistory
import ER.NF.Transpose
import ER.BoundaryGT

/-!
# General type at the marked boundary for complex coefficients

The function-field statements use only the schedule of the gates.
We apply them to the same schedule with complex collision equations.
-/
namespace ER.NF.Program

open UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial IntermediateField Filter JointlyGeneric

variable {a b m d : ℕ} {F : ℕ → Poly}

theorem formsAt_of_pinned (lim : LimitGT) (hg : GenericFamily d F)
    (hd : ∀ n, (F n).totalDegree ≤ d)
    (g : Program a b m) (t : Bool) (hp : g.toER.PinnedGT (geometricModel hg t))
    (B : ℕ) : AtGeneric d F (fun n => g.FormsAt (orientation t (F n)) B) := by
  apply (g.moving_test (orientation t ∘ F) F).mpr
  intro U hU w hw
  by_contra hf
  have hbad := not_frequently.mp hf
  obtain ⟨E,_,_,ξ,ht,hξ,hn⟩ := lim U (B := B) (fun i => (w i).locus)
    ((hw.and hbad).mono fun i hi => ⟨⟨_,hi.1.1⟩,
      cutOutInWeight_iff_equation_parameters.mpr ⟨(w i).coeffs,rfl⟩, hi.2⟩)
  let := (geometricEmbedding hg hU.1).toRingHom.toAlgebra
  let : Algebra (geometricCoefficientField hg) E :=
    ((algebraMap (Ultra U) E).comp (algebraMap (geometricCoefficientField hg) (Ultra U))).toAlgebra
  have : IsScalarTower (geometricCoefficientField hg) (Ultra U) E :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap (Ultra U) E).injective
  have hd' : ∀ n, ((orientation t ∘ F) n).totalDegree ≤ d := by
    intro n
    cases t <;> simpa [orientation, degree_swap] using hd n
  obtain ⟨hc,hl,hr,hi⟩ := g.limit_incident (w := w) hξ hd' (geometricIndependent hg hU) hw
  rw [← map_geometricModel hg hU.1 t hd] at hc
  apply hn
  exact hp (Ultra U) E ξ ht ((g.toER.cutCompatible_map_iff (K := Ultra U)).mp hc) hi hl hr

theorem movingGrid_of_pinned (lim : LimitGT) (hg : GenericFamily d F)
    (hd : ∀ n, (F n).totalDegree ≤ d)
    {p : ℕ} (hw : width a b = p) (g : Program a b m) (t : Bool)
    (hp : g.toER.PinnedGT (geometricModel hg t)) : MovingGrid d F p m :=
  ⟨a,b,hw,g,t,g.formsAt_of_pinned lim hg hd t hp⟩

theorem formsAt_of_boundaryGT (lim : LimitGT) (restrict : RestrictGT) (hg : GenericFamily d F)
    (hd : ∀ n, (F n).totalDegree ≤ d)
    (g : Program a b m) (t : Bool) (hp : g.toER.BoundaryGT (geometricModel hg t))
    (B : ℕ) : AtGeneric d F (fun n => g.FormsAt (orientation t (F n)) B) :=
  g.formsAt_of_pinned lim hg hd t (g.toER.pinned_of_boundary restrict hp) B

theorem movingGrid_of_boundaryGT (lim : LimitGT) (restrict : RestrictGT) (hg : GenericFamily d F)
    (hd : ∀ n, (F n).totalDegree ≤ d)
    {p : ℕ} (hw : width a b = p) (g : Program a b m) (t : Bool)
    (hp : g.toER.BoundaryGT (geometricModel hg t)) : MovingGrid d F p m :=
  ⟨a,b,hw,g,t,g.formsAt_of_boundaryGT lim restrict hg hd t hp⟩

end ER.NF.Program
