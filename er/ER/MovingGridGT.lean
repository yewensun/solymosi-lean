import ER.GeometricModel
import ER.LimitHistory
import ER.RelativeGT

/-!
# From a function field over the marked boundary to the moving grid test

All coefficient choices for a fixed generic sequence are made before the
ultrafilter and the bounded equations describing a subvariety are chosen.
-/
namespace ER.Program

open UniformBombieriLang.BirationalTypes UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial IntermediateField Filter JointlyGeneric

variable {k : Type} [Field k] {a b m d : ℕ} {F : ℕ → Poly}

/-- General type after fixing the two ends, over any field of constants
in which the ends are defined. -/
def PinnedGT (g : Program a b m) (H : MvPolynomial (Fin 2) k) : Prop :=
  ∀ (L E : Type) [Field L] [CharZero L] [Field E] [CharZero E]
    [Algebra k L] [Algebra L E] [Algebra k E] [IsScalarTower k L E]
    (z : Fin (size a b m) → E),
    adjoin L (Set.range z) = ⊤ → g.CutCompatible H z →
    AlgebraicIndependent k (g.cutProjection z) →
    (∀ j, cut z 0 j ∈ Set.range (algebraMap L E)) →
    (∀ j, cut z (Fin.last m) j ∈ Set.range (algebraMap L E)) →
    GeneralType L E

theorem pinned_of_level [CharZero k] (g : Program a b m) {H : MvPolynomial (Fin 2) k}
    (restrict : RestrictGT) (tower : TowerGT)
    (levels : GenericLevelGT H) (hH : H.degreeOf 1 ≠ 0) : g.PinnedGT H := by
  intro L E _ _ _ _ _ _ _ _ z hz hc hp hl _
  exact g.relative_gt restrict tower levels hH hc hp L hl hz

theorem formsAt_of_pinned (lim : LimitGT) (hg : GenericFamily d F)
    (hd : ∀ n, (complexify (F n)).totalDegree ≤ d)
    (g : Program a b m) (t : Bool) (hp : g.PinnedGT (geometricModel hg t))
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
  have hd' : ∀ n, (complexify ((orientation t ∘ F) n)).totalDegree ≤ d := by
    intro n
    cases t <;> simpa [orientation, totalDegree_complexify, degree_swap] using hd n
  obtain ⟨hc,hl,hr,hi⟩ := g.limit_incident (w := w) hξ hd' (geometricIndependent hg hU) hw
  rw [← map_geometricModel hg hU.1 t hd] at hc
  apply hn
  exact hp (Ultra U) E ξ ht ((g.cutCompatible_map_iff (K := Ultra U)).mp hc) hi hl hr

theorem movingGrid_of_pinned (lim : LimitGT) (hg : GenericFamily d F)
    (hd : ∀ n, (complexify (F n)).totalDegree ≤ d)
    {p : ℕ} (hw : width a b = p) (g : Program a b m) (t : Bool)
    (hp : g.PinnedGT (geometricModel hg t)) : MovingGrid d F p m :=
  ⟨a,b,hw,g,t,g.formsAt_of_pinned lim hg hd t hp⟩

end ER.Program
