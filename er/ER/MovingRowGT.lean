import ER.LimitRow
import ER.GeometricModel
import ER.GeometryTools
import ER.RowLocus

/-!
# Passing from row function fields to the moving row assertion

A bad factor can be chosen separately at every index of an ultrafilter.
The generic row equation is nonzero, bounding the degrees of these factors.
Their generic point over the ultrapower then contradicts the row hypothesis.
-/

namespace ER

open Filter MvPolynomial JointlyGeneric
open UniformBombieriLang.BirationalTypes
open UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

/-- Every component of the collision of two generic rows has a general-type
function field. The two distinguished coordinates generate that field. -/
def RowGT {k : Type} [Field k] (H : MvPolynomial (Fin 2) k) : Prop :=
  ∀ (L E : Type) [Field L] [CharZero L] [Field E] [CharZero E]
    [Algebra k L] [Algebra L E] [Algebra k E] [IsScalarTower k L E]
    (x y : L) (z w : E), AlgebraicIndependent k ![x,y] →
      aeval ![algebraMap L E x,z] H = aeval ![algebraMap L E y,w] H →
      IntermediateField.adjoin L ({z,w} : Set E) = ⊤ → GeneralType L E

theorem RowGT.of_tuple {k L E : Type} [Field k] [Field L] [CharZero L] [Field E]
    [Algebra k L] [Algebra L E] [Algebra k E] [IsScalarTower k L E]
    {H : MvPolynomial (Fin 2) k} (h : RowGT H) {p : Fin 2 → L} {ξ : Fin 2 → E}
    (hp : AlgebraicIndependent k p)
    (he : aeval ![algebraMap L E (p 0), ξ 0] H = aeval ![algebraMap L E (p 1), ξ 1] H)
    (ha : IntermediateField.adjoin L (Set.range ξ) = ⊤) : GeneralType L E := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have hv : ![p 0, p 1] = p := by funext i; fin_cases i <;> rfl
  have hr : Set.range ξ = {ξ 0, ξ 1} := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (h0 | h1)
      · exact ⟨0, h0.symm⟩
      · exact ⟨1, Eq.symm h1⟩
  rw [hr] at ha
  exact h L E (p 0) (p 1) (ξ 0) (ξ 1) (by rwa [hv]) he ha

variable {d : ℕ} {G : ℕ → Poly}

private theorem bad_row_witness (F : Poly) (v : Fin 2 → ℂ) (h : ¬ RowFormsAt F v) :
    ∃ (x y : ℤ) (P : CPoly), ![(x : ℂ), (y : ℂ)] = v ∧ Irreducible P ∧
      P ∣ rowCollisionEquation F x y ∧ ¬ HasCoordinateForms {z | eval z P = 0} := by
  unfold RowFormsAt at h
  push Not at h
  obtain ⟨x, y, he, P, hi, hd, hn⟩ := h
  exact ⟨x, y, P, he, hi, hd, hn⟩

theorem RowGT.frequently_forms {U : Ultrafilter (Index (Fin 2))}
    {k : Type} [Field k] [Algebra k (Ultra U)] {H : MvPolynomial (Fin 2) k}
    (h : RowGT H) (lim : LimitGT) (hd : ∀ i, (complexify (G i)).totalDegree ≤ d)
    (hmap : H.map (algebraMap k (Ultra U)) = ultraPoly d (complexify ∘ G) U)
    (hn : ¬ SpecialOver H) (hind : AlgebraicIndependent k (point U)) :
    ∃ᶠ i in (U : Filter (Index (Fin 2))), RowFormsAt (G i.1) i.2 := by
  classical
  by_contra hp
  have hw (i : Index (Fin 2)) := bad_row_witness (G i.1) i.2
  choose! x y P hP using hw
  have hbad := (not_frequently.mp hp).mono hP
  have hxy := hbad.mono fun _ hi => hi.1
  have hne := eventually_row_ne_zero hd hmap hn hind hxy
  let Z (i : Index (Fin 2)) := {z | eval z (P i) = 0}
  have hdiv := hbad.mono fun _ hi => hi.2.2.1
  have hb : ∀ᶠ i in (U : Filter (Index (Fin 2))),
      (∃ X, Irred X (Z i)) ∧ CutOutInWeight d (Z i) ∧ ¬ HasCoordinateForms (Z i) := by
    filter_upwards [hbad, hne] with i hi hnz
    have hdeg : (G i.1).totalDegree ≤ d := by
      rw [← totalDegree_complexify]
      exact hd _
    obtain ⟨hirr, hcut⟩ := rowLocus hdeg hnz hi.2.1 hi.2.2.1
    exact ⟨hirr, hcut, hi.2.2.2⟩
  obtain ⟨E, fieldE, algE, ξ, ha, hξ, hnot⟩ := lim U Z hb
  let : Algebra k E := ((algebraMap (Ultra U) E).comp (algebraMap k (Ultra U))).toAlgebra
  let : IsScalarTower k (Ultra U) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hnot (h.of_tuple hind (limit_row_factor (P := P) hξ hd hmap hxy hdiv) ha)

theorem RowGT.frequently_forms_along {U : Ultrafilter (Index (Fin 2))}
    {k : Type} [Field k] {H : MvPolynomial (Fin 2) k}
    (h : RowGT H) (lim : LimitGT) (hd : ∀ i, (complexify (G i)).totalDegree ≤ d)
    (f : k →+* Ultra U) (hmap : H.map f = ultraPoly d (complexify ∘ G) U)
    (hn : ¬ SpecialOver H) (hind : let := f.toAlgebra; AlgebraicIndependent k (point U)) :
    ∃ᶠ i in (U : Filter (Index (Fin 2))), RowFormsAt (G i.1) i.2 := by
  let := f.toAlgebra
  exact h.frequently_forms lim hd hmap hn hind

theorem movingRows_of_rowGT (lim : LimitGT) (hg : GenericFamily d G)
    (hf : ∀ i, (complexify (G i)).totalDegree ≤ d ∧
      ¬ ComplexSpecial (complexify (G i)) ∧ ComplexIndecomp (complexify (G i)))
    (t : Bool) (h : RowGT (geometricModel hg t)) : MovingRows d G := by
  refine ⟨t, ?_⟩
  intro U hU
  have hd (i : ℕ) : (complexify ((orientation t ∘ G) i)).totalDegree ≤ d := by
    cases t <;> simpa [orientation, complexify_swap] using (hf i).1
  exact RowGT.frequently_forms_along (U := U) (G := orientation t ∘ G)
    (k := geometricCoefficientField hg) (H := geometricModel hg t)
    h lim hd (geometricEmbedding hg hU.1).toRingHom
    (map_geometricModel hg hU.1 t (fun i => (hf i).1))
    (geometricModel_generic hg t hf).2.1 (geometricIndependent hg hU)

end ER
