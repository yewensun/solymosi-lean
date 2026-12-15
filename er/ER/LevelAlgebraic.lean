import Mathlib

namespace ER

/-- On a level of a bivariate polynomial depending on the second coordinate,
a transcendental first coordinate and the level determine the second coordinate
up to algebraic extension. -/
theorem algebraic_of_level {k K : Type} [Field k] [Field K] [Algebra k K]
    {H : MvPolynomial (Fin 2) k} (hH : H.degreeOf 1 ≠ 0)
    {x y : K} (hx : Transcendental k x) (L : IntermediateField k K)
    (hxl : x ∈ L) (hl : MvPolynomial.aeval ![x,y] H ∈ L) : IsAlgebraic L y := by
  let a : L := ⟨x, hxl⟩
  let c : L := ⟨MvPolynomial.aeval ![x,y] H, hl⟩
  let φ : MvPolynomial (Fin 1) k →ₐ[k] L := MvPolynomial.aeval ![a]
  have ha : Transcendental k a :=
    (Subalgebra.transcendental_iff_transcendental_val (S := L.toSubalgebra) (x := a)).mpr hx
  have hi : Function.Injective φ.toRingHom :=
    algebraicIndependent_iff_injective_aeval.mp
      (algebraicIndependent_iff_transcendental.mpr ha)
  let s := Equiv.swap (0 : Fin 2) 1
  let e : MvPolynomial (Fin 2) k →ₐ[k] Polynomial L :=
    (Polynomial.mapAlgHom φ).comp
      ((MvPolynomial.finSuccEquiv k 1).toAlgHom.comp (MvPolynomial.rename s))
  have hd : (e H).natDegree ≠ 0 := by
    change (Polynomial.map φ.toRingHom
      (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.rename s H))).natDegree ≠ 0
    rw [Polynomial.natDegree_map_eq_of_injective hi, MvPolynomial.natDegree_finSuccEquiv]
    have h := MvPolynomial.degreeOf_rename_of_injective (p := H) s.injective 1
    rw [show s 1 = 0 from Equiv.swap_apply_right _ _] at h
    exact h.symm ▸ hH
  have he : ((Polynomial.aeval (R := L) y).restrictScalars k).comp e =
      MvPolynomial.aeval ![x,y] := by
    apply MvPolynomial.algHom_ext
    intro i
    change Polynomial.aeval y (Polynomial.map φ.toRingHom
      (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.rename s (MvPolynomial.X i)))) = _
    rw [MvPolynomial.rename_X, MvPolynomial.aeval_X]
    fin_cases i
    · change Polynomial.aeval y (Polynomial.map φ.toRingHom
        (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.X (Fin.succ (0 : Fin 1))))) = x
      rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C, Polynomial.aeval_C]
      change algebraMap L K (MvPolynomial.aeval ![a] (MvPolynomial.X 0 : MvPolynomial (Fin 1) k)) = x
      rw [MvPolynomial.aeval_X]
      rfl
    · change Polynomial.aeval y (Polynomial.map φ.toRingHom
        (MvPolynomial.finSuccEquiv k 1 (MvPolynomial.X 0))) = y
      rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X, Polynomial.aeval_X]
  refine ⟨e H - Polynomial.C c, ?_, ?_⟩
  · intro h
    exact hd (by rw [sub_eq_zero.mp h, Polynomial.natDegree_C])
  · rw [map_sub, Polynomial.aeval_C, sub_eq_zero]
    exact DFunLike.congr_fun he H

end ER
