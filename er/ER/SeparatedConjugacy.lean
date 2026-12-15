import ER.SeparatedProfile

/-!
# Profiles of independent copies

An embedding of an algebraically closed field preserves every local
multiplicity and carries each fiber bijectively onto the corresponding
fiber in the new field. In particular the profiles over constant values
agree up to permutation, for arbitrary transcendental specializations of
the parameter. We use embeddings from a common algebraic closure of K(X).
-/

namespace ER.Separated

open Polynomial
open scoped Classical

variable {K L M : Type} [Field K] [Field L] [Field M]

/-- The entire multiplicity list is preserved, not just its support. -/
theorem profile_map [IsAlgClosed M] (σ : M →+* L) (f : M[X]) (v : M) :
    (profile (f.map σ) (σ v)).Perm (profile f v) := by
  have hf : fiber (f.map σ) (σ v) = (fiber f v).image σ := by
    rw [fiber, fiber, ← map_C, ← Polynomial.map_sub, (IsAlgClosed.splits _).roots_map,
      Multiset.toFinset_map]
  have he : (fiber (f.map σ) (σ v)).toList.Perm ((fiber f v).toList.map σ) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((Finset.nodup_toList _).map σ.injective)).mpr
    intro x
    simp [hf]
  unfold profile
  refine (he.map _).trans ?_
  rw [List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro x _
  rw [Function.comp_apply, ← map_C, ← Polynomial.map_sub]
  exact (eq_rootMultiplicity_map σ.injective x).symm

/-- This covers rows obtained by cyclic extraction as well as the
ordinary rows, whenever the two embeddings agree on the given value. -/
theorem profile_copies [IsAlgClosed M] (σ τ : M →+* L) (f : M[X]) (v : M)
    (h : σ v = τ v) :
    (profile (f.map σ) (σ v)).Perm (profile (f.map τ) (σ v)) := by
  refine (profile_map σ f v).trans ?_
  rw [h]
  exact (profile_map τ f v).symm

noncomputable section

abbrev RowField (K : Type) [Field K] := AlgebraicClosure (FractionRing K[X])

def rowCoefficients (K : Type) [Field K] : K[X] →+* RowField K :=
  (algebraMap (FractionRing K[X]) (RowField K)).comp (algebraMap K[X] (FractionRing K[X]))

def genericRow (F : Biv K) : (RowField K)[X] :=
  (row (flip F)).map (rowCoefficients K)

variable [Algebra K L] [IsAlgClosed L] {x z : L}

/-- An embedding of the algebraic function field at a transcendental
parameter. The chosen embedding works simultaneously for all rows. -/
theorem row_embedding (hx : Transcendental K x) :
    ∃ σ : RowField K →+* L, σ.comp (rowCoefficients K) = (aeval x).toRingHom := by
  have hi : Function.Injective (aeval x : K[X] →ₐ[K] L).toRingHom :=
    transcendental_iff_injective.mp hx
  let ι : FractionRing K[X] →+* L := IsFractionRing.lift hi
  let : Algebra (FractionRing K[X]) L := ι.toAlgebra
  let σ : RowField K →ₐ[FractionRing K[X]] L := IsAlgClosed.lift
  refine ⟨σ.toRingHom, RingHom.ext fun p => ?_⟩
  change σ (algebraMap (FractionRing K[X]) (RowField K)
      ((algebraMap K[X] (FractionRing K[X])) p)) = _
  rw [σ.commutes]
  exact IsFractionRing.lift_algebraMap hi p

theorem genericRow_specializes (hx : Transcendental K x) :
    ∃ σ : RowField K →+* L,
      (∀ F : Biv K, (genericRow F).map σ = specializeY F x) ∧
      ∀ v : K, σ (rowCoefficients K (C v)) = algebraMap K L v := by
  obtain ⟨σ,hσ⟩ := row_embedding hx
  refine ⟨σ,fun F => ?_,fun v => ?_⟩
  · rw [genericRow, map_map, hσ]
    rfl
  · change (σ.comp (rowCoefficients K)) (C v) = _
    rw [hσ]
    exact aeval_C _ _

theorem profile_specializeY (F : Biv K) (v : K) (hx : Transcendental K x)
    (hz : Transcendental K z) :
    (profile (specializeY F x) (algebraMap K L v)).Perm
      (profile (specializeY F z) (algebraMap K L v)) := by
  obtain ⟨σ,hσ,hσv⟩ := genericRow_specializes hx
  obtain ⟨τ,hτ,hτv⟩ := genericRow_specializes hz
  rw [← hσ, ← hτ, ← hσv]
  exact profile_copies σ τ (genericRow F) _ ((hσv v).trans (hτv v).symm)

end
end ER.Separated
