import ER.GenericOrientation
import ER.ParameterField

/-!
# The fixed polynomial on the generic parameter locus

The same polynomial over the geometric coefficient field realizes every
marked ultrafilter tending to infinity. Its construction and its two
orientations are independent of the index type for the marked points.
-/

namespace ER

open Filter JointlyGeneric

variable {d : ℕ} {G : ℕ → Poly} {σ : Type} {U : Ultrafilter (Index σ)}

/-- The polynomial over the residue field of the coefficient locus. -/
noncomputable def genericModel (hg : GenericFamily d G) (t : Bool) :
    MvPolynomial (Fin 2) (genericCoefficientField hg) :=
  modelPoly (genericCoefficients hg) t

/-- Extend the same polynomial to the fixed algebraic closure. -/
noncomputable def geometricModel (hg : GenericFamily d G) (t : Bool) :
    MvPolynomial (Fin 2) (geometricCoefficientField hg) :=
  modelPoly (geometricCoefficients hg) t

theorem geometricModel_flip (hg : GenericFamily d G) :
    geometricModel hg true = flipOver (geometricModel hg false) := rfl

theorem JointlyGeneric.map_modelPoly_coefficients {K L : Type} [Field K] [Field L]
    (f : K →+* L) (k : Exponents d → K) (t : Bool) :
    MvPolynomial.map f (modelPoly k t) = modelPoly (fun a => f (k a)) t := by
  cases t <;> simp [modelPoly, map_flipOver, map_sum, MvPolynomial.map_monomial]

theorem geometricModel_eq_map (hg : GenericFamily d G) (t : Bool) :
    geometricModel hg t =
      MvPolynomial.map (algebraMap (genericCoefficientField hg) (geometricCoefficientField hg))
        (genericModel hg t) :=
  (map_modelPoly_coefficients _ _ _).symm

theorem map_genericModel (hg : GenericFamily d G)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) (t : Bool)
    (hd : ∀ i, (complexify (G i)).totalDegree ≤ d) :
    MvPolynomial.map (genericEmbedding hg hU).toRingHom (genericModel hg t) =
      ultraPoly d (complexify ∘ orientation t ∘ G) U :=
  map_modelPoly U t _ (k := genericCoefficients hg) (genericEmbedding_coefficients hg hU) hd

theorem map_geometricModel (hg : GenericFamily d G)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) (t : Bool)
    (hd : ∀ i, (complexify (G i)).totalDegree ≤ d) :
    MvPolynomial.map (geometricEmbedding hg hU).toRingHom (geometricModel hg t) =
      ultraPoly d (complexify ∘ orientation t ∘ G) U :=
  map_modelPoly U t _ (k := geometricCoefficients hg) (geometricEmbedding_coefficients hg hU) hd

private theorem exists_auxiliary_filter :
    ∃ V : Ultrafilter (Index Empty), Tendsto Prod.fst (V : Filter (Index Empty)) atTop := by
  refine ⟨Ultrafilter.map (fun n : ℕ => (n, 0)) (Ultrafilter.of atTop), ?_⟩
  rw [Ultrafilter.coe_map]
  exact tendsto_map' (tendsto_id'.mpr (Ultrafilter.of_le _))

theorem genericModel_generic (hg : GenericFamily d G) (t : Bool)
    (hf : ∀ i, (complexify (G i)).totalDegree ≤ d ∧
      ¬ ComplexSpecial (complexify (G i)) ∧ ComplexIndecomp (complexify (G i))) :
    (genericModel hg t).totalDegree ≤ d ∧ ¬ SpecialOver (genericModel hg t) ∧
      IndecompOver (genericModel hg t) := by
  obtain ⟨V, hV⟩ := exists_auxiliary_filter
  exact modelPoly_generic V t (genericEmbedding hg hV).toRingHom (k := genericCoefficients hg)
    (genericEmbedding_coefficients hg hV) hf

theorem geometricModel_generic (hg : GenericFamily d G) (t : Bool)
    (hf : ∀ i, (complexify (G i)).totalDegree ≤ d ∧
      ¬ ComplexSpecial (complexify (G i)) ∧ ComplexIndecomp (complexify (G i))) :
    (geometricModel hg t).totalDegree ≤ d ∧ ¬ SpecialOver (geometricModel hg t) ∧
      IndecompOver (geometricModel hg t) := by
  obtain ⟨V, hV⟩ := exists_auxiliary_filter
  exact modelPoly_generic V t (geometricEmbedding hg hV).toRingHom (k := geometricCoefficients hg)
    (geometricEmbedding_coefficients hg hV) hf

end ER
