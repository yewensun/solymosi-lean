import ER.NF.ParameterField

/-!
# A common complex polynomial for the coefficient family

The coefficients of the family are already complex. In either orientation,
the image of the fixed polynomial under the coefficient embedding agrees
with the polynomial of germs of the given family.
-/

namespace ER.NF

open Filter ER.JointlyGeneric

variable {d : ℕ} {G : ℕ → Poly} {σ : Type} {U : Ultrafilter (Index σ)}

section Comparison

variable {K : Type} [Field K]

private theorem swap_preimage (m : Fin 2 →₀ ℕ) :
    ∃ n, Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) n = m := by
  have he : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id :=
    funext (Equiv.swap_apply_self _ _)
  refine ⟨Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m, ?_⟩
  rw [← Finsupp.mapDomain_comp, he, Finsupp.mapDomain_id]

theorem ultraPoly_flip (U : Ultrafilter (Index σ)) (hd : ∀ i, (G i).totalDegree ≤ d) :
    ultraPoly d (swapPoly ∘ G) U = flipOver (ultraPoly d G U) := by
  have hd' : ∀ i, ((swapPoly ∘ G) i).totalDegree ≤ d := by
    intro i
    simpa [swapPoly] using hd i
  apply MvPolynomial.ext
  intro m
  obtain ⟨n, rfl⟩ := swap_preimage m
  rw [ultraPoly_coeff U hd', flipOver,
    MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective,
    ultraPoly_coeff U hd]
  simp only [Function.comp_apply, swapPoly, flipOver,
    MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective]

private noncomputable def indexMonomial (a : Exponents d) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (a j).val

private theorem injective_indexMonomial : Function.Injective (indexMonomial (d := d)) := by
  intro x y h
  have hh := Finsupp.equivFunOnFinite.symm.injective h
  exact funext fun j => Fin.ext (congrFun hh j)

private theorem map_modelPoly_false (U : Ultrafilter (Index σ)) (f : K →+* Ultra U)
    {k : Exponents d → K} (hk : ∀ a, f (k a) = params (coefficients d ∘ G) U a) :
    MvPolynomial.map f (modelPoly k false) = ultraPoly d G U := by
  change MvPolynomial.map f (∑ a : Exponents d,
      MvPolynomial.monomial (indexMonomial a) (k a)) =
    MvPolynomial.map (germHom U) (∑ m ∈ (Finset.univ : Finset (Exponents d)).image indexMonomial,
      MvPolynomial.monomial m (fun t : Index σ => (G t.1).coeff m))
  rw [Finset.sum_image injective_indexMonomial.injOn, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial, hk]
  rfl

theorem map_modelPoly (U : Ultrafilter (Index σ)) (t : Bool) (f : K →+* Ultra U)
    {k : Exponents d → K} (hk : ∀ a, f (k a) = params (coefficients d ∘ G) U a)
    (hd : ∀ i, (G i).totalDegree ≤ d) :
    MvPolynomial.map f (modelPoly k t) = ultraPoly d (orientation t ∘ G) U := by
  cases t
  · exact map_modelPoly_false U f hk
  · rw [modelPoly_flip, map_flipOver, map_modelPoly_false U f hk]
    exact (ultraPoly_flip U hd).symm

theorem modelPoly_generic [Infinite K] (U : Ultrafilter (Index σ)) (t : Bool)
    (f : K →+* Ultra U) {k : Exponents d → K}
    (hk : ∀ a, f (k a) = params (coefficients d ∘ G) U a)
    (hf : ∀ i, (G i).totalDegree ≤ d ∧ ¬ Special (G i) ∧ Indecomp (G i)) :
    (modelPoly k t).totalDegree ≤ d ∧ ¬ SpecialOver (modelPoly k t) ∧
      IndecompOver (modelPoly k t) := by
  have hh := ultraPoly_generic (F := G) U hf
  rw [← map_modelPoly_false U f hk] at hh
  have hd : (modelPoly k false).totalDegree ≤ d := by
    have h := hh.1
    unfold MvPolynomial.totalDegree at h
    rw [MvPolynomial.support_map_of_injective _ f.injective] at h
    exact h
  have hn : ¬ SpecialOver (modelPoly k false) := fun hs => hh.2.1 (hs.map f)
  have hi : IndecompOver (modelPoly k false) := hh.2.2.of_map
  cases t
  · exact ⟨hd, hn, hi⟩
  · rw [modelPoly_flip, flipOver_totalDegree]
    exact ⟨hd, fun hs => hn (by simpa only [flipOver_flipOver] using hs.flip), hi.flip⟩

end Comparison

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

theorem map_modelPoly_coefficients {K L : Type} [Field K] [Field L]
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
    (hd : ∀ i, (G i).totalDegree ≤ d) :
    MvPolynomial.map (genericEmbedding hg hU).toRingHom (genericModel hg t) =
      ultraPoly d (orientation t ∘ G) U :=
  map_modelPoly U t _ (k := genericCoefficients hg) (genericEmbedding_coefficients hg hU) hd

theorem map_geometricModel (hg : GenericFamily d G)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) (t : Bool)
    (hd : ∀ i, (G i).totalDegree ≤ d) :
    MvPolynomial.map (geometricEmbedding hg hU).toRingHom (geometricModel hg t) =
      ultraPoly d (orientation t ∘ G) U :=
  map_modelPoly U t _ (k := geometricCoefficients hg) (geometricEmbedding_coefficients hg hU) hd

private theorem exists_auxiliary_filter :
    ∃ V : Ultrafilter (Index Empty), Tendsto Prod.fst (V : Filter (Index Empty)) atTop := by
  refine ⟨Ultrafilter.map (fun n : ℕ => (n, 0)) (Ultrafilter.of atTop), ?_⟩
  rw [Ultrafilter.coe_map]
  exact tendsto_map' (tendsto_id'.mpr (Ultrafilter.of_le _))

theorem genericModel_generic (hg : GenericFamily d G) (t : Bool)
    (hf : ∀ i, (G i).totalDegree ≤ d ∧
      ¬ Special (G i) ∧ Indecomp (G i)) :
    (genericModel hg t).totalDegree ≤ d ∧ ¬ SpecialOver (genericModel hg t) ∧
      IndecompOver (genericModel hg t) := by
  obtain ⟨V, hV⟩ := exists_auxiliary_filter
  exact modelPoly_generic V t (genericEmbedding hg hV).toRingHom (k := genericCoefficients hg)
    (genericEmbedding_coefficients hg hV) hf

theorem geometricModel_generic (hg : GenericFamily d G) (t : Bool)
    (hf : ∀ i, (G i).totalDegree ≤ d ∧
      ¬ Special (G i) ∧ Indecomp (G i)) :
    (geometricModel hg t).totalDegree ≤ d ∧ ¬ SpecialOver (geometricModel hg t) ∧
      IndecompOver (geometricModel hg t) := by
  obtain ⟨V, hV⟩ := exists_auxiliary_filter
  exact modelPoly_generic V t (geometricEmbedding hg hV).toRingHom (k := geometricCoefficients hg)
    (geometricEmbedding_coefficients hg hV) hf

end ER.NF
