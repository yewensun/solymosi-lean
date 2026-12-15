import ER.GenericField
import ER.NF.Generic

/-!
# A fixed parameter field for a generic coefficient family

The function field of the coefficient locus is independent of the chosen
ultrafilter and of the selected point. Any ultrafilter tending to infinity
along the family realizes this field inside its ultrapower. A jointly
generic point remains algebraically independent over an algebraic closure
of that same fixed field.
-/

namespace ER.NF

open Filter MvPolynomial JointlyGeneric

noncomputable section

variable {d : ℕ} {F : ℕ → Poly}

/-- The prime ideal of polynomial relations on the family. -/
abbrev parameterIdeal (d : ℕ) (F : ℕ → Poly) :=
  vanishingIdeal ℂ (Set.range (coefficients d ∘ F))

/-- The residue field at the generic point of the parameter locus. -/
abbrev genericCoefficientField (hg : GenericFamily d F) :=
  letI : (parameterIdeal d F).IsPrime := hg.1
  (parameterIdeal d F).ResidueField

instance genericCoefficientFieldCharZero (hg : GenericFamily d F) :
    CharZero (genericCoefficientField hg) :=
  charZero_of_injective_algebraMap (algebraMap ℂ _).injective

/-- The generic coefficient tuple in the function field. -/
def genericCoefficients (hg : GenericFamily d F) (a : Exponents d) :
    genericCoefficientField hg :=
  algebraMap (MvPolynomial (Exponents d) ℂ) _ (X a)

/-- A fixed algebraically closed parameter field, independent of the point
index type and of the ultrafilter. -/
abbrev geometricCoefficientField (hg : GenericFamily d F) :=
  AlgebraicClosure (genericCoefficientField hg)

def geometricCoefficients (hg : GenericFamily d F) (a : Exponents d) :
    geometricCoefficientField hg :=
  algebraMap (genericCoefficientField hg) _ (genericCoefficients hg a)

private def fieldLift {R L : Type} [CommRing R] [Algebra ℂ R] [Field L] [Algebra ℂ L]
    (I : Ideal R) [I.IsPrime] (f : R →ₐ[ℂ] L) (h : ∀ x, x ∈ I ↔ f x = 0) :
    I.ResidueField →ₐ[ℂ] L :=
  Ideal.ResidueField.liftₐ I f
    (fun x hx => RingHom.mem_ker.mpr ((h x).mp hx))
    (fun x hx => isUnit_iff_ne_zero.mpr (fun hz =>
      (Ideal.mem_primeCompl_iff.mp hx) ((h x).mpr hz)))

private theorem fieldLift_apply {R L : Type} [CommRing R] [Algebra ℂ R] [Field L] [Algebra ℂ L]
    (I : Ideal R) [I.IsPrime] (f : R →ₐ[ℂ] L) (h : ∀ x, x ∈ I ↔ f x = 0) (x : R) :
    fieldLift I f h (algebraMap R I.ResidueField x) = f x :=
  Ideal.ResidueField.liftₐ_algebraMap I f _ _ x

variable {σ : Type} {U : Ultrafilter (Index σ)}

private def parameterEvaluation (d : ℕ) (F : ℕ → Poly) (U : Ultrafilter (Index σ)) :
    MvPolynomial (Exponents d) ℂ →ₐ[ℂ] coefficientField (coefficients d ∘ F) U :=
  aeval fun a => ⟨params (coefficients d ∘ F) U a,
    IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self a)⟩

private theorem parameterEvaluation_val (d : ℕ) (F : ℕ → Poly)
    (U : Ultrafilter (Index σ)) :
    (coefficientField (coefficients d ∘ F) U).val.comp (parameterEvaluation d F U) =
      aeval (params (coefficients d ∘ F) U) := by
  ext a
  rw [AlgHom.comp_apply, parameterEvaluation, aeval_X, aeval_X]
  rfl

theorem mem_parameterIdeal_iff (P : MvPolynomial (Exponents d) ℂ) :
    P ∈ parameterIdeal d F ↔ ∀ i, eval (coefficients d (F i)) P = 0 := by
  simp only [parameterIdeal, mem_vanishingIdeal_iff, Set.forall_mem_range, aeval_eq_eval,
    Function.comp_apply]

private theorem parameterEvaluation_kernel (hg : GenericFamily d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) (P : MvPolynomial (Exponents d) ℂ) :
    P ∈ parameterIdeal d F ↔ parameterEvaluation d F U P = 0 := by
  rw [mem_parameterIdeal_iff]
  change (∀ i, eval ((coefficients d ∘ F) i) P = 0) ↔ _
  rw [← eval_params_zero_iff (c := coefficients d ∘ F) hg.2 hU P,
    ← parameterEvaluation_val, AlgHom.comp_apply]
  exact map_eq_zero_iff _ (coefficientField (coefficients d ∘ F) U).val.injective

def genericToCoefficientField (hg : GenericFamily d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) :
    genericCoefficientField hg →ₐ[ℂ] coefficientField (coefficients d ∘ F) U :=
  letI : (parameterIdeal d F).IsPrime := hg.1
  fieldLift (parameterIdeal d F) (parameterEvaluation d F U) (parameterEvaluation_kernel hg hU)

/-- Evaluation of rational functions in the parameter tuple at its germs. -/
def genericEmbedding (hg : GenericFamily d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) :
    genericCoefficientField hg →ₐ[ℂ] Ultra U :=
  (coefficientField (coefficients d ∘ F) U).val.comp (genericToCoefficientField hg hU)

theorem genericEmbedding_algebraMap (hg : GenericFamily d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) (P : MvPolynomial (Exponents d) ℂ) :
    genericEmbedding hg hU (algebraMap _ (genericCoefficientField hg) P) =
      aeval (params (coefficients d ∘ F) U) P := by
  let : (parameterIdeal d F).IsPrime := hg.1
  rw [genericEmbedding, AlgHom.comp_apply, genericToCoefficientField, fieldLift_apply,
    ← AlgHom.comp_apply, parameterEvaluation_val]

@[simp] theorem genericEmbedding_coefficients (hg : GenericFamily d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) (a : Exponents d) :
    genericEmbedding hg hU (genericCoefficients hg a) = params (coefficients d ∘ F) U a := by
  rw [genericCoefficients, genericEmbedding_algebraMap, aeval_X]

private def extendToClosure {K L : Type} [Field K] [Field L] [IsAlgClosed L]
    [Algebra ℂ K] [Algebra ℂ L] (e : K →ₐ[ℂ] L) : AlgebraicClosure K →ₐ[ℂ] L :=
  letI := e.toRingHom.toAlgebra
  letI : IsScalarTower ℂ K L := IsScalarTower.of_algebraMap_eq (fun x => (e.commutes x).symm)
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] L).restrictScalars ℂ

private theorem extendToClosure_algebraMap {K L : Type} [Field K] [Field L] [IsAlgClosed L]
    [Algebra ℂ K] [Algebra ℂ L] (e : K →ₐ[ℂ] L) (x : K) :
    extendToClosure e (algebraMap K (AlgebraicClosure K) x) = e x := by
  let := e.toRingHom.toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] L).commutes x

/-- Choose an extension to an algebraic closure. The choice need not be
canonical, and the restriction to the generic field is prescribed. -/
def geometricEmbedding (hg : GenericFamily d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) :
    geometricCoefficientField hg →ₐ[ℂ] Ultra U :=
  extendToClosure (genericEmbedding hg hU)

@[simp] theorem geometricEmbedding_algebraMap (hg : GenericFamily d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) (x : genericCoefficientField hg) :
    geometricEmbedding hg hU (algebraMap _ (geometricCoefficientField hg) x) =
      genericEmbedding hg hU x :=
  extendToClosure_algebraMap _ _

@[simp] theorem geometricEmbedding_coefficients (hg : GenericFamily d F)
    (hU : Tendsto Prod.fst (U : Filter (Index σ)) atTop) (a : Exponents d) :
    geometricEmbedding hg hU (geometricCoefficients hg a) = params (coefficients d ∘ F) U a := by
  rw [geometricCoefficients, geometricEmbedding_algebraMap, genericEmbedding_coefficients]

/-- Restrict algebraic independence to the fixed field using its factorization
through the intermediate field generated by the parameter germs. -/
theorem genericIndependent (hg : GenericFamily d F)
    (h : JointlyGeneric (coefficients d ∘ F) U) :
    letI := (genericEmbedding hg h.1).toRingHom.toAlgebra
    AlgebraicIndependent (genericCoefficientField hg) (point U) := by
  let := (genericEmbedding hg h.1).toRingHom.toAlgebra
  let := (genericToCoefficientField hg h.1).toRingHom.toAlgebra
  let : IsScalarTower (genericCoefficientField hg)
      (coefficientField (coefficients d ∘ F) U) (Ultra U) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h.algebraicIndependent.restrictScalars (genericToCoefficientField hg h.1).injective

/-- Independence is preserved under this algebraic extension of scalars. -/
theorem geometricIndependent (hg : GenericFamily d F)
    (h : JointlyGeneric (coefficients d ∘ F) U) :
    letI := (geometricEmbedding hg h.1).toRingHom.toAlgebra
    AlgebraicIndependent (geometricCoefficientField hg) (point U) := by
  let := (genericEmbedding hg h.1).toRingHom.toAlgebra
  let := (geometricEmbedding hg h.1).toRingHom.toAlgebra
  let : IsScalarTower (genericCoefficientField hg) (geometricCoefficientField hg) (Ultra U) :=
    IsScalarTower.of_algebraMap_eq (fun x => (geometricEmbedding_algebraMap hg h.1 x).symm)
  exact (genericIndependent hg h).extendScalars (geometricCoefficientField hg)

end
end ER.NF
