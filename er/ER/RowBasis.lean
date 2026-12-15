import ER.LogOrder

/-!
# A one-coordinate frame on a row collision curve

The equation P(x) = Q(y) makes the second coordinate algebraic over the
first. Thus a strict estimate over the poles of x suffices, even when the
two polynomials have different degrees.
-/

namespace ER.RowBasis

open IntermediateField Polynomial DiscreteOrder UniformBombieriLang.BirationalTypes

variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {P Q : K[X]} {x y : E}

/-- This implication only needs nonconstancy of Q. -/
theorem algebraic (hQ : 0 < Q.natDegree) (he : aeval x P = aeval y Q) :
    IsAlgebraic (adjoin K {x}) y := by
  let A := adjoin K ({x} : Set E)
  let t : A := ⟨x,mem_adjoin_simple_self K x⟩
  refine ⟨Q.map (algebraMap K A) - C (aeval t P), ?_, ?_⟩
  · intro h
    have hd := congrArg natDegree h
    rw [natDegree_sub_C, natDegree_map, natDegree_zero] at hd
    exact hQ.ne' hd
  · rw [map_sub, aeval_map_algebraMap, aeval_C, ← aeval_algebraMap_apply E]
    exact sub_eq_zero.mpr he.symm

theorem algebraic_over_first (hQ : 0 < Q.natDegree) (he : aeval x P = aeval y Q)
    (hg : adjoin K ({x,y} : Set E) = ⊤) :
    Algebra.IsAlgebraic (adjoin K {x}) E := by
  let A := adjoin K ({x} : Set E)
  have hle : adjoin K {x,y} ≤ (algebraicClosure A E).restrictScalars K := by
    apply adjoin_le_iff.mpr
    rintro a (hx | hy)
    · subst a
      exact mem_algebraicClosure_iff.mpr
        (isAlgebraic_algebraMap (⟨x,mem_adjoin_simple_self K x⟩ : A))
    · rw [Set.mem_singleton_iff] at hy
      subst a
      exact mem_algebraicClosure_iff.mpr (algebraic hQ he)
  rw [hg] at hle
  exact ⟨fun a => mem_algebraicClosure_iff.mp (hle (mem_top (x := a)))⟩

omit [Field E] in
private theorem range_one : Set.range ![x] = {x} := by
  rw [show ![x] = (fun _ : Fin 1 => x) by funext i; fin_cases i; rfl, Set.range_const]

theorem basis (hQ : 0 < Q.natDegree) (he : aeval x P = aeval y Q)
    (hx : Transcendental K x) (hg : adjoin K ({x,y} : Set E) = ⊤) :
    IsTranscendenceBasis K ![x] := by
  apply isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
  refine ⟨algebraicIndependent_iff_transcendental.mpr hx, ?_⟩
  rw [range_one]
  exact ⟨fun a => IntermediateField.isAlgebraic_adjoin_iff.mp
    ((algebraic_over_first hQ he hg).isAlgebraic a)⟩

/-- The strict absolute criterion for a form G (dx)^m on the row field. -/
theorem generalType [CharZero K] (strict : StrictAbsoluteGT)
    (hQ : 0 < Q.natDegree) (he : aeval x P = aeval y Q)
    (hx : Transcendental K x) (hg : adjoin K ({x,y} : Set E) = ⊤)
    (m : ℕ) (G : E) (hm : 0 < m) (hG : G ≠ 0)
    (h : ∀ D : Fin 1 → Derivation K E E, D 0 x = 1 →
      ∀ (O : ValuationSubring E) [IsDiscreteValuationRing O],
        (∀ c : K, algebraMap K E c ∈ O) →
        ∀ d : ℤ, LogOrder.Maximum O D d →
          w O G ≤ (m : ℤ) * d ∧ (0 < w O x → w O G < (m : ℤ) * d)) :
    GeneralType K E := by
  have hb := basis hQ he hx hg
  obtain ⟨D,hD⟩ := FormFrame.exists_dual hb
  have hdx : D 0 x = 1 := by
    simpa [FormFrame.jacobian] using congrArg (fun M : Matrix (Fin 1) (Fin 1) E => M 0 0) hD
  refine strict K E K 1 1 m ![x] D ![x] G ?_ hb hD ?_ hm hG ?_
  · rw [← hg]
    exact fg_adjoin_of_finite (by simp)
  · rw [range_one]
    exact algebraic_over_first hQ he hg
  · intro O _ hk _
    have hj : (FormFrame.jacobian D ![x]).det ≠ 0 := by rw [hD, Matrix.det_one]; exact one_ne_zero
    apply LogOrder.strictBound_of_maximum O D hj hm hG ![x]
    intro d hd
    obtain ⟨hreg,hpole⟩ := h D hdx O hk d hd
    refine ⟨hreg, ?_⟩
    rintro ⟨i,hi⟩
    fin_cases i
    exact hpole hi

end ER.RowBasis
