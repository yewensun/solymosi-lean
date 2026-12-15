import ER.Dominates

/-!
Bounded equations in a fixed affine parameter space. We choose a basis of
the span of the supplied equations and pad by zero. A single enumeration
of the monomials of degree at most B then works for all the resulting sets.
-/

namespace ER

open MvPolynomial
open UniformBombieriLang.UniformBounds.GeneralPosition

noncomputable section

def equationCount (N B : ℕ) : ℕ :=
  Module.finrank ℂ (restrictTotalDegree (Fin N) ℂ B)

variable {N B : ℕ} {Z : Set (Fin N → ℂ)}

/-- The number of equations is independent of the particular closed set.
The input collection may be infinite or empty. -/
theorem equations_list (h : CutOutInWeight B Z) :
    ∃ P : Fin (equationCount N B) → MvPolynomial (Fin N) ℂ,
      (∀ j, (P j).totalDegree ≤ B) ∧ Z = {z | ∀ j, eval z (P j) = 0} := by
  obtain ⟨T, hT, hZ⟩ := h
  have hle : Submodule.span ℂ T ≤ restrictTotalDegree (Fin N) ℂ B :=
    Submodule.span_le.mpr fun p hp => (mem_restrictTotalDegree _ _ _).mpr (hT p hp)
  let _ : Module.Finite ℂ (Submodule.span ℂ T) :=
    Module.Finite.of_injective _ (Submodule.inclusion_injective hle)
  let m := Module.finrank ℂ (Submodule.span ℂ T)
  have hm : m ≤ equationCount N B := Submodule.finrank_mono hle
  obtain ⟨f, hf, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ T
  let P (j : Fin (equationCount N B)) := if h : j.val < m then f ⟨j.val, h⟩ else 0
  have hP (i : Fin m) : P (Fin.castLE hm i) = f i := dite_eq_left i.isLt
  refine ⟨P, ?_, ?_⟩
  · intro j
    unfold P
    split
    · exact hT _ (hf _)
    · simp
  · rw [hZ]
    ext z
    constructor
    · intro hz j
      unfold P
      split
      · exact hz _ (hf _)
      · exact map_zero _
    · intro hz p hp
      have hker : Submodule.span ℂ (Set.range f) ≤
          LinearMap.ker ((aeval z : MvPolynomial (Fin N) ℂ →ₐ[ℂ] ℂ).toLinearMap) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        change aeval z (f i) = 0
        rw [aeval_eq_eval, ← hP i]
        exact hz _
      rw [hspan] at hker
      have hv : aeval z p = 0 := hker (Submodule.subset_span hp)
      rwa [aeval_eq_eval] at hv

/-- The first coordinate selects an equation, the second a monomial. -/
abbrev EquationSlot (N B : ℕ) :=
  Fin (equationCount N B) × Fin (equationCount N B)

def equationExponents (N B : ℕ) : Set (Fin N →₀ ℕ) :=
  {s | s.sum (fun _ e => e) ≤ B}

def equationExponentEquiv (N B : ℕ) :
    Fin (equationCount N B) ≃ equationExponents N B := by
  let b : Module.Basis (equationExponents N B) ℂ (restrictTotalDegree (Fin N) ℂ B) :=
    basisRestrictSupport ℂ (equationExponents N B)
  letI : Finite (equationExponents N B) := b.linearIndependent.finite
  letI := Fintype.ofFinite (equationExponents N B)
  exact (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm).symm

def equationExponent (N B : ℕ) (i : Fin (equationCount N B)) : Fin N →₀ ℕ :=
  (equationExponentEquiv N B i).val

theorem equationExponent_injective (N B : ℕ) : Function.Injective (equationExponent N B) :=
  Subtype.val_injective.comp (equationExponentEquiv N B).injective

def equationAt (N B : ℕ) (t : EquationSlot N B → ℂ) (j : Fin (equationCount N B)) :
    MvPolynomial (Fin N) ℂ :=
  ∑ i, monomial (equationExponent N B i) (t (j, i))

theorem degree_equationAt (t : EquationSlot N B → ℂ) (j : Fin (equationCount N B)) :
    (equationAt N B t j).totalDegree ≤ B := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_monomial_le _ _).trans (equationExponentEquiv N B i).property

/-- Each coefficient is exactly the corresponding coordinate projection. -/
theorem coeff_equationAt (t : EquationSlot N B → ℂ) (j i : Fin (equationCount N B)) :
    (equationAt N B t j).coeff (equationExponent N B i) = t (j, i) := by
  unfold equationAt
  rw [coeff_sum, Finset.sum_eq_single i]
  · rw [coeff_monomial, ite_eq_left rfl]
  · intro k _ hki
    rw [coeff_monomial, ite_eq_right ((equationExponent_injective N B).ne hki)]
  · simp

def equationParameters (N B : ℕ)
    (P : Fin (equationCount N B) → MvPolynomial (Fin N) ℂ) : EquationSlot N B → ℂ :=
  fun ji => (P ji.1).coeff (equationExponent N B ji.2)

theorem equationParameters_equationAt (t : EquationSlot N B → ℂ) :
    equationParameters N B (equationAt N B t) = t := by
  funext ji
  exact coeff_equationAt t ji.1 ji.2

theorem equationAt_parameters
    (P : Fin (equationCount N B) → MvPolynomial (Fin N) ℂ)
    (hp : ∀ j, (P j).totalDegree ≤ B) (j : Fin (equationCount N B)) :
    equationAt N B (equationParameters N B P) j = P j := by
  apply MvPolynomial.ext
  intro s
  by_cases hs : s ∈ equationExponents N B
  · obtain ⟨i, hi⟩ := (equationExponentEquiv N B).surjective ⟨s, hs⟩
    have he : equationExponent N B i = s := congrArg Subtype.val hi
    rw [← he, coeff_equationAt]
    rfl
  · have hz (Q : MvPolynomial (Fin N) ℂ) (hd : Q.totalDegree ≤ B) : Q.coeff s = 0 := by
      by_contra hne
      exact hs ((le_totalDegree (mem_support_iff.mpr hne)).trans hd)
    rw [hz _ (degree_equationAt _ _), hz _ (hp j)]

/-- A fixed polynomial on the joint parameter and point space. -/
def universalEquation (N B : ℕ) (j : Fin (equationCount N B)) :
    MvPolynomial (EquationSlot N B ⊕ Fin N) ℂ :=
  ∑ i, X (Sum.inl (j, i)) * rename Sum.inr (monomial (equationExponent N B i) 1)

theorem degree_universalEquation (N B : ℕ) (j : Fin (equationCount N B)) :
    (universalEquation N B j).totalDegree ≤ B + 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_X, Nat.add_comm B]
  apply Nat.add_le_add_left
  exact (totalDegree_rename_le _ _).trans <|
    (totalDegree_monomial_le _ _).trans (equationExponentEquiv N B i).property

theorem eval_universalEquation (t : EquationSlot N B → ℂ) (z : Fin N → ℂ)
    (j : Fin (equationCount N B)) :
    eval (Sum.elim t z) (universalEquation N B j) = eval z (equationAt N B t j) := by
  unfold universalEquation equationAt
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, eval_X, eval_rename, eval_monomial, eval_monomial, one_mul]
  rfl

/-- Every admissible set is a fiber of the same fixed affine family. -/
theorem exists_equation_parameters (h : CutOutInWeight B Z) :
    ∃ t : EquationSlot N B → ℂ,
      Z = {z | ∀ j, eval (Sum.elim t z) (universalEquation N B j) = 0} := by
  obtain ⟨P, hp, hz⟩ := equations_list h
  refine ⟨equationParameters N B P, ?_⟩
  simpa only [eval_universalEquation, equationAt_parameters P hp] using hz

/-- Specializing the parameter coordinates recovers the original degree bound. -/
theorem cutOutInWeight_iff_equation_parameters :
    CutOutInWeight B Z ↔ ∃ t : EquationSlot N B → ℂ,
      Z = {z | ∀ j, eval (Sum.elim t z) (universalEquation N B j) = 0} := by
  refine ⟨exists_equation_parameters, ?_⟩
  rintro ⟨t, rfl⟩
  refine ⟨Set.range (equationAt N B t), ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact degree_equationAt t j
  · simp only [Set.forall_mem_range, eval_universalEquation]

end
end ER
