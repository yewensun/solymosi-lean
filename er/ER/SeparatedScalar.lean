import ER.SeparatedReduction

/-!
# A nonzero constant value at a rational point fixes the extraction degree

The extracted scalar lies in K(x) as soon as some point rational over
K(x) has a nonzero constant value. Its outer power then already decomposes
the row over K(x), so indecomposability forces exponent one.
-/

namespace ER.Separated

open Polynomial
open scoped IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {F : Biv K} {x α : L} {v : K}

/-- Evaluating a generic row at a rational point remains in K(x). -/
theorem row_eval_mem (P : Biv K) (hα : α ∈ K⟮x⟯) :
    (specializeY P x).eval α ∈ K⟮x⟯ := by
  rw [eval_specializeY]
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C]
    exact IntermediateField.algebraMap_mem _ _
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P i hP =>
    rw [map_mul, MvPolynomial.aeval_X]
    apply mul_mem hP
    fin_cases i
    · exact IntermediateField.mem_adjoin_simple_self K x
    · exact hα

/-- A nonzero constant value determines the scalar by a quotient. -/
theorem Extraction.scalar_mem (e : Extraction F x) (hα : α ∈ K⟮x⟯)
    (hv : e.H.eval α = algebraMap K L v) (hv' : v ≠ 0) : e.a ∈ K⟮x⟯ := by
  rw [e.inner, eval_mul, eval_C] at hv
  have hn : (specializeY e.Q x).eval α ≠ 0 :=
    right_ne_zero_of_mul (hv ▸ ?_ : e.a * (specializeY e.Q x).eval α ≠ 0)
  · rw [(eq_div_iff hn).mpr hv]
    exact div_mem (IntermediateField.algebraMap_mem _ _) (row_eval_mem _ hα)
  · exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr hv'

variable [CharZero K]

/-- If the scalar descends to K(x), so does the entire inner polynomial. -/
theorem Extraction.one_of_scalar_mem (e : Extraction F x) (hi : ER.IndecompOver F)
    (hx : Transcendental K x) (ha : e.a ∈ K⟮x⟯) : e.k = 1 := by
  obtain ⟨M,_,_,u,_,hu,_,_,hgen⟩ := rational_derivation K
  obtain ⟨σ,hσ,hc⟩ := generated_row_embedding hx hu hgen
  have hmap (p : K[X]) : σ (aeval u p) = aeval x p := by
    have he := hσ (xp p)
    rw [specializeY_xp_base, specializeY_xp_base, Polynomial.map_C] at he
    exact C_injective he
  obtain ⟨A,B,hab⟩ := (IntermediateField.mem_adjoin_simple_iff K _).mp ha
  let a := aeval u A / aeval u B
  have ha' : σ a = e.a := by rw [show a = _ from rfl, map_div₀, hmap, hmap, ← hab]
  let G := C a * specializeY e.Q u
  have hG : G.map σ = e.H := by
    rw [show G = _ from rfl, Polynomial.map_mul, Polynomial.map_C, ha', hσ, e.inner]
  have he : specializeY F u = aeval G (X ^ e.k + C e.c) := by
    rw [map_add, map_pow, aeval_X, aeval_C, Polynomial.algebraMap_apply, ← sub_eq_iff_eq_add]
    apply Polynomial.map_injective σ σ.injective
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_pow, hσ, hc, hG, e.outer]
  have hk := indecomp_row hi hu hgen he
  rw [natDegree_add_C, natDegree_X_pow] at hk
  exact Nat.le_antisymm hk e.positive

theorem Extraction.vanish_or_one_of_mem (e : Extraction F x) (hi : ER.IndecompOver F)
    (hx : Transcendental K x) (hα : α ∈ K⟮x⟯)
    (hv : e.H.eval α = algebraMap K L v) : v = 0 ∨ e.k = 1 := by
  exact or_iff_not_imp_left.mpr fun hn =>
    e.one_of_scalar_mem hi hx (e.scalar_mem hα hv hn)

/-- A rational point of the extracted row above a constant of K either
lies above zero or forces the outer power to be trivial. -/
theorem Extraction.vanish_or_one (e : Extraction F x) (hi : ER.IndecompOver F)
    (hx : Transcendental K x)
    (hα : ∃ A B : K[X], aeval x B ≠ 0 ∧ α * aeval x B = aeval x A)
    (hv : e.H.eval α = algebraMap K L v) : v = 0 ∨ e.k = 1 := by
  obtain ⟨A,B,hB,hAB⟩ := hα
  apply e.vanish_or_one_of_mem hi hx _ hv
  exact (IntermediateField.mem_adjoin_simple_iff K α).mpr ⟨A,B,(eq_div_iff hB).mpr hAB⟩

end ER.Separated
