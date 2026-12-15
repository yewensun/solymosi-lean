import Solymosi.ReductionDegree

/-!
# Exceptional and nondegenerate cases of the diagonal reduction
-/

namespace Solymosi.Reduction

open Polynomial

variable {F : ER.CPoly} {P U V : Polynomial ℂ}

private theorem slice_eval (v : Fin 2 → Polynomial ℂ) (x : ℂ) :
    (MvPolynomial.aeval v F).eval x = MvPolynomial.eval (fun i => (v i).eval x) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

private theorem depends_on_x (hf : ¬ Exceptional F) :
    ¬ ∀ x y : ℂ, MvPolynomial.eval ![x,y] F = MvPolynomial.eval ![0,y] F := by
  intro h
  apply hf
  refine Or.inl ⟨MvPolynomial.aeval ![0,X] F, 0, 1, ?_⟩
  intro x y
  have hv : (fun i => ((![0,X] : Fin 2 → Polynomial ℂ) i).eval y) = ![0,y] := by
    funext i
    fin_cases i <;> simp
  rw [zero_mul, one_mul, zero_add, slice_eval, hv, h x y]

private theorem depends_on_y (hf : ¬ Exceptional F) :
    ¬ ∀ x y : ℂ, MvPolynomial.eval ![x,y] F = MvPolynomial.eval ![x,0] F := by
  intro h
  apply hf
  refine Or.inl ⟨MvPolynomial.aeval ![X,0] F, 1, 0, ?_⟩
  intro x y
  have hv : (fun i => ((![X,0] : Fin 2 → Polynomial ℂ) i).eval x) = ![x,0] := by
    funext i
    fin_cases i <;> simp
  rw [one_mul, zero_mul, add_zero, slice_eval, hv, h x y]

/-- A univariate table includes constant outer and constant inner factors. -/
theorem positive_degrees (hf : ¬ Exceptional F) (op : ℂ → ℂ → ℂ)
    (h : ∀ x y : ℂ, MvPolynomial.eval ![x,y] F = P.eval (op (U.eval x) (V.eval y))) :
    0 < P.natDegree ∧ 0 < U.natDegree ∧ 0 < V.natDegree := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hp
    apply depends_on_x hf
    intro x y
    rw [h, h, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp), eval_C, eval_C]
  · by_contra! hu
    apply depends_on_x hf
    intro x y
    rw [h, h, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hu), eval_C, eval_C]
  · by_contra! hv
    apply depends_on_y hf
    intro x y
    rw [h, h, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hv), eval_C, eval_C]

theorem sum_nonlinear (hf : ¬ Exceptional F)
    (h : ∀ x y : ℂ, MvPolynomial.eval ![x,y] F = P.eval (U.eval x + V.eval y)) :
    2 ≤ U.natDegree ∨ 2 ≤ V.natDegree := by
  by_contra! hle
  apply hf
  refine Or.inl ⟨P.comp (X + C (U.coeff 0 + V.coeff 0)), U.coeff 1, V.coeff 1, ?_⟩
  intro x y
  rw [h, eval_comp, eval_add, eval_X, eval_C]
  congr 1
  conv_lhs =>
    rw [eq_X_add_C_of_natDegree_le_one (p := U) (by omega),
      eq_X_add_C_of_natDegree_le_one (p := V) (by omega)]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

/-- Over the complex numbers, a nonconstant polynomial without two distinct
roots is a scalar multiple of a positive power of an affine linear form. -/
private theorem shifted_power (hu : 0 < U.natDegree) (hr : ¬ TwoRoots U) :
    ∃ a : ℂ, ∀ x : ℂ, U.eval x = U.leadingCoeff * (x + a) ^ U.natDegree := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root U (natDegree_pos_iff_degree_pos.mp hu).ne'
  have hn : U ≠ 0 := by intro h; simp [h] at hu
  have hs := IsAlgClosed.splits U
  have hm : U.roots = Multiset.replicate U.natDegree a := by
    refine Multiset.eq_replicate.mpr ⟨splits_iff_card_roots.mp hs, ?_⟩
    intro b hb
    by_contra he
    exact hr ⟨b,a,he,(mem_roots hn).mp hb,ha⟩
  have he := hs.eq_prod_roots
  rw [hm, Multiset.map_replicate, Multiset.prod_replicate] at he
  refine ⟨-a, fun x => ?_⟩
  conv_lhs => rw [he]
  rw [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_C, sub_eq_add_neg]

theorem prod_two_roots (hf : ¬ Exceptional F) (hu : 0 < U.natDegree) (hv : 0 < V.natDegree)
    (h : ∀ x y : ℂ, MvPolynomial.eval ![x,y] F = P.eval (U.eval x * V.eval y)) :
    TwoRoots U ∨ TwoRoots V := by
  by_contra! hno
  obtain ⟨a,ha⟩ := shifted_power hu hno.1
  obtain ⟨b,hb⟩ := shifted_power hv hno.2
  apply hf
  refine Or.inr ⟨P.comp (C (U.leadingCoeff * V.leadingCoeff) * X), a, b,
    U.natDegree, V.natDegree, hu, hv, ?_⟩
  intro x y
  rw [h, ha, hb, eval_comp, eval_mul, eval_C, eval_X, mul_mul_mul_comm]

end Solymosi.Reduction
