import Solymosi.Statement

/-!
# Degree and cardinality estimates for separated representations

A restriction to a line bounds the two inner degrees and the outer degree
using only the pointwise representation of the bivariate polynomial.
-/

namespace Solymosi.Reduction

open Polynomial

variable {F : ER.CPoly} {P U V : Polynomial ℂ} {d : ℕ}

/-- Slicing in the first variable preserves the total-degree bound. -/
private theorem slice_degree (b : ℂ) (p : Polynomial ℂ)
    (h : ∀ x : ℂ, MvPolynomial.eval ![x,b] F = p.eval x) :
    p.natDegree ≤ F.totalDegree := by
  let v : Fin 2 → Polynomial ℂ := ![X, C b]
  have hd : ∀ i, (v i).natDegree ≤ 1 := by
    intro i
    fin_cases i <;> simp [v]
  have he : ∀ x : ℂ, (MvPolynomial.aeval v F).eval x = MvPolynomial.eval ![x,b] F := by
    intro x
    clear h
    induction F using MvPolynomial.induction_on with
    | C a => simp [Polynomial.algebraMap_eq]
    | add f g hf hg => simp [hf, hg]
    | mul_X f i hf => fin_cases i <;> simp [v] at hf ⊢ <;> simp [hf]
  have hp : p = MvPolynomial.aeval v F :=
    Polynomial.funext fun x => ((he x).trans (h x)).symm
  rw [hp]
  simpa only [mul_one] using MvPolynomial.aeval_natDegree_le F le_rfl v hd

theorem sum_degrees (hd : F.totalDegree ≤ d)
    (h : ∀ x y : ℂ, MvPolynomial.eval ![x,y] F = P.eval (U.eval x + V.eval y)) :
    P.natDegree * U.natDegree ≤ d ∧ P.natDegree * V.natDegree ≤ d := by
  have h₁ := slice_degree (F := F) 0 (P.comp (U + C (V.eval 0))) (by
    intro x
    rw [h, eval_comp, eval_add, eval_C])
  have h₂ := slice_degree (F := ER.flipOver F) 0 (P.comp (V + C (U.eval 0))) (by
    intro y
    rw [ER.eval_flipOver, h, eval_comp, eval_add, eval_C, add_comm])
  rw [natDegree_comp, natDegree_add_C] at h₁
  rw [natDegree_comp, natDegree_add_C, ER.flipOver_totalDegree] at h₂
  exact ⟨h₁.trans hd, h₂.trans hd⟩

private theorem exists_eval_ne_zero (h : 0 < U.natDegree) :
    ∃ x : ℂ, U.eval x ≠ 0 := by
  by_contra! h'
  have he : U = 0 := Polynomial.funext fun x => by simp [h']
  simp [he] at h

theorem prod_degrees (hd : F.totalDegree ≤ d)
    (hu : 0 < U.natDegree) (hv : 0 < V.natDegree)
    (h : ∀ x y : ℂ, MvPolynomial.eval ![x,y] F = P.eval (U.eval x * V.eval y)) :
    P.natDegree * U.natDegree ≤ d ∧ P.natDegree * V.natDegree ≤ d := by
  obtain ⟨a, ha⟩ := exists_eval_ne_zero hu
  obtain ⟨b, hb⟩ := exists_eval_ne_zero hv
  have h₁ := slice_degree (F := F) b (P.comp (U * C (V.eval b))) (by
    intro x
    rw [h, eval_comp, eval_mul, eval_C])
  have h₂ := slice_degree (F := ER.flipOver F) a (P.comp (C (U.eval a) * V)) (by
    intro y
    rw [ER.eval_flipOver, h, eval_comp, eval_mul, eval_C])
  rw [natDegree_comp, natDegree_mul_C hb] at h₁
  rw [natDegree_comp, natDegree_C_mul ha, ER.flipOver_totalDegree] at h₂
  exact ⟨h₁.trans hd, h₂.trans hd⟩

/-- A nonconstant outer polynomial has at most its degree many preimages per value. -/
theorem outer_card (hp : 0 < P.natDegree) (hd : P.natDegree ≤ d)
    (H : ℂ → ℂ → ℂ) (h : ∀ x y : ℂ, MvPolynomial.eval ![x,y] F = P.eval (H x y))
    (A : Finset ℂ) :
    ((A ×ˢ A).image (fun z => H z.1 z.2)).card ≤ d * ER.NF.imageSize F A A := by
  let S := (A ×ˢ A).image (fun z => H z.1 z.2)
  have hcard : S.card ≤ d * (S.image (fun x => P.eval x)).card := by
    apply Finset.card_le_mul_card_image
    intro z _
    have hn : P - C z ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he, natDegree_C] at hp
      exact (lt_irrefl _ hp)
    have hr : (P - C z).roots.card ≤ P.natDegree :=
      card_roots_sub_C' (natDegree_pos_iff_degree_pos.mp hp)
    refine (Finset.card_le_card ?_).trans ((P - C z).roots.toFinset_card_le.trans (hr.trans hd))
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hn, IsRoot.def, eval_sub, eval_C]
    exact sub_eq_zero.mpr (Finset.mem_filter.mp hx).2
  simpa only [S, Finset.image_image, Function.comp_def, ER.NF.imageSize, ER.NF.table, h] using hcard

end Solymosi.Reduction
