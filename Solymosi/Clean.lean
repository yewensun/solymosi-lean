import ER.NF.Clean
import Solymosi.Models

/-!
# Trim constant rows

Only variation in the second coordinate is needed. The argument uses the
difference of two column polynomials, as in ER.NF.Polynomial. This applies
to separated forms as well as to the general collision networks.
-/

namespace Solymosi

open ER.NF Polynomial

def Varies (F : Poly) : Prop :=
  ¬ ∀ x y : ℂ, table F x y = table F x 0

private theorem line (F : Poly) (u v : Polynomial ℂ)
    (hu : u.natDegree ≤ 1) (hv : v.natDegree ≤ 1) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ F.totalDegree ∧
      ∀ t : ℂ, q.eval t = table F (u.eval t) (v.eval t) := by
  refine ⟨MvPolynomial.aeval ![u,v] F, ?_, ?_⟩
  · have hd : ∀ i : Fin 2, (![u,v] i).natDegree ≤ 1 := by
      intro i
      fin_cases i
      · exact hu
      · exact hv
    simpa only [mul_one] using MvPolynomial.aeval_natDegree_le F le_rfl ![u,v] hd
  · intro t
    unfold table
    induction F using MvPolynomial.induction_on with
    | C a => simp [Polynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => fin_cases i <;> simp [hp]

private theorem column (F : Poly) (y : ℂ) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ F.totalDegree ∧
      ∀ x : ℂ, q.eval x = table F x y := by
  simpa using line F X (C y) (by simp) (by simp)

/-- Outside the roots of one nonzero column difference every row
has at most the total degree many preimages of a fixed value. -/
theorem Varies.exceptional_rows {F : Poly} (hf : Varies F) :
    ∃ R : Finset ℂ, R.card ≤ F.totalDegree ∧
      ∀ x ∉ R, ∀ (B : Finset ℂ) (z : ℂ),
        (B.filter fun y => table F x y = z).card ≤ F.totalDegree := by
  unfold Varies at hf
  push Not at hf
  obtain ⟨a,b,hab⟩ := hf
  obtain ⟨u,hu,eu⟩ := column F b
  obtain ⟨v,hv,ev⟩ := column F 0
  have hn : u - v ≠ 0 := by
    intro he
    apply hab
    rw [← eu, ← ev, sub_eq_zero.mp he]
  let R := (u-v).roots.toFinset
  have hR : R.card ≤ F.totalDegree :=
    ((u-v).roots.toFinset_card_le.trans (u-v).card_roots').trans
      ((natDegree_sub_le u v).trans (max_le hu hv))
  refine ⟨R, hR, ?_⟩
  intro x hx B z
  obtain ⟨q,hq,eq⟩ : ∃ q : Polynomial ℂ, q.natDegree ≤ F.totalDegree ∧
      ∀ y : ℂ, q.eval y = table F x y := by
    simpa using line F (C x) X (by simp) (by simp)
  have hne : q - C z ≠ 0 := by
    intro he
    apply hx
    apply Multiset.mem_toFinset.mpr
    rw [mem_roots hn, IsRoot.def, eval_sub, eu, ev, ← eq, ← eq, sub_eq_zero.mp he]
    simp
  have hd : (q - C z).natDegree ≤ F.totalDegree :=
    (natDegree_sub_le _ _).trans (max_le hq (by simp))
  refine (Finset.card_le_card ?_).trans (((q - C z).roots.toFinset_card_le.trans
    (q - C z).card_roots').trans hd)
  intro y hy
  rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_C, eq]
  exact sub_eq_zero.mpr (Finset.mem_filter.mp hy).2

theorem clean_subset (F : Poly) (hf : Varies F) (A B : Finset ℂ)
    (hAB : A.card = B.card) (hd : 2 * F.totalDegree ≤ A.card) :
    ∃ A' B' : Finset ℂ, A' ⊆ A ∧ B' ⊆ B ∧ A'.card = B'.card ∧
      A.card ≤ 2 * A'.card ∧ Clean F A' B' ∧ imageSize F A' B' ≤ imageSize F A B := by
  obtain ⟨R,hR,hrow⟩ := hf.exceptional_rows
  have hr : A.card - F.totalDegree ≤ (A \ R).card :=
    (Nat.sub_le_sub_left hR _).trans (Finset.le_card_sdiff R A)
  obtain ⟨A', ha, hca⟩ := Finset.exists_subset_card_eq hr
  have hA : A' ⊆ A := ha.trans Finset.sdiff_subset
  obtain ⟨B',hB,hcb⟩ := Finset.exists_subset_card_eq (show A'.card ≤ B.card by omega)
  refine ⟨A',B',hA,hB,hcb.symm,by omega,?_,?_⟩
  · intro x hx z
    exact hrow x (Finset.mem_sdiff.mp (ha hx)).2 B' z
  · exact Finset.card_le_card (Finset.image_subset_image (Finset.product_subset_product hA hB))

private theorem varying_eval (v : Polynomial ℂ) (hv : 0 < v.natDegree) :
    ¬ ∀ y : ℂ, v.eval y = v.eval 0 := by
  intro h
  have he : v = C (v.eval 0) := Polynomial.funext fun y => by rw [eval_C, h]
  exact (Nat.ne_of_gt hv) ((congrArg natDegree he).trans (natDegree_C _))

theorem varies_addPoly (u v : Polynomial ℂ) (hv : 0 < v.natDegree) :
    Varies (addPoly u v) := by
  intro h
  apply varying_eval v hv
  intro y
  have he := h 0 y
  simp only [table, addPoly, ← MvPolynomial.aeval_eq_eval, map_add,
    ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at he
  exact add_left_cancel he

theorem varies_mulPoly (u v : Polynomial ℂ) (hu : 0 < u.natDegree) (hv : 0 < v.natDegree) :
    Varies (mulPoly u v) := by
  obtain ⟨x,hx⟩ : ∃ x : ℂ, u.eval x ≠ 0 := by
    by_contra! hn
    have he : u = 0 := Polynomial.funext fun x => by simp [hn]
    simp [he] at hu
  intro h
  apply varying_eval v hv
  intro y
  have he := h x y
  simp only [table, mulPoly, ← MvPolynomial.aeval_eq_eval, map_mul,
    ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at he
  exact mul_left_cancel₀ hx he

end Solymosi
