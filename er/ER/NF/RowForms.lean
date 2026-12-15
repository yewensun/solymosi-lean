import ER.NF.RowLang
import ER.RowForms

/-!
Complex row collision equations. The equation and exceptional locus depend
only on the polynomial. The weight also accounts for the input field degree.
-/

namespace ER.NF

open MvPolynomial
open UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

/-- The row collision set in the original two column coordinates. -/
def rowCollisionSet (F : Poly) (x y : ℂ) : Set (Fin 2 → ℂ) :=
  {z | aeval ![x, z 0] F = aeval ![y, z 1] F}

private noncomputable def rowAt (F : Poly) (x : ℂ) (i : Fin 2) :
    MvPolynomial (Fin 2) ℂ :=
  aeval ![C x, X i] F

noncomputable def rowCollisionEquation (F : Poly) (x y : ℂ) :
    MvPolynomial (Fin 2) ℂ :=
  rowAt F x 0 - rowAt F y 1

private theorem coeff_eq_C (a : ℂ) :
    algebraMap ℂ (MvPolynomial (Fin 2) ℂ) a = C a := rfl

private theorem degree_rowAt (F : Poly) (x : ℂ) (i : Fin 2) :
    (rowAt F x i).totalDegree ≤ F.totalDegree := by
  let f : Fin 2 → MvPolynomial (Fin 2) ℂ := ![C x, X i]
  have hf : ∀ j, (f j).totalDegree ≤ 1 := by
    intro j
    fin_cases j
    · exact (totalDegree_C (σ := Fin 2) x).le.trans (Nat.zero_le 1)
    · exact (totalDegree_X (R := ℂ) i).le
  change (aeval f F).totalDegree ≤ F.totalDegree
  conv_lhs => rw [F.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [aeval_monomial, coeff_eq_C]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hs)
  apply Finset.sum_le_sum
  intro j _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (s j) (hf j)).trans_eq (mul_one _))

theorem degree_rowCollisionEquation (F : Poly) (x y : ℂ) :
    (rowCollisionEquation F x y).totalDegree ≤ F.totalDegree :=
  (totalDegree_sub _ _).trans (max_le (degree_rowAt F x 0) (degree_rowAt F y 1))

private theorem eval_rowAt (F : Poly) (x : ℂ) (i : Fin 2) (z : Fin 2 → ℂ) :
    eval z (rowAt F x i) = aeval ![x, z i] F := by
  unfold rowAt
  induction F using MvPolynomial.induction_on with
  | C a => rw [aeval_C, coeff_eq_C, eval_C, aeval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, hp]
    congr 1
    fin_cases j <;> simp

theorem rowCollisionSet_eq (F : Poly) (x y : ℂ) :
    rowCollisionSet F x y = {z | eval z (rowCollisionEquation F x y) = 0} := by
  ext z
  simp only [rowCollisionSet, rowCollisionEquation, Set.mem_ofPred_eq, map_sub,
    eval_rowAt, sub_eq_zero]

theorem rowCollision_cutout (l : ℕ) (F : Poly) (x y : ℂ) {d : ℕ} (hd : F.totalDegree ≤ d) :
    CutOutInWeight (d + 2 + l) (rowCollisionSet F x y) := by
  refine ⟨{rowCollisionEquation F x y}, ?_, ?_⟩
  · intro P hP
    rw [Set.mem_singleton_iff] at hP
    subst P
    exact (degree_rowCollisionEquation F x y).trans (hd.trans (by omega))
  · simp only [Set.forall_mem_singleton, rowCollisionSet_eq]

theorem mem_rowCollisionSet_iff (F : Poly) (x y a b : ℂ) :
    ![a, b] ∈ rowCollisionSet F x y ↔ table F x a = table F y b := by
  change aeval ![x, a] F = aeval ![y, b] F ↔ _
  simp only [aeval_eq_eval, table]

/-- For the row geometry test it suffices to construct forms on the nontrivial
closed irreducible subsets of the collision set. -/
theorem rowGeometry_of_bounded_forms (l : ℕ) (F : Poly) {d C : ℕ} (hd : F.totalDegree ≤ d)
    (q : MvPolynomial (Fin 2) ℂ) (hq : q ≠ 0) (hqdeg : q.totalDegree ≤ C)
    (hforms : ∀ x y : ℂ, eval ![x, y] q ≠ 0 →
      ∀ Z, Irred (rowCollisionSet F x y) Z → CutOutInWeight (ack 23 (d + 2 + l + 1)) Z →
        Z.Nontrivial → HasCoordinateForms Z) :
    RowGeometry F C (d + 2 + l) := by
  refine ⟨q, hq, hqdeg, by omega, ?_⟩
  intro x y hxy
  refine ⟨rowCollisionSet F x y, rowCollision_cutout l F x y hd, ?_, ?_⟩
  · intro Z hi hdeg hn
    by_contra hs
    have hz := Set.not_subsingleton_iff.mp hs
    exact hn 2 ((hforms x y hxy Z hi hdeg hz).dominates hz)
  · intro a b
    exact (mem_rowCollisionSet_iff F x y a b).mpr

theorem rowGeometry_of_forms (l : ℕ) (F : Poly) {d C : ℕ} (hd : F.totalDegree ≤ d)
    (q : MvPolynomial (Fin 2) ℂ) (hq : q ≠ 0) (hqdeg : q.totalDegree ≤ C)
    (hforms : ∀ x y : ℂ, eval ![x, y] q ≠ 0 →
      ∀ Z, Irred (rowCollisionSet F x y) Z → Z.Nontrivial → HasCoordinateForms Z) :
    RowGeometry F C (d + 2 + l) :=
  rowGeometry_of_bounded_forms l F hd q hq hqdeg
    (fun x y hxy Z hi _ => hforms x y hxy Z hi)

private theorem subset_rowEquation {F : Poly} {x y : ℂ} {Z : Set (Fin 2 → ℂ)}
    (hi : Irred (rowCollisionSet F x y) Z) :
    Z ⊆ {z | eval z (rowCollisionEquation F x y) = 0} := by
  rw [← rowCollisionSet_eq]
  obtain ⟨_, heq⟩ := hi.1
  rw [heq]
  exact fun _ hz => hz.1

/-- A generic tuple for the whole curve already implies irreducibility of its
zero set, so repeated factors in a nonzero equation cause no problem. -/
theorem rowGeometry_of_curve_forms (l : ℕ) (F : Poly) {d C : ℕ} (hd : F.totalDegree ≤ d)
    (q : MvPolynomial (Fin 2) ℂ) (hq : q ≠ 0) (hqdeg : q.totalDegree ≤ C)
    (hforms : ∀ x y : ℂ, eval ![x, y] q ≠ 0 →
      rowCollisionEquation F x y ≠ 0 ∧ HasCoordinateForms (rowCollisionSet F x y)) :
    RowGeometry F C (d + 2 + l) := by
  apply rowGeometry_of_bounded_forms l F hd q hq hqdeg
  intro x y hxy Z hi hdeg hz
  obtain ⟨hp, hf⟩ := hforms x y hxy
  rw [rowCollisionSet_eq] at hf
  rw [eq_plane_curve_of_forms hp hf hi hdeg hz (subset_rowEquation hi)]
  exact hf

/-- In the reducible case it suffices to check the irreducible factors,
regardless of how many times they occur in the row collision equation. -/
theorem rowGeometry_of_factor_forms (l : ℕ) (F : Poly) {d C : ℕ} (hd : F.totalDegree ≤ d)
    (q : MvPolynomial (Fin 2) ℂ) (hq : q ≠ 0) (hqdeg : q.totalDegree ≤ C)
    (hforms : ∀ x y : ℂ, eval ![x, y] q ≠ 0 →
      rowCollisionEquation F x y ≠ 0 ∧
        ∀ P, Irreducible P → P ∣ rowCollisionEquation F x y →
          HasCoordinateForms {z : Fin 2 → ℂ | eval z P = 0}) :
    RowGeometry F C (d + 2 + l) := by
  apply rowGeometry_of_bounded_forms l F hd q hq hqdeg
  intro x y hxy Z hi hdeg hz
  obtain ⟨hp, hf⟩ := hforms x y hxy
  obtain ⟨P, hP, hdiv, hsub⟩ := collision_factor hi _ hp
    (fun z h => subset_rowEquation hi h)
  rw [eq_plane_curve_of_nontrivial hP hi hdeg hz (fun _ h => hsub _ h)]
  exact hf P hP hdiv

/-- Absorb constant rows into the polynomial exceptional locus. -/
theorem rowCollision_cutoff (F : Poly) (hf : ¬ Special F) {d c : ℕ}
    (hd : F.totalDegree ≤ d) (q : MvPolynomial (Fin 2) ℂ)
    (hq : q ≠ 0) (hqdeg : q.totalDegree ≤ c) :
    ∃ r : MvPolynomial (Fin 2) ℂ, r ≠ 0 ∧ r.totalDegree ≤ c + d ∧
      ∀ x y : ℂ, eval ![x, y] r ≠ 0 →
        rowCollisionEquation F x y ≠ 0 ∧ eval ![x, y] q ≠ 0 := by
  obtain ⟨E, hE, hbound⟩ := table_slice_bound F hf
  let f : ℂ → MvPolynomial (Fin 2) ℂ := fun a => X 0 - C a
  have hprod : (∏ a ∈ E, f a) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro a _ ha
    have he := congrArg totalDegree (sub_eq_zero.mp ha)
    rw [totalDegree_X, totalDegree_C] at he
    exact one_ne_zero he
  have hdeg : (∏ a ∈ E, f a).totalDegree ≤ d := by
    apply (totalDegree_finsetProd E f).trans
    calc
      _ ≤ ∑ _a ∈ E, 1 := by
        apply Finset.sum_le_sum
        intro a _
        exact (totalDegree_sub _ _).trans (by rw [totalDegree_X, totalDegree_C]; decide)
      _ = E.card := by simp
      _ ≤ d := hE.trans hd
  refine ⟨q * ∏ a ∈ E, f a, mul_ne_zero hq hprod,
    (totalDegree_mul _ _).trans (Nat.add_le_add hqdeg hdeg), ?_⟩
  intro x y hxy
  rw [map_mul, map_prod, mul_ne_zero_iff] at hxy
  have hx : x ∉ E := by
    intro h
    apply hxy.2
    apply Finset.prod_eq_zero h
    rw [show f x = X 0 - C x from rfl, map_sub, eval_X, eval_C]
    exact sub_self _
  refine ⟨?_, hxy.1⟩
  intro heq
  obtain ⟨B, hB⟩ := Infinite.exists_subset_card_eq ℂ (F.totalDegree + 1)
  have hconst (a : ℂ) : table F x a = table F y 0 := by
    apply (mem_rowCollisionSet_iff F x y a 0).mp
    rw [rowCollisionSet_eq, heq]
    exact map_zero _
  have hb := hbound x hx B (table F y 0)
  rw [Finset.filter_true_of_mem (fun a _ => hconst a), hB] at hb
  exact Nat.not_succ_le_self _ hb

/-- With nonspeciality, forms on the whole collision set are sufficient
without a separate nonvanishing assumption on the row equation. -/
theorem rowGeometry_of_nonspecial_curve_forms (l : ℕ) (F : Poly) (hf : ¬ Special F) {d C : ℕ}
    (hd : F.totalDegree ≤ d) (q : MvPolynomial (Fin 2) ℂ)
    (hq : q ≠ 0) (hqdeg : q.totalDegree ≤ C)
    (hforms : ∀ x y : ℂ, eval ![x, y] q ≠ 0 →
      HasCoordinateForms (rowCollisionSet F x y)) : RowGeometry F (C + d) (d + 2 + l) := by
  obtain ⟨r, hr, hrdeg, h⟩ := rowCollision_cutoff F hf hd q hq hqdeg
  apply rowGeometry_of_curve_forms l F hd r hr hrdeg
  intro x y hxy
  obtain ⟨hn, hg⟩ := h x y hxy
  exact ⟨hn, hforms x y hg⟩

theorem rowGeometry_of_nonspecial_factor_forms (l : ℕ) (F : Poly) (hf : ¬ Special F) {d C : ℕ}
    (hd : F.totalDegree ≤ d) (q : MvPolynomial (Fin 2) ℂ)
    (hq : q ≠ 0) (hqdeg : q.totalDegree ≤ C)
    (hforms : ∀ x y : ℂ, eval ![x, y] q ≠ 0 →
      ∀ P, Irreducible P → P ∣ rowCollisionEquation F x y →
        HasCoordinateForms {z : Fin 2 → ℂ | eval z P = 0}) : RowGeometry F (C + d) (d + 2 + l) := by
  obtain ⟨r, hr, hrdeg, h⟩ := rowCollision_cutoff F hf hd q hq hqdeg
  apply rowGeometry_of_factor_forms l F hd r hr hrdeg
  intro x y hxy
  obtain ⟨hn, hg⟩ := h x y hxy
  exact ⟨hn, hforms x y hg⟩

end ER.NF
