import ER.Program

/-!
# Equations for a fixed history with pinned endpoints

Use one variable per coordinate at each time. The pins and unchanged
coordinates give linear equations. A gate equation is the difference of
two renamed copies of F after extending its coefficients from ℝ to ℂ.
The number of steps does not change the degree bound.
-/

namespace ER.Program

open MvPolynomial
open UniformBombieriLang.UniformBounds.GeneralPosition

variable {a b m : ℕ}

/-- Evaluate the two chosen coordinates of gate i at time t symbolically. -/
noncomputable def slotPolynomial (g : Program a b m) (F : Poly)
    (i : Fin m) (t : Fin (m+1)) : MvPolynomial (Fin (size a b m)) ℂ :=
  rename ![cell t (g.xSlot i), cell t (g.ySlot i)]
    (MvPolynomial.map (algebraMap ℝ ℂ) F)

theorem slotPolynomial_degree (g : Program a b m) (F : Poly)
    (i : Fin m) (t : Fin (m+1)) :
    (g.slotPolynomial F i t).totalDegree ≤ F.totalDegree := by
  apply (totalDegree_rename_le _ _).trans
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem eval_slotPolynomial (g : Program a b m) (F : Poly)
    (i : Fin m) (t : Fin (m+1)) (z : Fin (size a b m) → ℂ) :
    eval z (g.slotPolynomial F i t) =
      aeval ![atTime z t (g.xSlot i), atTime z t (g.ySlot i)] F := by
  have he : z ∘ ![cell t (g.xSlot i), cell t (g.ySlot i)] =
      ![atTime z t (g.xSlot i), atTime z t (g.ySlot i)] := by
    funext j
    fin_cases j <;> rfl
  rw [slotPolynomial, eval_rename, he, eval_map, aeval_eq_eval₂Hom]
  rfl

/-- The two sets of endpoint equations, the copies of unchanged coordinates
and the prescribed equality of the two slot values. -/
def equations (g : Program a b m) (F : Poly) (l r : Fin (width a b) → ℂ) :
    Set (MvPolynomial (Fin (size a b m)) ℂ) :=
  {P |
    (∃ j, P = X (cell 0 j) - C (l j)) ∨
    (∃ j, P = X (cell (Fin.last m) j) - C (r j)) ∨
    (∃ i j, j ≠ g.xSlot i ∧ j ≠ g.ySlot i ∧
      P = X (cell i.castSucc j) - X (cell i.succ j)) ∨
    (∃ i : Fin m, P = g.slotPolynomial F i i.castSucc - g.slotPolynomial F i i.succ)}

theorem equations_degree (g : Program a b m) (F : Poly)
    (l r : Fin (width a b) → ℂ) {σ : ℕ} (hs : 1 ≤ σ) (hd : F.totalDegree ≤ σ) :
    ∀ P ∈ g.equations F l r, P.totalDegree ≤ σ := by
  rintro P (⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, _, _, rfl⟩ | ⟨i, rfl⟩)
  · exact (totalDegree_sub _ _).trans (by simpa using hs)
  · exact (totalDegree_sub _ _).trans (by simpa using hs)
  · exact (totalDegree_sub _ _).trans (by simpa using hs)
  · exact (totalDegree_sub _ _).trans (max_le
      ((g.slotPolynomial_degree F i _).trans hd) ((g.slotPolynomial_degree F i _).trans hd))

theorem fiber_eq_zeroSet (g : Program a b m) (F : Poly)
    (l r : Fin (width a b) → ℂ) :
    g.fiber F l r = {z | ∀ P ∈ g.equations F l r, eval z P = 0} := by
  ext z
  constructor
  · rintro ⟨hl, hr, hc⟩ P (⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨i, j, hj, hk, rfl⟩ | ⟨i, rfl⟩)
    · rw [map_sub, eval_X, eval_C, sub_eq_zero]
      exact congrFun hl j
    · rw [map_sub, eval_X, eval_C, sub_eq_zero]
      exact congrFun hr j
    · rw [map_sub, eval_X, eval_X, sub_eq_zero]
      exact (hc i).1 j hj hk
    · rw [map_sub, eval_slotPolynomial, eval_slotPolynomial, sub_eq_zero]
      exact (hc i).2
  · intro hz
    refine ⟨?_, ?_, fun i => ⟨?_, ?_⟩⟩
    · funext j
      have he := hz _ (Or.inl ⟨j, rfl⟩)
      rw [map_sub, eval_X, eval_C, sub_eq_zero] at he
      exact he
    · funext j
      have he := hz _ (Or.inr (Or.inl ⟨j, rfl⟩))
      rw [map_sub, eval_X, eval_C, sub_eq_zero] at he
      exact he
    · intro j hj hk
      have he := hz _ (Or.inr (Or.inr (Or.inl ⟨i, j, hj, hk, rfl⟩)))
      rw [map_sub, eval_X, eval_X, sub_eq_zero] at he
      exact he
    · have he := hz _ (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
      rw [map_sub, eval_slotPolynomial, eval_slotPolynomial, sub_eq_zero] at he
      exact he

/-- Degree bound in the exact format of the uniform arithmetic input. -/
theorem cutOut (g : Program a b m) (F : Poly) (l r : Fin (width a b) → ℂ)
    {σ : ℕ} (hs : 1 ≤ σ) (hd : F.totalDegree ≤ σ) :
    CutOutInWeight σ (g.fiber F l r) :=
  ⟨g.equations F l r, g.equations_degree F l r hs hd, g.fiber_eq_zeroSet F l r⟩

end ER.Program
