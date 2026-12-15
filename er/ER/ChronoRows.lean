import ER.CrossRows
import ER.ChronoOrder

/-!
# Mixed Jacobians in chronological order

The forward sweep uses the initial cut and each gate's output pair.
The reverse sweep uses the final cut and each gate's input pair.
Only the identification of the final cut with the final live vertices
is needed for the pole estimate, so gate polynomials may vary.
-/

noncomputable section

namespace ER.Program

open Matrix MvPolynomial DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E] {a b m : ℕ}
variable (g : Program a b m) (z : Fin (size a b m) → E)
variable (dir : Bool) (P : Fin m → MvPolynomial (Fin 2) k)

/-- The matrix of ordinary boundary and logarithmic slot rows. -/
def chronoRows : Matrix (Fin (dim a b m)) (Vertex a b m) E :=
  Matrix.of (Sum.elim
    (fun j v => if v = g.chronoPerm dir (start j) then 1 else 0)
    (fun i => Slot.logDeriv (g.value z) (g.newX dir i) (g.newY (!dir) i) (P i))
    ∘ finSumFinEquiv.symm)

theorem chronoRows_left_row (j : Fin (width a b)) :
    g.chronoRows z dir P (finSumFinEquiv (.inl j)) =
      fun v => if v = g.chronoPerm dir (start j) then 1 else 0 := by
  funext v
  simp only [chronoRows, Matrix.of_apply, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

theorem chronoRows_right_row (i : Fin m) :
    g.chronoRows z dir P (finSumFinEquiv (.inr i)) =
      Slot.logDeriv (g.value z) (g.newX dir i) (g.newY (!dir) i) (P i) := by
  funext v
  simp only [chronoRows, Matrix.of_apply, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

theorem chronoRows_left (j : Fin (width a b)) (v : Vertex a b m) :
    g.chronoRows z dir P (finSumFinEquiv (.inl j)) v =
      if v = g.chronoPerm dir (start j) then 1 else 0 := by
  rw [chronoRows_left_row]

theorem chronoRows_right (i : Fin m) (v : Vertex a b m) :
    g.chronoRows z dir P (finSumFinEquiv (.inr i)) v =
      Slot.logDeriv (g.value z) (g.newX dir i) (g.newY (!dir) i) (P i) v := by
  rw [chronoRows_right_row]

/-- The slot entering the chronological Jacobian at gate i. -/
def chronoEval (i : Fin m) : E :=
  aeval ![g.value z (g.newX dir i),g.value z (g.newY (!dir) i)] (P i)

/-- Coordinates for the mixed determinant. -/
def chronoArgs : Fin (dim a b m) → E :=
  Sum.elim (fun j => g.value z (g.chronoPerm dir (start j))) (g.chronoEval z dir P)
    ∘ finSumFinEquiv.symm

theorem chronoArgs_left (j : Fin (width a b)) :
    g.chronoArgs z dir P (finSumFinEquiv (.inl j)) =
      g.value z (g.chronoPerm dir (start j)) := by
  rw [chronoArgs, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

theorem chronoArgs_right (i : Fin m) :
    g.chronoArgs z dir P (finSumFinEquiv (.inr i)) = g.chronoEval z dir P i := by
  rw [chronoArgs, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

variable (D : Fin (dim a b m) → Derivation k E E)

theorem jac_chronoRows :
    g.vertexJac z D * (g.chronoRows z dir P)ᵀ =
      Matrix.of fun i j => if j ∈ crossLogs a b m then
        D i (g.chronoArgs z dir P j) / g.chronoArgs z dir P j
        else D i (g.chronoArgs z dir P j) := by
  ext i j
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := width a b) (n := m)).surjective j
  cases j with
  | inl j =>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, chronoRows_left, Matrix.of_apply,
      chronoArgs_left, crossLogs_left, ↓reduceIte]
    simp [mul_ite, vertexJac]
  | inr j =>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, chronoRows_right, Matrix.of_apply,
      chronoArgs_right, crossLogs_right, ↓reduceIte, chronoEval]
    exact Slot.sum_logDeriv (g.value z) (g.newX dir j) (g.newY (!dir) j) (P j) (D i)

theorem det_jac_chronoRows :
    (g.vertexJac z D * (g.chronoRows z dir P)ᵀ).det =
      LogFrame.mixedDet D (crossLogs a b m) (g.chronoArgs z dir P) := by
  rw [jac_chronoRows]
  rfl

variable {z D} {O : ValuationSubring E}

theorem chronoPin_mem
    (hf : ∀ j, g.value z (g.finish j) = cut z (Fin.last m) j) (ho : OverPins k z O)
    (j : Fin (width a b)) : g.value z (g.chronoPerm dir (start j)) ∈ O := by
  apply ho
  rw [g.chronoPerm_start dir j]
  split
  · rw [hf]
    exact IntermediateField.subset_adjoin k _ (.inr (Set.mem_range_self j))
  · rw [value_start]
    exact IntermediateField.subset_adjoin k _ (.inl (Set.mem_range_self j))

theorem chronoArgs_mem
    (hf : ∀ j, g.value z (g.finish j) = cut z (Fin.last m) j) (ho : OverPins k z O)
    (j : Fin (dim a b m)) (hj : j ∉ crossLogs a b m) :
    g.chronoArgs z dir P j ∈ O := by
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := width a b) (n := m)).surjective j
  cases j with
  | inl j =>
    rw [chronoArgs_left]
    exact g.chronoPin_mem dir hf ho j
  | inr j => exact (hj (crossLogs_right j)).elim

/-- A vanishing logarithmic argument gives a zero column, independently of
the genericity of the original cut. -/
theorem chronoArgs_ne_zero_of_det
    (hne : (g.vertexJac z D * (g.chronoRows z dir P)ᵀ).det ≠ 0)
    (j : Fin (dim a b m)) (hj : j ∈ crossLogs a b m) :
    g.chronoArgs z dir P j ≠ 0 := by
  intro he
  apply hne
  rw [jac_chronoRows]
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  simp [hj, he]

theorem chronoEval_ne_zero_of_det
    (hne : (g.vertexJac z D * (g.chronoRows z dir P)ᵀ).det ≠ 0)
    (i : Fin m) : g.chronoEval z dir P i ≠ 0 := by
  rw [← g.chronoArgs_right z dir P i]
  exact g.chronoArgs_ne_zero_of_det dir P hne _ (crossLogs_right i)

variable [IsDiscreteValuationRing O] {d : ℤ}

/-- The whole sweep costs at most one simple pole, independently of the
number of gates. -/
theorem w_det_jac_chronoRows_le (hd : LogOrder.Maximum O D d)
    (hf : ∀ j, g.value z (g.finish j) = cut z (Fin.last m) j) (ho : OverPins k z O)
    (hne : (g.vertexJac z D * (g.chronoRows z dir P)ᵀ).det ≠ 0) :
    w O (g.vertexJac z D * (g.chronoRows z dir P)ᵀ).det ≤ d + 1 := by
  have hx := g.chronoArgs_ne_zero_of_det dir P hne
  rw [det_jac_chronoRows] at hne ⊢
  exact hd.mixed_le _ _ hx (g.chronoArgs_mem dir P hf ho) hne

/-- If each selected slot value is a unit, the sweep has no pole cost. -/
theorem w_det_jac_chronoRows_units_le (hd : LogOrder.Maximum O D d)
    (hf : ∀ j, g.value z (g.finish j) = cut z (Fin.last m) j) (ho : OverPins k z O)
    (hu : ∀ i, g.chronoEval z dir P i ∈ O)
    (hi : ∀ i, (g.chronoEval z dir P i)⁻¹ ∈ O)
    (hne : (g.vertexJac z D * (g.chronoRows z dir P)ᵀ).det ≠ 0) :
    w O (g.vertexJac z D * (g.chronoRows z dir P)ᵀ).det ≤ d := by
  rw [det_jac_chronoRows] at hne ⊢
  refine hd.mixed_units_le _ _ ?_ ?_ hne
  · intro j
    by_cases hj : j ∈ crossLogs a b m
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      rw [Function.comp_apply, chronoArgs_right]
      exact hu i
    exact g.chronoArgs_mem dir P hf ho j hj
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    rw [Function.comp_apply, chronoArgs_right]
    exact hi i

end ER.Program
