import ER.GateFrame
import ER.CrossOrder
import ER.LogOrder

/-!
# Mixed Jacobians for a crossed sweep

The initial rows select ordinary boundary coordinates. At each gate one
logarithmic row is evaluated on the chosen side. Multiplication by the
vertex Jacobian converts every such row into the differential of its
slot value, without using a pivot or assuming that the ordering exists.
-/

noncomputable section

namespace ER.Program

open Matrix MvPolynomial DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E] {a b m : ℕ}
variable (g : Program a b m) (z : Fin (size a b m) → E)
variable (dir : Bool) (s : Fin m → Bool) (P : Fin m → MvPolynomial (Fin 2) k)

/-- The matrix of ordinary boundary and logarithmic slot rows. -/
def crossRows : Matrix (Fin (dim a b m)) (Vertex a b m) E :=
  Matrix.of (Sum.elim
    (fun j v => if v = g.crossPerm dir (start j) then 1 else 0)
    (fun i => if s i then
      Slot.logDeriv (g.value z) (g.newX dir i) (g.newY (!dir) i) (P i)
      else Slot.logDeriv (g.value z) (g.newX (!dir) i) (g.newY dir i) (P i))
    ∘ finSumFinEquiv.symm)

theorem crossRows_left_row (j : Fin (width a b)) :
    g.crossRows z dir s P (finSumFinEquiv (.inl j)) =
      fun v => if v = g.crossPerm dir (start j) then 1 else 0 := by
  funext v
  simp only [crossRows, Matrix.of_apply, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

theorem crossRows_right_row (i : Fin m) :
    g.crossRows z dir s P (finSumFinEquiv (.inr i)) =
      if s i then Slot.logDeriv (g.value z) (g.newX dir i) (g.newY (!dir) i) (P i)
      else Slot.logDeriv (g.value z) (g.newX (!dir) i) (g.newY dir i) (P i) := by
  funext v
  simp only [crossRows, Matrix.of_apply, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

theorem crossRows_left (j : Fin (width a b)) (v : Vertex a b m) :
    g.crossRows z dir s P (finSumFinEquiv (.inl j)) v =
      if v = g.crossPerm dir (start j) then 1 else 0 := by
  rw [crossRows_left_row]

theorem crossRows_right (i : Fin m) (v : Vertex a b m) :
    g.crossRows z dir s P (finSumFinEquiv (.inr i)) v =
      if s i then Slot.logDeriv (g.value z) (g.newX dir i) (g.newY (!dir) i) (P i) v
      else Slot.logDeriv (g.value z) (g.newX (!dir) i) (g.newY dir i) (P i) v := by
  rw [crossRows_right_row, ite_apply]

/-- The selected slot value. The choice agrees with the input side
precisely when the choice bit equals the direction bit. -/
def crossEval (i : Fin m) : E :=
  if s i then aeval ![g.value z (g.newX dir i),g.value z (g.newY (!dir) i)] (P i)
  else aeval ![g.value z (g.newX (!dir) i),g.value z (g.newY dir i)] (P i)

/-- Coordinates for the mixed determinant. -/
def crossArgs : Fin (dim a b m) → E :=
  Sum.elim (fun j => g.value z (g.crossPerm dir (start j))) (g.crossEval z dir s P)
    ∘ finSumFinEquiv.symm

def crossLogs (a b m : ℕ) : Finset (Fin (dim a b m)) :=
  Finset.univ.image (finSumFinEquiv ∘ Sum.inr : Fin m → Fin (dim a b m))

theorem crossArgs_left (j : Fin (width a b)) :
    g.crossArgs z dir s P (finSumFinEquiv (.inl j)) =
      g.value z (g.crossPerm dir (start j)) := by
  rw [crossArgs, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]

theorem crossArgs_right (i : Fin m) :
    g.crossArgs z dir s P (finSumFinEquiv (.inr i)) = g.crossEval z dir s P i := by
  rw [crossArgs, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]

theorem crossLogs_left (j : Fin (width a b)) :
    finSumFinEquiv (.inl j) ∉ crossLogs a b m := by
  rintro h
  obtain ⟨i, _, e⟩ := Finset.mem_image.mp h
  exact Sum.inr_ne_inl (finSumFinEquiv.injective e)

theorem crossLogs_right (i : Fin m) :
    finSumFinEquiv (.inr i) ∈ crossLogs a b m :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

variable (D : Fin (dim a b m) → Derivation k E E)

theorem jac_crossRows :
    g.vertexJac z D * (g.crossRows z dir s P)ᵀ =
      Matrix.of fun i j => if j ∈ crossLogs a b m then
        D i (g.crossArgs z dir s P j) / g.crossArgs z dir s P j
        else D i (g.crossArgs z dir s P j) := by
  ext i j
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := width a b) (n := m)).surjective j
  cases j with
  | inl j =>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, crossRows_left, Matrix.of_apply,
      crossArgs_left, crossLogs_left, ↓reduceIte]
    simp [mul_ite, vertexJac]
  | inr j =>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, crossRows_right, Matrix.of_apply,
      crossArgs_right, crossLogs_right, ↓reduceIte, crossEval]
    cases h : s j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact Slot.sum_logDeriv (g.value z) (g.newX (!dir) j) (g.newY dir j) (P j) (D i)
    · exact Slot.sum_logDeriv (g.value z) (g.newX dir j) (g.newY (!dir) j) (P j) (D i)

theorem det_jac_crossRows :
    (g.vertexJac z D * (g.crossRows z dir s P)ᵀ).det =
      LogFrame.mixedDet D (crossLogs a b m) (g.crossArgs z dir s P) := by
  rw [jac_crossRows]
  rfl

variable {z D} {H : MvPolynomial (Fin 2) k} {O : ValuationSubring E}

theorem crossEval_eq_cut (hc : g.CutCompatible H z) (i : Fin m) :
    g.crossEval z dir s P i =
      aeval ![cut z (if s i = dir then i.castSucc else i.succ) (g.xSlot i),
              cut z (if s i = dir then i.castSucc else i.succ) (g.ySlot i)] (P i) := by
  cases dir <;> cases h : s i <;>
    simp [crossEval, h, newX, newY, g.value_inX hc, g.value_inY hc]

theorem crossEval_ne_zero (hH : H.degreeOf 1 ≠ 0) (hc : g.CutCompatible H z)
    (hp : AlgebraicIndependent k (g.cutProjection z)) (i : Fin m) (hP : P i ≠ 0) :
    g.crossEval z dir s P i ≠ 0 := by
  rw [g.crossEval_eq_cut dir s P hc i]
  exact g.slot_nonvanishing hH hc hp _ i hP

theorem crossPin_mem (hc : g.CutCompatible H z) (ho : OverPins k z O)
    (j : Fin (width a b)) : g.value z (g.crossPerm dir (start j)) ∈ O := by
  apply ho
  rcases g.crossPerm_start dir j with hj | hj
  · rw [hj, value_start]
    exact IntermediateField.subset_adjoin k _ (.inl (Set.mem_range_self j))
  · rw [hj, g.value_finish hc]
    exact IntermediateField.subset_adjoin k _ (.inr (Set.mem_range_self j))

theorem crossArgs_mem (hc : g.CutCompatible H z) (ho : OverPins k z O)
    (j : Fin (dim a b m)) (hj : j ∉ crossLogs a b m) :
    g.crossArgs z dir s P j ∈ O := by
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := width a b) (n := m)).surjective j
  cases j with
  | inl j =>
    rw [crossArgs_left]
    exact g.crossPin_mem dir hc ho j
  | inr j => exact (hj (crossLogs_right j)).elim

/-- A vanishing logarithmic argument gives a zero column, independently of
the genericity of the original cut. -/
theorem crossArgs_ne_zero_of_det
    (hne : (g.vertexJac z D * (g.crossRows z dir s P)ᵀ).det ≠ 0)
    (j : Fin (dim a b m)) (hj : j ∈ crossLogs a b m) :
    g.crossArgs z dir s P j ≠ 0 := by
  intro he
  apply hne
  rw [jac_crossRows]
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  simp [hj, he]

theorem crossEval_ne_zero_of_det
    (hne : (g.vertexJac z D * (g.crossRows z dir s P)ᵀ).det ≠ 0)
    (i : Fin m) : g.crossEval z dir s P i ≠ 0 := by
  rw [← g.crossArgs_right z dir s P i]
  exact g.crossArgs_ne_zero_of_det dir s P hne _ (crossLogs_right i)

variable [IsDiscreteValuationRing O] {d : ℤ}

/-- The whole sweep costs at most one simple pole, independently of the
number of gates and of the choices of sides. -/
theorem w_det_jac_crossRows_le (hd : LogOrder.Maximum O D d)
    (hc : g.CutCompatible H z) (ho : OverPins k z O)
    (hne : (g.vertexJac z D * (g.crossRows z dir s P)ᵀ).det ≠ 0) :
    w O (g.vertexJac z D * (g.crossRows z dir s P)ᵀ).det ≤ d + 1 := by
  have hx := g.crossArgs_ne_zero_of_det dir s P hne
  rw [det_jac_crossRows] at hne ⊢
  exact hd.mixed_le _ _ hx (g.crossArgs_mem dir s P hc ho) hne

/-- If each selected slot value is a unit, the sweep has no pole cost. -/
theorem w_det_jac_crossRows_units_le (hd : LogOrder.Maximum O D d)
    (hc : g.CutCompatible H z) (ho : OverPins k z O)
    (hu : ∀ i, g.crossEval z dir s P i ∈ O)
    (hi : ∀ i, (g.crossEval z dir s P i)⁻¹ ∈ O)
    (hne : (g.vertexJac z D * (g.crossRows z dir s P)ᵀ).det ≠ 0) :
    w O (g.vertexJac z D * (g.crossRows z dir s P)ᵀ).det ≤ d := by
  rw [det_jac_crossRows] at hne ⊢
  refine hd.mixed_units_le _ _ ?_ ?_ hne
  · intro j
    by_cases hj : j ∈ crossLogs a b m
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      rw [Function.comp_apply, crossArgs_right]
      exact hu i
    exact g.crossArgs_mem dir s P hc ho j hj
  · intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    rw [Function.comp_apply, crossArgs_right]
    exact hi i

end ER.Program
