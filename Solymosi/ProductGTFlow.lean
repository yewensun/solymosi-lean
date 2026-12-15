import Solymosi.ProductGTLocal

/-!
# Conservation at product gates

The order of the one-variable polynomial is propagated on each wire.
A schedule with the two-pole property either has zero orders throughout
or has two distinct horizontal poles. Each such pole occurs once as an
input and once as an output.
-/

namespace Solymosi.ProductGeom

open ER ER.Program ER.DiscreteOrder MvPolynomial IntermediateField

variable {a b m : ℕ} {g : Program a b m}

def TwoPoles (g : Program a b m) : Prop :=
  ∀ q : Vertex a b m → ℤ, (∀ j, q (start j) = 0) → (∀ j, q (g.finish j) = 0) →
    (∀ i, q (g.inX i) + q (g.inY i) = q (outX i) + q (outY i)) →
      (∀ j, q j = 0) ∨ ∃ i j, i ≠ j ∧ 0 < q (outX i) ∧ 0 < q (outX j)

private theorem split_sum (f : Vertex a b m → ℤ) :
    ∑ j, f j = ∑ i, f (outY i) + (∑ j, f (start j) + ∑ i, f (outX i)) := by
  rw [Fintype.sum_sum_type, ← Equiv.sum_comp
    (finSumFinEquiv : Fin (width a b) ⊕ Fin m ≃ Fin (width a b + m)) (fun i => f (.inr i)),
    Fintype.sum_sum_type]
  rfl

theorem sum_x (f : Vertex a b m → ℤ) (h : ∀ j, f (g.pin j) = 0) :
    ∑ i, f (g.inX i) = ∑ i, f (outX i) := by
  have he := Equiv.sum_comp g.xPerm f
  rw [split_sum, split_sum] at he
  have h₀ (j) : f (start j) = 0 := h (.inl j)
  have h₁ (j) : f (g.xPerm (start j)) = 0 := by
    induction j using Fin.addCases with
    | left i => rw [g.xPerm_startX]; exact h (.inr _)
    | right i => rw [g.xPerm_startY, h₀]
  simpa only [xPerm_outX, xPerm_outY, h₁, h₀, Finset.sum_const_zero,
    zero_add, add_right_inj] using he

theorem sum_y (f : Vertex a b m → ℤ) (h : ∀ j, f (g.pin j) = 0) :
    ∑ i, f (g.inY i) = ∑ i, f (outY i) := by
  have he := Equiv.sum_comp g.yPerm f
  rw [split_sum, split_sum] at he
  have h₀ (j) : f (start j) = 0 := h (.inl j)
  have h₁ (j) : f (g.yPerm (start j)) = 0 := by
    induction j using Fin.addCases with
    | left i => rw [g.yPerm_startX, h₀]
    | right i => rw [g.yPerm_startY]; exact h (.inr _)
  simpa only [yPerm_outX, yPerm_outY, h₁, h₀, Finset.sum_const_zero,
    zero_add, add_left_inj] using he

theorem double_gain (f : Vertex a b m → ℤ) (h : ∀ j, f (g.pin j) = 0)
    (hp : ∃ i j, i ≠ j ∧ 0 < f (outX i) ∧ 0 < f (outX j)) :
    4 ≤ ∑ i, (max (f (g.inX i)) 0 + max (f (outX i)) 0) := by
  have hs := sum_x (g := g) (fun j => max (f j) 0) (by intro j; simp [h])
  rw [Finset.sum_add_distrib, hs]
  obtain ⟨i,j,hij,hi,hj⟩ := hp
  have ht := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun t => max (f (outX t)) 0)
    (Finset.subset_univ ({i,j} : Finset (Fin m))) (fun _ _ _ => le_max_right _ _)
  rw [Finset.sum_pair hij, max_eq_left hi.le, max_eq_left hj.le] at ht
  omega

variable {k E : Type} [Field k] [Field E] [Algebra k E]
    {O : ValuationSubring E} [IsDiscreteValuationRing O]
    {u v : Polynomial k} {x : Vertex a b m → E}

theorem pin_weight (hO : OverPins k (g.trajectory x) O)
    (p : Polynomial k) (j) : w O (Polynomial.aeval (x (g.pin j)) p) = 0 := by
  let L := boundaryField k (g.trajectory x)
  have hx : x (g.pin j) ∈ L := by
    unfold L
    rw [boundaryField_eq, g.boundary_trajectory]
    exact subset_adjoin k _ ⟨j,rfl⟩
  let z : L := ⟨_,hx⟩
  change w O (Polynomial.aeval (algebraMap L E z) p) = 0
  rw [Polynomial.aeval_algebraMap_apply]
  exact w_const O (fun c : L => hO _ c.property) _

theorem pin_weight_x (hO : OverPins k (g.trajectory x) O) (j) :
    w O (x (g.pin j)) = 0 := by
  simpa using pin_weight hO Polynomial.X j

theorem flow_cases (flow : TwoPoles g) (hu : 0 < u.natDegree) (hv : 0 < v.natDegree)
    (hx : ∀ i, aeval x (g.vertexPoly (fun _ => mulPoly u v) i) = 0)
    (ht : ∀ j, Transcendental k (x j)) (hO : OverPins k (g.trajectory x) O) :
    ((∀ j, w O (x j) ≤ 0) ∧
      (∀ i, w O (Polynomial.aeval (x (g.inX i)) u) = 0) ∧
      (∀ i, w O (Polynomial.aeval (x (outX i)) u) = 0)) ∨
    4 ≤ ∑ i, (max (w O (x (g.inX i))) 0 + max (w O (x (outX i))) 0) := by
  have hk : ∀ c : k, algebraMap k E c ∈ O :=
    fun c => hO _ ((boundaryField k (g.trajectory x)).algebraMap_mem c)
  let qX := fun j => w O (Polynomial.aeval (x j) u)
  let qY := fun j => w O (Polynomial.aeval (x j) v)
  let q : Vertex a b m → ℤ := Sum.elim (fun i => qY (.inl i)) (fun j => qX (.inr j))
  have hpin (j) : q (g.pin j) = 0 := by
    have h₁ := pin_weight hO u j
    have h₂ := pin_weight hO v j
    cases he : g.pin j with
    | inl t => rw [he] at h₂; exact h₂
    | inr t => rw [he] at h₁; exact h₁
  have hinX (i) : q (g.inX i) = qX (g.inX i) := by
    cases he : g.inX i with
    | inr j => rfl
    | inl j =>
      have eq : g.xPerm (outX i) = g.xPerm (outY j) := by
        rw [xPerm_outX, xPerm_outY, he]
        rfl
      exact (outX_ne_outY i j (g.xPerm.injective eq)).elim
  have hinY (i) : q (g.inY i) = qY (g.inY i) := by
    rcases vertex_cases (g.inY i) with ⟨j,hj⟩ | ⟨j,hj⟩ | ⟨j,hj⟩
    · rw [hj, show q (start j) = 0 from hpin (.inl j)]
      exact (pin_weight hO v (.inl j)).symm
    · have eq : g.yPerm (outY i) = g.yPerm (outX j) := by
        rw [yPerm_outY, yPerm_outX, hj]
      exact (outX_ne_outY j i (g.yPerm.injective eq.symm)).elim
    · rw [hj]
      rfl
  have gate (i) : q (g.inX i) + q (g.inY i) = q (outX i) + q (outY i) := by
    have he := hx i
    rw [aeval_vertexPoly, sub_eq_zero, eval_model, eval_model] at he
    have he' := congrArg (w O) he
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at he'
    rw [w_mul O (eval_ne (ht _) hu) (eval_ne (ht _) hv),
        w_mul O (eval_ne (ht _) hu) (eval_ne (ht _) hv)] at he'
    rw [hinX, hinY]
    exact he'
  rcases flow q (fun j => hpin (.inl j)) (fun j => hpin (.inr j)) gate with
    hzero | ⟨i,j,hij,hi,hj⟩
  · left
    refine ⟨?_,fun i => (hinX i).symm.trans (hzero _),fun i => hzero (outX i)⟩
    intro j
    cases j with
    | inl i => exact le_of_not_gt fun h =>
        (hzero (.inl i)).not_gt ((value_pole hk hv).mpr h)
    | inr i => exact le_of_not_gt fun h =>
        (hzero (.inr i)).not_gt ((value_pole hk hu).mpr h)
  · right
    exact double_gain (g := g) (fun j => w O (x j)) (pin_weight_x hO)
      ⟨i,j,hij,(value_pole hk hu).mp hi,(value_pole hk hu).mp hj⟩

end Solymosi.ProductGeom
