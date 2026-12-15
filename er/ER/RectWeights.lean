import ER.RectPole

/-!
# Binomial valuations on the rectangular program

A compatible history with independent free coordinates gives an array of
nonzero edges. The actual pins are units at every valuation over the
boundary field. We identify the slot costs, the pole predicate and the
unit case of this array with the corresponding program statements.
-/

noncomputable section
namespace ER.Rect

open ER.Program ER.OneRoot ER.OneRoot.Valued ER.DiscreteOrder

variable {n : ℕ} [NeZero n] {k E : Type} [Field k] [Field E] [Algebra k E]
  {H : MvPolynomial (Fin 2) k} {e : ℕ} {B s : ℤ} {c : k} {z : Fin (Size n) → E}

private def horizontal (z : Fin (Size n) → E) (i j : ℕ) : E :=
  if h : i < n ∧ j ≤ n then X z ⟨i,h.1⟩ ⟨j,Nat.lt_succ_of_le h.2⟩ else 1

private def vertical (z : Fin (Size n) → E) (i j : ℕ) : E :=
  if h : i ≤ n ∧ j < n then Y z ⟨i,Nat.lt_succ_of_le h.1⟩ ⟨j,h.2⟩ else 1

private theorem horizontal_eq (z : Fin (Size n) → E) (i : Fin n) (j : Fin (n+1)) :
    horizontal z i.val j.val = X z i j := by
  rw [horizontal, dite_eq_left ⟨i.isLt,Nat.le_of_lt_succ j.isLt⟩]

private theorem vertical_eq (z : Fin (Size n) → E) (i : Fin (n+1)) (j : Fin n) :
    vertical z i.val j.val = Y z i j := by
  rw [vertical, dite_eq_left ⟨Nat.le_of_lt_succ i.isLt,j.isLt⟩]

variable (h : Model H e B s c) (hc : (program n).CutCompatible H z)
  (hp : AlgebraicIndependent k ((program n).cutProjection z))
  (O : ValuationSubring E) [IsDiscreteValuationRing O] (ho : OverPins k z O)

omit [NeZero n] in
include ho in
private theorem pin_unit {u : E} (hm : u ∈ boundaryField k z) (hu : u ≠ 0) :
    normalized O u = 1 :=
  unit_of_pole_zero _ hu (w_eq_zero_of_mem O (ho _ hm) (ho _ (inv_mem hm)))

/-- Extend the arrays by ones beyond the rectangle. -/
def collision (h : Model H e B s c) (hc : (program n).CutCompatible H z)
    (hp : AlgebraicIndependent k ((program n).cutProjection z))
    (O : ValuationSubring E) [IsDiscreteValuationRing O] (ho : OverPins k z O) :
    Collision (normalized O) n n 1 (e : ℤ) B s (algebraMap k E c) where
  X := horizontal z
  Y := vertical z
  hr := one_pos
  he := by exact_mod_cast h.he
  hB := h.hB
  hs := h.hs
  hb := h.hb
  coeff := pin_unit O ho (IntermediateField.algebraMap_mem _ _)
    ((map_ne_zero_iff _ (algebraMap k E).injective).mpr h.hc)
  left i := by
    by_cases hi : i < n
    · erw [horizontal_eq z ⟨i,hi⟩ 0]
      exact pin_unit O ho (x_left_mem z _) (x_transcendental hp _ _).ne_zero
    simp [horizontal,hi]
  right i := by
    by_cases hi : i < n
    · erw [horizontal_eq z ⟨i,hi⟩ (Fin.last n)]
      exact pin_unit O ho (x_right_mem hc _) (x_transcendental hp _ _).ne_zero
    simp [horizontal,hi]
  top j := by
    by_cases hj : j < n
    · erw [vertical_eq z 0 ⟨j,hj⟩]
      exact pin_unit O ho (y_top_mem z _) (y_transcendental hc (h.degree 1) hp _ _).ne_zero
    simp [vertical,hj]
  bottom j := by
    by_cases hj : j < n
    · erw [vertical_eq z (Fin.last n) ⟨j,hj⟩]
      exact pin_unit O ho (y_bottom_mem hc _) (y_transcendental hc (h.degree 1) hp _ _).ne_zero
    simp [vertical,hj]
  nonzero i j hi hj := by
    let a : Fin n := ⟨i,hi⟩
    let b : Fin n := ⟨j,hj⟩
    erw [horizontal_eq z a b.castSucc, vertical_eq z a.castSucc b]
    exact h.nonzero (pair_in_independent hc (h.degree 1) hp a b)
  eqn i j hi hj := by
    let a : Fin n := ⟨i,hi⟩
    let b : Fin n := ⟨j,hj⟩
    erw [horizontal_eq z a b.castSucc, vertical_eq z a.castSucc b,
      horizontal_eq z a b.succ, vertical_eq z a.succ b]
    exact (h.eval (pair_in_independent hc (h.degree 1) hp a b)).symm.trans
      ((equation hc a b).trans (h.eval (pair_out_independent hc (h.degree 1) hp a b)))

theorem collision_x (i : Fin n) (j : Fin (n+1)) :
    (collision h hc hp O ho).X i.val j.val = X z i j := horizontal_eq z i j

theorem collision_y (i : Fin (n+1)) (j : Fin n) :
    (collision h hc hp O ho).Y i.val j.val = Y z i j := vertical_eq z i j

private theorem cell_cost (i j : Fin n) :
    (collision h hc hp O ho).rectangle.C i.val j.val =
      slotCost O s (algebraMap k E c) (X z i j.castSucc) (Y z i.castSucc j) +
      slotCost O s (algebraMap k E c) (X z i j.succ) (Y z i.succ j) := by
  unfold Rectangle.C Rectangle.X
  simp only [Collision.rectangle, fee]
  erw [collision_x h hc hp O ho i j.castSucc, collision_y h hc hp O ho i.castSucc j,
    collision_x h hc hp O ho i j.succ, collision_y h hc hp O ho i.succ j]
  unfold slotCost
  change _ = max (pole (normalized O) _) 0 + _ + (max (pole (normalized O) _) 0 + _)
  rw [pole_monomial _ _ _ (x_transcendental hp _ _).ne_zero
    (y_transcendental hc (h.degree 1) hp _ _).ne_zero,
    pole_monomial _ _ _ (x_transcendental hp _ _).ne_zero
    (y_transcendental hc (h.degree 1) hp _ _).ne_zero]

/-- The total cost is the sum over the two slots of each gate in the
original program order. -/
theorem collision_total :
    (collision h hc hp O ho).rectangle.total =
      ∑ i : Fin (n^2),
        (slotCost O s (algebraMap k E c)
          ((program n).pairAt z i true 0) ((program n).pairAt z i true 1) +
         slotCost O s (algebraMap k E c)
          ((program n).pairAt z i false 0) ((program n).pairAt z i false 1)) := by
  rw [Rectangle.total, cells, Finset.sum_product, ← (timeEquiv n).sum_comp,
    Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [timeEquiv_apply, pair_in hc, pair_out hc]
  exact cell_cost h hc hp O ho i j

/-- The last row and column need not be tested for poles, because the
output pins lie in the field on which the valuation is trivial. -/
theorem collision_pole_iff :
    (collision h hc hp O ho).HasPole ↔ HasPole O s z := by
  constructor
  · rintro ⟨i,j,hi,hj,hp₀⟩
    let a : Fin n := ⟨i,hi⟩
    let b : Fin n := ⟨j,hj⟩
    erw [collision_x h hc hp O ho a b.castSucc, collision_y h hc hp O ho a.castSucc b] at hp₀
    rcases hp₀ with ⟨hs,hp₁⟩ | ⟨hs,hp₁⟩
    · rw [HasPole, ite_eq_right (not_lt_of_ge hs.le)]
      exact ⟨a.castSucc,b,(pole_pos_iff _ _).mpr hp₁⟩
    · rw [HasPole, ite_eq_left hs]
      exact ⟨a,b.castSucc,(pole_pos_iff _ _).mpr hp₁⟩
  · intro hP
    unfold HasPole at hP
    split at hP
    · rename_i hs
      obtain ⟨i,j,hij⟩ := hP
      cases j using Fin.lastCases with
      | last => exact ((w_pos_iff O _).mp hij (ho _ (x_right_mem hc _))).elim
      | cast j =>
        refine ⟨i.val,j.val,i.isLt,j.isLt,Or.inr ⟨hs,?_⟩⟩
        erw [collision_x h hc hp O ho i j.castSucc]
        exact (pole_pos_iff _ _).mp hij
    · rename_i hs
      obtain ⟨i,j,hij⟩ := hP
      cases i using Fin.lastCases with
      | last => exact ((w_pos_iff O _).mp hij (ho _ (y_bottom_mem hc _))).elim
      | cast i =>
        refine ⟨i.val,j.val,i.isLt,j.isLt,Or.inl ⟨lt_of_le_of_ne (le_of_not_gt hs) h.hs.symm,?_⟩⟩
        erw [collision_y h hc hp O ho i.castSucc j]
        exact (pole_pos_iff _ _).mp hij

/-- The zero-cost case gives integral history coordinates and unit
coordinates and binomial differences in every input and output slot. -/
theorem collision_units (hu : (collision h hc hp O ho).AllUnits) :
    (∀ q, z q ∈ O) ∧
      ∀ (i : Fin (n^2)) (t : Bool), let x := (program n).pairAt z i t
        w O (x 0) = 0 ∧ w O (x 1) = 0 ∧
        w O (monomial 1 s (x 0) (x 1) - algebraMap k E c) = 0 := by
  have huv (i j : Fin n) :
      normalized O (X z i j.castSucc) = 1 ∧
      normalized O (Y z i.castSucc j) = 1 ∧
      normalized O (X z i j.succ) = 1 ∧
      normalized O (Y z i.succ j) = 1 ∧
      normalized O (monomial 1 s (X z i j.castSucc) (Y z i.castSucc j) - algebraMap k E c) = 1 ∧
      normalized O (monomial 1 s (X z i j.succ) (Y z i.succ j) - algebraMap k E c) = 1 := by
    have hcell := hu i.val j.val i.isLt j.isLt
    erw [collision_x h hc hp O ho i j.castSucc, collision_y h hc hp O ho i.castSucc j,
      collision_x h hc hp O ho i j.succ, collision_y h hc hp O ho i.succ j] at hcell
    exact hcell
  constructor
  · intro q
    rcases coordinate hc q with ⟨i,j,he⟩ | ⟨i,j,he⟩
    · rw [← he]
      cases j using Fin.lastCases with
      | last => exact ho _ (x_right_mem hc _)
      | cast j => exact (normalized_le_one_iff O _).mp (huv i j).1.le
    · rw [← he]
      cases i using Fin.lastCases with
      | last => exact ho _ (y_bottom_mem hc _)
      | cast i => exact (normalized_le_one_iff O _).mp (huv i j).2.1.le
  · intro t dir
    obtain ⟨i,j,rfl⟩ := time_surjective t
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := huv i j
    cases dir
    · rw [pair_out hc]
      exact ⟨pole_zero _ h₃,pole_zero _ h₄,pole_zero _ h₆⟩
    · rw [pair_in hc]
      exact ⟨pole_zero _ h₁,pole_zero _ h₂,pole_zero _ h₅⟩

end ER.Rect
