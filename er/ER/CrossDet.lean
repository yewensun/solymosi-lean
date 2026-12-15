import ER.GateCross
import ER.CrossRows
import ER.PivotOrder

/-! Exact determinant of a crossed sweep with an independent choice of
the logarithmic function and free coordinate at every gate. -/
noncomputable section
namespace ER.Program

open Matrix MvPolynomial DiscreteOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E] {a b m : ℕ}
variable {g : Program a b m} {dir : Bool} {r : Fin m → ℕ}

def crossFactor (g : Program a b m) (H : MvPolynomial (Fin 2) k)
    (z : Fin (size a b m) → E) (dir : Bool) (i : Fin m) (c : Bool)
    (P : MvPolynomial (Fin 2) k) : E :=
  let x := g.pairAt z i dir
  let y := g.pairAt z i (!dir)
  if c then aeval y (pderiv 1 H) * (aeval x (pderiv 0 P) / aeval x P)
  else aeval x (pderiv 0 H) * (aeval y (pderiv 1 P) / aeval y P)

variable (H : MvPolynomial (Fin 2) k) (z : Fin (size a b m) → E)
variable (s : Fin m → Bool) (P : Fin m → MvPolynomial (Fin 2) k)

theorem Ordered.cross_triangular (ho : g.Ordered dir r) (i : Fin m) (v : Vertex a b m)
    (h : g.gateRows H z i (g.pivotPerm dir s v) ≠ 0) :
    v = outX i ∨ v = outY i ∨ SweepDet.rank' r v < r i + 1 := by
  rcases g.gateRows_support H z i dir _ h with he | he | he | he
  · exact or_assoc.mp (.inl ((g.pivotPerm_new_iff dir s i v).mp (.inl he)))
  · exact or_assoc.mp (.inl ((g.pivotPerm_new_iff dir s i v).mp (.inr he)))
  · exact .inr (.inr (ho.rank_lt_newX he))
  · exact .inr (.inr (ho.rank_lt_newY he))

theorem Ordered.log_triangular (ho : g.Ordered dir r) (i : Fin m) (v : Vertex a b m)
    (h : g.crossRows z dir s P (finSumFinEquiv (.inr i)) (g.pivotPerm dir s v) ≠ 0) :
    v = outX i ∨ SweepDet.rank' r v < r i + 1 := by
  by_cases hv : v = outX i
  · exact .inl hv
  right
  have hn := (g.pivotPerm dir s).injective.ne hv
  rw [pivotPerm_outX] at hn
  rw [crossRows_right] at h
  cases hs : s i
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hn h
    by_contra hl
    have hx : g.newX (!dir) i ≠ g.pivotPerm dir s v :=
      fun eq => hl (ho.rank_lt_newX eq.symm)
    exact h (Slot.logDeriv_other _ _ _ _ hx (Ne.symm hn))
  · simp only [hs, ↓reduceIte] at hn h
    by_contra hl
    have hy : g.newY (!dir) i ≠ g.pivotPerm dir s v :=
      fun eq => hl (ho.rank_lt_newY eq.symm)
    exact h (Slot.logDeriv_other _ _ _ _ (Ne.symm hn) hy)

theorem Ordered.cross_pivot_sq (ho : g.Ordered dir r) (i : Fin m) :
    (g.gateRows H z i (g.pivotPerm dir s (outY i)) *
      g.crossRows z dir s P (finSumFinEquiv (.inr i)) (g.pivotPerm dir s (outX i))) ^ 2 =
      (g.crossFactor H z dir i (s i) (P i)) ^ 2 := by
  obtain ⟨_,hx,hy,_⟩ := ho.old_ne i
  rw [mul_pow, pivotPerm_outY, pivotPerm_outX, crossRows_right]
  cases hs : s i
  · simp only [Bool.false_eq_true, ↓reduceIte, ho.gateRows_X, Slot.logDeriv_y _ _ _ _ hx,
      crossFactor, mul_pow, pairAt, Bool.not_not]
  · simp only [↓reduceIte, ho.gateRows_Y, Slot.logDeriv_x _ _ _ _ hy.symm,
      crossFactor, mul_pow, pairAt, Bool.not_not]

theorem Ordered.cross_det_sq (ho : g.Ordered dir r) :
    ((g.gateRows H z).fromRows (g.crossRows z dir s P)).det ^ 2 =
    (∏ i, g.crossFactor H z dir i (s i) (P i)) ^ 2 := by
  rw [SweepDet.det_sq_of_cases _ _ (g.pivotPerm dir s) r
    (ho.cross_triangular H z s) _ (ho.log_triangular z s P)]
  · rw [← Finset.prod_pow, ← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i _ => ho.cross_pivot_sq H z s P i)
  · intro j v
    change _ = if v = g.pivotPerm dir s (start j) then 1 else 0
    rw [g.crossRows_left, g.pivotPerm_start]

end ER.Program
