import ER.CrossOrder
import ER.TwistedVertex

/-!
Ordering the crossed gates by diagonals of the rectangle. The track shift
changes which gate is a predecessor, but never its rank.
-/

namespace ER.Twisted.Layout

open Program

variable {a b m u v s : ℕ} [NeZero s] (L : Layout a b m u v s)

/-- The distance from the incoming corner, up to an additive constant. -/
def rank (dir : Bool) (t : Fin m) : ℕ :=
  let p := L.timeEquiv.symm t
  if dir then p.1.val + (v - p.2.1.val) else (u - p.1.val) + p.2.1.val

theorem rank_time (dir : Bool) (i : Fin u) (j : Fin v) (z : ZMod s) :
    L.rank dir (L.time i j z) =
      if dir then i.val + (v - j.val) else (u - i.val) + j.val := by
  simp [rank, time]

/-- With Y reversed the two possible predecessors are in the preceding
column and the following row. -/
private theorem ordered_false : L.program.Ordered false (L.rank false) := by
  intro t
  obtain ⟨i,j,z,rfl⟩ := L.time_surjective t
  change Before L.program.yPerm _ _ (L.program.inX _) ∧
    Before L.program.yPerm _ _ (outY _)
  constructor
  · by_cases hj : j.val = 0
    · left
      refine ⟨L.program.xSlot (L.time i j z), ?_⟩
      rw [L.inX_first i j z hj, xSlot, yPerm_startX]
    · let j' : Fin v := ⟨j.val - 1, by omega⟩
      have h : j'.val + 1 = j.val := Nat.sub_add_cancel (by omega)
      refine .inr ⟨L.time i j' z, ?_, .inl ?_⟩
      · simp only [rank_time, Bool.false_eq_true, ↓reduceIte]
        omega
      · rw [yPerm_outX, L.inX_next i j' j z h]
  · by_cases hi : i.val + 1 = u
    · left
      refine ⟨L.program.ySlot (L.time i j z), ?_⟩
      rw [L.outY_last i j z hi, ySlot, yPerm_startY]
    · let i' : Fin u := ⟨i.val + 1, by omega⟩
      have h : i.val + 1 = i'.val := rfl
      refine .inr ⟨L.time i' j (z - j.val), ?_, .inr ?_⟩
      · simp only [rank_time, Bool.false_eq_true, ↓reduceIte]
        omega
      · rw [yPerm_outY, L.inY_next i i' j z h]

/-- With X reversed the two possible predecessors are in the following
column and the preceding row. -/
private theorem ordered_true : L.program.Ordered true (L.rank true) := by
  intro t
  obtain ⟨i,j,z,rfl⟩ := L.time_surjective t
  change Before L.program.xPerm _ _ (outX _) ∧
    Before L.program.xPerm _ _ (L.program.inY _)
  constructor
  · by_cases hj : j.val + 1 = v
    · left
      refine ⟨L.program.xSlot (L.time i j z), ?_⟩
      rw [L.outX_last i j z hj, xSlot, xPerm_startX]
    · let j' : Fin v := ⟨j.val + 1, by omega⟩
      have h : j.val + 1 = j'.val := rfl
      refine .inr ⟨L.time i j' z, ?_, .inl ?_⟩
      · simp only [rank_time, ↓reduceIte]
        omega
      · rw [xPerm_outX, L.inX_next i j j' z h]
  · by_cases hi : i.val = 0
    · left
      refine ⟨L.program.ySlot (L.time i j z), ?_⟩
      rw [L.inY_first i j z hi, ySlot, xPerm_startY]
    · let i' : Fin u := ⟨i.val - 1, by omega⟩
      have h : i'.val + 1 = i.val := Nat.sub_add_cancel (by omega)
      refine .inr ⟨L.time i' j (z + j.val), ?_, .inr ?_⟩
      · simp only [rank_time, ↓reduceIte]
        omega
      · rw [xPerm_outY]
        simpa only [add_sub_cancel_right] using L.inY_next i' i j (z + j.val) h

theorem ordered_rank (dir : Bool) : L.program.Ordered dir (L.rank dir) := by
  cases dir
  · exact L.ordered_false
  · exact L.ordered_true

theorem ordered (dir : Bool) : ∃ r, L.program.Ordered dir r :=
  ⟨L.rank dir, L.ordered_rank dir⟩

end ER.Twisted.Layout
