import ER.GateCross
import ER.PivotOrder

/-!
# Sampling both coordinates on the same side of each gate

The forward order pins all the starting vertices and adds two outputs at
each gate. The reverse order pins the finishing vertices and adds the two
inputs. Both orders exist for arbitrary schedules.
-/
namespace ER.Program

variable {a b m : ℕ} (g : Program a b m)

private theorem yPerm_liveX (t : Fin (m+1)) (j : Fin (a+1)) :
    g.yPerm (g.live t (j.castAdd (b+1))) = g.live t (j.castAdd (b+1)) := by
  induction t using Fin.induction with
  | zero => rw [live_zero, yPerm_startX]
  | succ i ih =>
    by_cases hx : j.castAdd (b+1) = g.xSlot i
    · rw [hx, live_outX, yPerm_outX]
    have hy : j.castAdd (b+1) ≠ g.ySlot i := by
      intro he
      have h := congrArg Fin.val he
      change j.val = a+1+(g.col i).val at h
      omega
    rwa [← g.live_next i _ hx hy]

def chronoPerm (dir : Bool) : Equiv.Perm (Vertex a b m) :=
  if dir then g.xPerm.trans g.yPerm else Equiv.refl _

@[simp] theorem chronoPerm_start (dir : Bool) (j : Fin (width a b)) :
    g.chronoPerm dir (start j) = if dir then g.finish j else start j := by
  cases dir
  · rfl
  cases j using Fin.addCases with
  | left i =>
    simp only [chronoPerm, ↓reduceIte, Equiv.trans_apply, xPerm_startX]
    exact g.yPerm_liveX _ i
  | right i => simp [chronoPerm]

@[simp] theorem chronoPerm_outX (dir : Bool) (i : Fin m) :
    g.chronoPerm dir (outX i) = g.newX dir i := by
  cases dir
  · rfl
  simp only [chronoPerm, ↓reduceIte, Equiv.trans_apply, xPerm_outX, newX]
  exact g.yPerm_liveX _ (g.row i)

@[simp] theorem chronoPerm_outY (dir : Bool) (i : Fin m) :
    g.chronoPerm dir (outY i) = g.newY (!dir) i := by
  cases dir <;> simp [chronoPerm, newY]

theorem chrono_ne (dir : Bool) (i : Fin m) : g.newX dir i ≠ g.newY (!dir) i := by
  rw [← g.chronoPerm_outX dir i, ← g.chronoPerm_outY dir i]
  exact (g.chronoPerm dir).injective.ne (outX_ne_outY i i)

def chronoRank (dir : Bool) : Equiv.Perm (Fin m) :=
  if dir then Fin.revPerm else Equiv.refl _

theorem before_reverse_live (i : Fin m) (t : Fin (m+1)) (j : Fin (width a b))
    (ht : i.val < t.val) :
    Before (g.chronoPerm true) (fun l => (chronoRank true l).val) i (g.live t j) := by
  induction t using Fin.reverseInduction with
  | last =>
    left
    refine ⟨j,?_⟩
    rw [chronoPerm_start]
    rfl
  | cast l ih =>
    have hr : (chronoRank true l).val < (chronoRank true i).val := by
      simp only [chronoRank, ↓reduceIte, Fin.revPerm_apply, Fin.val_rev]
      simp only [Fin.val_castSucc] at ht
      omega
    by_cases hx : j = g.xSlot l
    · refine .inr ⟨l,hr,.inl ?_⟩
      rw [hx,chronoPerm_outX]
      rfl
    by_cases hy : j = g.ySlot l
    · refine .inr ⟨l,hr,.inr ?_⟩
      rw [hy,chronoPerm_outY]
      rfl
    rw [g.live_next l j hx hy]
    exact ih (Nat.lt_succ_of_lt ht)

theorem chrono_before (dir : Bool) (i : Fin m) :
    Before (g.chronoPerm dir) (fun l => (chronoRank dir l).val) i (g.newX (!dir) i) ∧
    Before (g.chronoPerm dir) (fun l => (chronoRank dir l).val) i (g.newY dir i) := by
  cases dir
  · exact ⟨g.before_inX i, g.before_inY i⟩
  have hx := g.before_reverse_live i i.succ (g.xSlot i) (Nat.lt_succ_self _)
  have hy := g.before_reverse_live i i.succ (g.ySlot i) (Nat.lt_succ_self _)
  rw [live_outX] at hx
  rw [live_outY] at hy
  exact ⟨hx, hy⟩

end ER.Program
