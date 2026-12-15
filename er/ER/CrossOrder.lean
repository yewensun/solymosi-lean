import ER.ProgramVertex

/-!
The two orientations of a crossed gate. A gate may use vertices on the
chosen boundary and new vertices of strictly smaller rank.
-/

namespace ER.Program

variable {a b m : ℕ} (g : Program a b m)

def newX (dir : Bool) (i : Fin m) : Vertex a b m :=
  if dir then g.inX i else outX i

def newY (dir : Bool) (i : Fin m) : Vertex a b m :=
  if dir then outY i else g.inY i

def crossPerm (dir : Bool) : Equiv.Perm (Vertex a b m) :=
  if dir then g.xPerm else g.yPerm

@[simp] theorem crossPerm_outX (dir : Bool) (i : Fin m) :
    g.crossPerm dir (outX i) = g.newX dir i := by
  cases dir <;> simp [crossPerm, newX]

@[simp] theorem crossPerm_outY (dir : Bool) (i : Fin m) :
    g.crossPerm dir (outY i) = g.newY dir i := by
  cases dir <;> simp [crossPerm, newY]

theorem crossPerm_start (dir : Bool) (j : Fin (width a b)) :
    g.crossPerm dir (start j) = start j ∨ g.crossPerm dir (start j) = g.finish j := by
  cases j using Fin.addCases <;> cases dir <;> simp [crossPerm]

def Before (e : Equiv.Perm (Vertex a b m)) (r : Fin m → ℕ) (i : Fin m)
    (v : Vertex a b m) : Prop :=
  (∃ j, v = e (start j)) ∨ ∃ j, r j < r i ∧ (v = e (outX j) ∨ v = e (outY j))

def Ordered (dir : Bool) (r : Fin m → ℕ) : Prop :=
  ∀ i, Before (g.crossPerm dir) r i (g.newX (!dir) i) ∧
    Before (g.crossPerm dir) r i (g.newY (!dir) i)

/-- In the original sampling order, every live vertex at an earlier cut
is a starting vertex or a previously produced output. -/
theorem before_live (i : Fin m) (t : Fin (m+1)) (j : Fin (width a b)) (ht : t.val ≤ i.val) :
    Before (Equiv.refl _) Fin.val i (g.live t j) := by
  induction t using Fin.induction with
  | zero => exact .inl ⟨j, g.live_zero j⟩
  | succ r ih =>
    by_cases hx : j = g.xSlot r
    · rw [hx, live_outX]
      exact .inr ⟨r, ht, .inl rfl⟩
    by_cases hy : j = g.ySlot r
    · rw [hy, live_outY]
      exact .inr ⟨r, ht, .inr rfl⟩
    rw [← g.live_next r j hx hy]
    exact ih (Nat.le_of_succ_le ht)

theorem before_inX (i : Fin m) :
    Before (Equiv.refl _) Fin.val i (g.inX i) :=
  g.before_live i i.castSucc (g.xSlot i) le_rfl

theorem before_inY (i : Fin m) :
    Before (Equiv.refl _) Fin.val i (g.inY i) :=
  g.before_live i i.castSucc (g.ySlot i) le_rfl

end ER.Program
