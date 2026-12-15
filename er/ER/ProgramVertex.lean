import ER.GenericCut

/-!
Vertices in a replacement program. Each starting coordinate and each new
output gets its own vertex. A cut remembers the currently live vertex on
every wire, independently of any values assigned to the vertices.
-/

namespace ER.Program

abbrev Vertex (a b m : ℕ) := Fin m ⊕ Fin (width a b + m)

variable {a b m : ℕ}

def outY (i : Fin m) : Vertex a b m := .inl i

def start (j : Fin (width a b)) : Vertex a b m :=
  .inr (finSumFinEquiv (Sum.inl j))

def outX (i : Fin m) : Vertex a b m :=
  .inr (finSumFinEquiv (Sum.inr i))

variable (g : Program a b m)

def live : Fin (m+1) → Fin (width a b) → Vertex a b m :=
  Fin.induction (motive := fun _ => Fin (width a b) → Vertex a b m) start
    (fun i old j => if j = g.xSlot i then outX i else if j = g.ySlot i then outY i else old j)

def inX (i : Fin m) : Vertex a b m := g.live i.castSucc (g.xSlot i)
def inY (i : Fin m) : Vertex a b m := g.live i.castSucc (g.ySlot i)
def finish (j : Fin (width a b)) : Vertex a b m := g.live (Fin.last m) j

/-- At each step swap the starting position of the selected wire with
the fresh output, then apply the permutation from the previous steps. -/
private def swaps (slot : Fin m → Fin (width a b)) (out : Fin m → Vertex a b m) :
    Fin (m+1) → Equiv.Perm (Vertex a b m) :=
  Fin.induction (motive := fun _ => Equiv.Perm (Vertex a b m)) (Equiv.refl _)
    (fun i old => (Equiv.swap (start (slot i)) (out i)).trans old)

def xPerm : Equiv.Perm (Vertex a b m) := swaps g.xSlot outX (Fin.last m)
def yPerm : Equiv.Perm (Vertex a b m) := swaps g.ySlot outY (Fin.last m)

variable {E : Type}

def value (z : Fin (size a b m) → E) : Vertex a b m → E :=
  Sum.elim (fun i => cut z i.succ (g.ySlot i)) (g.cutProjection z ∘ finSumFinEquiv.symm)

@[simp] theorem live_zero (j : Fin (width a b)) :
    g.live 0 j = start j := by
  simp [live]

@[simp] theorem live_outX (i : Fin m) :
    g.live i.succ (g.xSlot i) = outX i := by
  simp [live, Fin.induction_succ]

@[simp] theorem live_outY (i : Fin m) :
    g.live i.succ (g.ySlot i) = outY i := by
  simp [live, Fin.induction_succ, (g.slots_ne i).symm]

theorem live_next (i : Fin m) (j : Fin (width a b)) (hx : j ≠ g.xSlot i) (hy : j ≠ g.ySlot i) :
    g.live i.castSucc j = g.live i.succ j := by
  simp [live, Fin.induction_succ, hx, hy]

theorem value_inr (z : Fin (size a b m) → E) :
    g.value z ∘ Sum.inr = g.cutProjection z ∘ finSumFinEquiv.symm := rfl

@[simp] theorem value_outY (z : Fin (size a b m) → E) (i : Fin m) :
    g.value z (outY i) = cut z i.succ (g.ySlot i) := rfl

@[simp] theorem value_outX (z : Fin (size a b m) → E) (i : Fin m) :
    g.value z (outX i) = cut z i.succ (g.xSlot i) := by
  simp [outX, value, cutProjection]

@[simp] theorem value_start (z : Fin (size a b m) → E) (j : Fin (width a b)) :
    g.value z (start j) = cut z 0 j := by
  simp [start, value, cutProjection]

section Values

variable [Field E] {k : Type} [Field k] [Algebra k E] {z : Fin (size a b m) → E}
variable {H : MvPolynomial (Fin 2) k} (hc : g.CutCompatible H z)
include hc

/-- The combinatorial vertex on a live wire evaluates to its cut coordinate. -/
theorem value_live (t : Fin (m+1)) (j : Fin (width a b)) :
    g.value z (g.live t j) = cut z t j := by
  induction t using Fin.induction with
  | zero => rw [live_zero, value_start]
  | succ i ih =>
    by_cases hx : j = g.xSlot i
    · rw [hx, live_outX, value_outX]
    by_cases hy : j = g.ySlot i
    · rw [hy, live_outY, value_outY]
    rw [← g.live_next i j hx hy, ih, (hc i).1 j hx hy]

theorem value_inX (i : Fin m) :
    g.value z (g.inX i) = cut z i.castSucc (g.xSlot i) :=
  g.value_live hc _ _

theorem value_inY (i : Fin m) :
    g.value z (g.inY i) = cut z i.castSucc (g.ySlot i) :=
  g.value_live hc _ _

theorem value_finish (j : Fin (width a b)) :
    g.value z (g.finish j) = cut z (Fin.last m) j :=
  g.value_live hc _ _

end Values

theorem start_injective : Function.Injective (start (a:=a) (b:=b) (m:=m)) :=
  fun _ _ he => Sum.inl.inj (finSumFinEquiv.injective (Sum.inr.inj he))

theorem outX_injective : Function.Injective (outX (a:=a) (b:=b) (m:=m)) :=
  fun _ _ he => Sum.inr.inj (finSumFinEquiv.injective (Sum.inr.inj he))

theorem outY_injective : Function.Injective (outY (a:=a) (b:=b) (m:=m)) :=
  Sum.inl_injective

theorem outX_ne_start (i : Fin m) (j : Fin (width a b)) :
    (outX i : Vertex a b m) ≠ start j :=
  fun he => Sum.inr_ne_inl (finSumFinEquiv.injective (Sum.inr.inj he))

theorem outY_ne_start (i : Fin m) (j : Fin (width a b)) :
    (outY i : Vertex a b m) ≠ start j := Sum.inl_ne_inr

theorem outX_ne_outY (i j : Fin m) :
    (outX i : Vertex a b m) ≠ outY j := Sum.inr_ne_inl

private theorem x_ne_y (i : Fin (a+1)) (j : Fin (b+1)) :
    i.castAdd (b+1) ≠ j.natAdd (a+1) := by
  intro h
  have he := congrArg Fin.val h
  change i.val = a+1+j.val at he
  omega

section Swaps

variable (slot : Fin m → Fin (width a b)) (out : Fin m → Vertex a b m)

private theorem swaps_succ (i : Fin m) (p : Vertex a b m) :
    swaps slot out i.succ p =
      swaps slot out i.castSucc (Equiv.swap (start (slot i)) (out i) p) := by
  simp only [swaps, Fin.induction_succ, Equiv.trans_apply]

private theorem swaps_fixed (t : Fin (m+1)) (p : Vertex a b m)
    (hf : ∀ i : Fin m, i.val < t.val → p ≠ start (slot i) ∧ p ≠ out i) :
    swaps slot out t p = p := by
  induction t using Fin.induction with
  | zero => simp [swaps]
  | succ i ih =>
    obtain ⟨hx, hy⟩ := hf i (Nat.lt_succ_self i.val)
    rw [swaps_succ, Equiv.swap_apply_of_ne_of_ne hx hy]
    exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj))

variable (hinj : Function.Injective out)
variable (hne : ∀ i j, out i ≠ start j)
include hinj hne

/-- Only the swap at the gate itself acts on the fresh output before
the earlier swaps send the selected starting position to the gate input. -/
private theorem swaps_out (i : Fin m) (t : Fin (m+1)) (ht : i.val < t.val) :
    swaps slot out t (out i) = swaps slot out i.castSucc (start (slot i)) := by
  induction t using Fin.induction with
  | zero => exact (Nat.not_lt_zero _ ht).elim
  | succ r ih =>
    rw [swaps_succ]
    by_cases h : i = r
    · subst r
      rw [Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne (hne _ _) (fun e => h (hinj e))]
    exact ih (lt_of_le_of_ne (Nat.le_of_lt_succ ht) (fun he => h (Fin.ext he)))

private theorem swaps_start (j : Fin (width a b))
    (hnew : ∀ i, j = slot i → g.live i.succ j = out i)
    (hkeep : ∀ i, j ≠ slot i → g.live i.castSucc j = g.live i.succ j)
    (t : Fin (m+1)) : swaps slot out t (start j) = g.live t j := by
  induction t using Fin.induction with
  | zero => simp [swaps]
  | succ i ih =>
    rw [swaps_succ]
    by_cases h : j = slot i
    · rw [hnew i h, h, Equiv.swap_apply_left]
      exact swaps_fixed slot out _ _ (fun r hr =>
        ⟨hne i _, fun he => (ne_of_lt (show r < i from hr)) (hinj he).symm⟩)
    rw [Equiv.swap_apply_of_ne_of_ne (fun e => h (start_injective e)) (hne _ _).symm,
      ih, hkeep i h]

end Swaps

private theorem xSwaps_start (j : Fin (a+1)) (t : Fin (m+1)) :
    swaps g.xSlot outX t (start (j.castAdd (b+1))) = g.live t (j.castAdd (b+1)) := by
  apply g.swaps_start g.xSlot outX outX_injective outX_ne_start
  · intro i he
    rw [he, live_outX]
  · exact fun i h => g.live_next i _ h (x_ne_y j (g.col i))

private theorem ySwaps_start (j : Fin (b+1)) (t : Fin (m+1)) :
    swaps g.ySlot outY t (start (j.natAdd (a+1))) = g.live t (j.natAdd (a+1)) := by
  apply g.swaps_start g.ySlot outY outY_injective outY_ne_start
  · intro i he
    rw [he, live_outY]
  · exact fun i h => g.live_next i _ (x_ne_y (g.row i) j).symm h

/-- X outputs and starting X vertices are rearranged into X inputs and
finishing X vertices, leaving the other side fixed. -/
@[simp] theorem xPerm_outX (i : Fin m) : g.xPerm (outX i) = g.inX i := by
  rw [xPerm, swaps_out g.xSlot outX outX_injective outX_ne_start i _ i.isLt]
  exact g.xSwaps_start (g.row i) i.castSucc

@[simp] theorem xPerm_startX (j : Fin (a+1)) :
    g.xPerm (start (j.castAdd (b+1))) = g.finish (j.castAdd (b+1)) :=
  g.xSwaps_start j (Fin.last m)

@[simp] theorem xPerm_outY (i : Fin m) : g.xPerm (outY i) = outY i :=
  swaps_fixed g.xSlot outX _ _ fun r _ => ⟨outY_ne_start _ _, (outX_ne_outY r i).symm⟩

@[simp] theorem xPerm_startY (j : Fin (b+1)) :
    g.xPerm (start (j.natAdd (a+1))) = start (j.natAdd (a+1)) :=
  swaps_fixed g.xSlot outX _ _ fun r _ =>
    ⟨fun h => x_ne_y (g.row r) j (start_injective h.symm), (outX_ne_start r _).symm⟩

/-- The analogous partition on the Y side. -/
@[simp] theorem yPerm_outY (i : Fin m) : g.yPerm (outY i) = g.inY i := by
  rw [yPerm, swaps_out g.ySlot outY outY_injective outY_ne_start i _ i.isLt]
  exact g.ySwaps_start (g.col i) i.castSucc

@[simp] theorem yPerm_startY (j : Fin (b+1)) :
    g.yPerm (start (j.natAdd (a+1))) = g.finish (j.natAdd (a+1)) :=
  g.ySwaps_start j (Fin.last m)

@[simp] theorem yPerm_outX (i : Fin m) : g.yPerm (outX i) = outX i :=
  swaps_fixed g.ySlot outY _ _ fun r _ => ⟨outX_ne_start _ _, outX_ne_outY i r⟩

@[simp] theorem yPerm_startX (j : Fin (a+1)) :
    g.yPerm (start (j.castAdd (b+1))) = start (j.castAdd (b+1)) :=
  swaps_fixed g.ySlot outY _ _ fun r _ =>
    ⟨fun h => x_ne_y j (g.col r) (start_injective h), (outY_ne_start r _).symm⟩

end ER.Program
