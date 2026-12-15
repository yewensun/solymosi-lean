import ER.CrossOrder
import ER.SweepDet

/-!
# Choosing the free vertex in each crossed gate

The two new vertices at a gate always have equal rank, so interchanging
their roles preserves all strict inequalities needed by the sweep.
-/

namespace ER.Program

open SweepDet (rank')

variable {a b m : ℕ}

@[simp] theorem rank_start (r : Fin m → ℕ) (j : Fin (width a b)) :
    rank' r (start (a := a) (b := b) j) = 0 :=
  SweepDet.rank_P r j

@[simp] theorem rank_outX (r : Fin m → ℕ) (i : Fin m) :
    rank' r (outX (a := a) (b := b) i) = r i + 1 :=
  SweepDet.rank_X r i

@[simp] theorem rank_outY (r : Fin m → ℕ) (i : Fin m) :
    rank' r (outY (a := a) (b := b) i) = r i + 1 := rfl

theorem vertex_cases (v : Vertex a b m) :
    (∃ j, v = start j) ∨ (∃ i, v = outX i) ∨ (∃ i, v = outY i) :=
  SweepDet.cases_vertex v

section Order

variable {e : Equiv.Perm (Vertex a b m)} {r : Fin m → ℕ} {i : Fin m} {v t : Vertex a b m}

theorem Before.rank_lt (h : Before e r i (e v)) : rank' r v < r i + 1 := by
  rcases h with ⟨j, he⟩ | ⟨j, hj, he | he⟩
  · rw [e.injective he, rank_start]
    exact Nat.succ_pos _
  · rw [e.injective he, rank_outX]
    exact Nat.succ_lt_succ hj
  · rw [e.injective he, rank_outY]
    exact Nat.succ_lt_succ hj

theorem before_iff_rank_lt : Before e r i (e v) ↔ rank' r v < r i + 1 := by
  refine ⟨Before.rank_lt, ?_⟩
  intro h
  rcases vertex_cases v with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl ⟨j, rfl⟩
  · rw [rank_outX] at h
    exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ h, Or.inl rfl⟩
  · rw [rank_outY] at h
    exact Or.inr ⟨j, Nat.lt_of_succ_lt_succ h, Or.inr rfl⟩

theorem Before.ne_outX (h : Before e r i t) : t ≠ e (outX i) := by
  rintro rfl
  simpa only [rank_outX, lt_self_iff_false] using h.rank_lt

theorem Before.ne_outY (h : Before e r i t) : t ≠ e (outY i) := by
  rintro rfl
  simpa only [rank_outY, lt_self_iff_false] using h.rank_lt

end Order

private def chooseOutputs (s : Fin m → Bool) : Vertex a b m → Vertex a b m :=
  Sum.elim (fun i => if s i then outY i else outX i)
    ((Sum.elim start (fun i => if s i then outX i else outY i)) ∘ finSumFinEquiv.symm)

private theorem chooseOutputs_start (s : Fin m → Bool) (j : Fin (width a b)) :
    chooseOutputs (a := a) (b := b) s (start j) = start j := by
  simp only [chooseOutputs, start, Sum.elim_inr, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inl]

private theorem chooseOutputs_outX (s : Fin m → Bool) (i : Fin m) :
    chooseOutputs (a := a) (b := b) s (outX i) = if s i then outX i else outY i := by
  simp only [chooseOutputs, outX, Sum.elim_inr, Function.comp_apply, Equiv.symm_apply_apply]

private theorem chooseOutputs_outY (s : Fin m → Bool) (i : Fin m) :
    chooseOutputs (a := a) (b := b) s (outY i) = if s i then outY i else outX i := rfl

private theorem chooseOutputs_involutive (s : Fin m → Bool) :
    Function.Involutive (chooseOutputs (a := a) (b := b) s) := by
  intro v
  rcases vertex_cases v with ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [chooseOutputs_start, chooseOutputs_start]
  · cases h : s i <;> simp [chooseOutputs_outX, chooseOutputs_outY, h]
  · cases h : s i <;> simp [chooseOutputs_outX, chooseOutputs_outY, h]

/-- Relabel the gates without permuting any pins or changing the rank of a vertex. -/
def outputPerm (s : Fin m → Bool) : Equiv.Perm (Vertex a b m) where
  toFun := chooseOutputs s
  invFun := chooseOutputs s
  left_inv := chooseOutputs_involutive s
  right_inv := chooseOutputs_involutive s

@[simp] theorem outputPerm_start (s : Fin m → Bool) (j : Fin (width a b)) :
    outputPerm (a := a) (b := b) s (start j) = start j :=
  chooseOutputs_start s j

@[simp] theorem outputPerm_outX (s : Fin m → Bool) (i : Fin m) :
    outputPerm (a := a) (b := b) s (outX i) = if s i then outX i else outY i :=
  chooseOutputs_outX s i

@[simp] theorem outputPerm_outY (s : Fin m → Bool) (i : Fin m) :
    outputPerm (a := a) (b := b) s (outY i) = if s i then outY i else outX i :=
  chooseOutputs_outY s i

@[simp] theorem rank_outputPerm (r : Fin m → ℕ) (s : Fin m → Bool) (v : Vertex a b m) :
    rank' r (outputPerm s v) = rank' r v := by
  rcases vertex_cases v with ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [outputPerm_start]
  · cases h : s i <;> simp [h]
  · cases h : s i <;> simp [h]

theorem before_outputPerm_iff (e : Equiv.Perm (Vertex a b m)) (r : Fin m → ℕ)
    (s : Fin m → Bool) (i : Fin m) (t : Vertex a b m) :
    Before ((outputPerm s).trans e) r i t ↔ Before e r i t := by
  obtain ⟨v, rfl⟩ := ((outputPerm s).trans e).surjective t
  rw [before_iff_rank_lt, Equiv.trans_apply, before_iff_rank_lt, rank_outputPerm]

variable (g : Program a b m)

/-- A true choice keeps X as free coordinate and Y as the equation pivot.
For a false choice their roles are exchanged before applying the crossing. -/
def pivotPerm (dir : Bool) (s : Fin m → Bool) : Equiv.Perm (Vertex a b m) :=
  (outputPerm s).trans (g.crossPerm dir)

@[simp] theorem pivotPerm_outX (dir : Bool) (s : Fin m → Bool) (i : Fin m) :
    g.pivotPerm dir s (outX i) = if s i then g.newX dir i else g.newY dir i := by
  cases h : s i <;> simp [pivotPerm, h]

@[simp] theorem pivotPerm_outY (dir : Bool) (s : Fin m → Bool) (i : Fin m) :
    g.pivotPerm dir s (outY i) = if s i then g.newY dir i else g.newX dir i := by
  cases h : s i <;> simp [pivotPerm, h]

@[simp] theorem pivotPerm_start (dir : Bool) (s : Fin m → Bool) (j : Fin (width a b)) :
    g.pivotPerm dir s (start j) = g.crossPerm dir (start j) := by
  simp [pivotPerm]

theorem before_pivotPerm_iff (dir : Bool) (s : Fin m → Bool) (r : Fin m → ℕ)
    (i : Fin m) (v : Vertex a b m) :
    Before (g.pivotPerm dir s) r i v ↔ Before (g.crossPerm dir) r i v :=
  before_outputPerm_iff _ _ _ _ _

theorem pivotPerm_new_iff (dir : Bool) (s : Fin m → Bool) (i : Fin m) (v : Vertex a b m) :
    (g.pivotPerm dir s v = g.newX dir i ∨ g.pivotPerm dir s v = g.newY dir i) ↔
      (v = outX i ∨ v = outY i) := by
  have he := (g.pivotPerm dir s).injective.eq_iff (a := v) (b := outX i)
  have hf := (g.pivotPerm dir s).injective.eq_iff (a := v) (b := outY i)
  cases h : s i <;> simp only [pivotPerm_outX, pivotPerm_outY, h, Bool.false_eq_true,
    ↓reduceIte] at he hf
  · rw [hf, he, or_comm]
  · rw [he, hf]

variable {g} {dir : Bool} {r : Fin m → ℕ} {s : Fin m → Bool} {i : Fin m}
  {v : Vertex a b m}

theorem Ordered.before_newX (ho : g.Ordered dir r) (s : Fin m → Bool) (i : Fin m) :
    Before (g.pivotPerm dir s) r i (g.newX (!dir) i) :=
  (g.before_pivotPerm_iff dir s r i _).mpr (ho i).1

theorem Ordered.before_newY (ho : g.Ordered dir r) (s : Fin m → Bool) (i : Fin m) :
    Before (g.pivotPerm dir s) r i (g.newY (!dir) i) :=
  (g.before_pivotPerm_iff dir s r i _).mpr (ho i).2

theorem Ordered.rank_lt_newX (ho : g.Ordered dir r)
    (he : g.pivotPerm dir s v = g.newX (!dir) i) : rank' r v < r i + 1 := by
  apply Before.rank_lt (e := g.pivotPerm dir s)
  rw [he]
  exact ho.before_newX s i

theorem Ordered.rank_lt_newY (ho : g.Ordered dir r)
    (he : g.pivotPerm dir s v = g.newY (!dir) i) : rank' r v < r i + 1 := by
  apply Before.rank_lt (e := g.pivotPerm dir s)
  rw [he]
  exact ho.before_newY s i

end ER.Program
