import ER.TwistedVertex

/-!
# A layered schedule for multiplicative gates

At time `(i,u,v)` the Y wire is the vertex `(i,u)`, while the X wire
has label `(u,v)` or `(v,u)` according to the parity of the layer `i`.
The next gate on this X wire is `(i+1,v,u)`. Thus the internal X outputs
at an interface are indexed without repetition by its pairs of endpoints.
-/

namespace Solymosi.Layers
open ER ER.Program

abbrev Width (k : ℕ) := width (k^2-1) (k^2-1)
abbrev Vert (k : ℕ) := Vertex (k^2-1) (k^2-1) (k^3)

theorem width_eq (k : ℕ) [NeZero k] : Width k = 2 * k^2 := by
  have hk : 0 < k^2 := pow_pos (NeZero.pos k) _
  unfold Width width
  omega

/-- Lexicographic order: scan the layers first, then the Y wires in a layer,
then the k paths that visit the same Y wire. -/
def timeEquiv (k : ℕ) : (Fin k × Fin k × Fin k) ≃ Fin (k^3) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
      (finProdFinEquiv.trans (finCongr (by ring))))

variable {k : ℕ}

def time (i u v : Fin k) : Fin (k^3) := timeEquiv k (i,u,v)

theorem time_val (i u v : Fin k) :
    (time i u v).val = v.val + k * (u.val + k * i.val) := rfl

theorem time_surjective (t : Fin (k^3)) : ∃ i u v, time i u v = t := by
  obtain ⟨⟨i,u,v⟩,h⟩ := (timeEquiv k).surjective t
  exact ⟨i,u,v,h⟩

theorem time_injective {i u v i' u' v' : Fin k}
    (h : time i u v = time i' u' v') : i = i' ∧ u = u' ∧ v = v' := by
  simpa only [Prod.mk.injEq] using
    ((timeEquiv k).injective (a₁ := (i,u,v)) (a₂ := (i',u',v')) h)

private theorem digit_lt {r x y i j : ℕ} (hx : x < r) (hij : i < j) :
    x + r*i < y + r*j := by
  have h := Nat.mul_le_mul_left r hij
  rw [Nat.mul_succ] at h
  omega

theorem time_lt_layer {i j u v u' v' : Fin k} (h : i < j) :
    time i u v < time j u' v' :=
  digit_lt v.isLt (digit_lt u.isLt h)

theorem time_lt_gate {i u v v' : Fin k} (h : v < v') :
    time i u v < time i u v' := Nat.add_lt_add_right h _

def path (i u v : Fin k) : Fin k × Fin k :=
  if i.val % 2 = 0 then (u,v) else (v,u)

theorem path_inv (i u v : Fin k) :
    path i (path i u v).1 (path i u v).2 = (u,v) := by
  unfold path
  split <;> rfl

theorem path_next {i j : Fin k} (h : i.val + 1 = j.val) (u v : Fin k) :
    path j v u = path i u v := by
  unfold path
  split_ifs <;> first | rfl | omega

variable [NeZero k]

def wire (k : ℕ) [NeZero k] : (Fin k × Fin k) ≃ Fin (k^2-1+1) :=
  finProdFinEquiv.trans (finCongr (by
    have hk : 0 < k*k := Nat.mul_pos (NeZero.pos k) (NeZero.pos k)
    rw [sq, Nat.sub_add_cancel hk]))

def program (k : ℕ) [NeZero k] : Program (k^2-1) (k^2-1) (k^3) where
  row t :=
    let p := (timeEquiv k).symm t
    wire k (path p.1 p.2.1 p.2.2)
  col t :=
    let p := (timeEquiv k).symm t
    wire k (p.1,p.2.1)

def xWire (p : Fin k × Fin k) : Fin (Width k) :=
  (wire k p).castAdd (k^2-1+1)

def yWire (i u : Fin k) : Fin (Width k) :=
  (wire k (i,u)).natAdd (k^2-1+1)

@[simp] theorem xSlot_time (i u v : Fin k) :
    (program k).xSlot (time i u v) = xWire (path i u v) := by
  simp [xSlot, program, time, xWire]

@[simp] theorem ySlot_time (i u v : Fin k) :
    (program k).ySlot (time i u v) = yWire i u := by
  simp [ySlot, program, time, yWire]

theorem separated (p : Fin k × Fin k) (i u : Fin k) :
    xWire p ≠ yWire i u := by
  intro h
  have he := congrArg Fin.val h
  change (wire k p).val = k^2-1+1 + (wire k (i,u)).val at he
  omega

def xTime (p : Fin k × Fin k) (i : Fin k) : Fin (k^3) :=
  time i (path i p.1 p.2).1 (path i p.1 p.2).2

omit [NeZero k] in
@[simp] theorem xTime_path (i u v : Fin k) : xTime (path i u v) i = time i u v := by
  rw [xTime, path_inv]

theorem xVisits (p : Fin k × Fin k) :
    ER.Twisted.Layout.Visits (program k) (xWire p) (xTime p) := by
  refine ⟨fun _ _ h => time_lt_layer h, ?_⟩
  intro t h
  obtain ⟨i,u,v,rfl⟩ := time_surjective t
  rw [xSlot_time, ySlot_time] at h
  have he := (wire k).injective (Fin.castAdd_inj.mp (h.resolve_right (separated _ _ _)))
  rw [he]
  exact ⟨i, xTime_path i u v⟩

theorem yVisits (i u : Fin k) :
    ER.Twisted.Layout.Visits (program k) (yWire i u) (time i u) := by
  refine ⟨fun _ _ h => time_lt_gate h, ?_⟩
  intro t h
  obtain ⟨j,w,v,rfl⟩ := time_surjective t
  rw [xSlot_time, ySlot_time] at h
  have he := congrArg Fin.val (h.resolve_left (separated _ _ _).symm)
  have hw : wire k (i,u) = wire k (j,w) :=
    Fin.ext (Nat.add_left_cancel (n := k^2-1+1) he)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((wire k).injective hw)
  exact ⟨v,rfl⟩

theorem inX_first (i u v : Fin k) (hi : i.val = 0) :
    (program k).inX (time i u v) = start (xWire (path i u v)) := by
  rw [inX, xSlot_time]
  simpa only [xTime_path] using (xVisits (path i u v)).live_first hi

theorem outX_last (i u v : Fin k) (hi : i.val + 1 = k) :
    (outX (time i u v) : Vert k) = (program k).finish (xWire (path i u v)) := by
  rw [← (program k).live_outX, xSlot_time]
  simpa only [xTime_path] using (xVisits (path i u v)).live_last hi

theorem inX_next {i j : Fin k} (h : i.val + 1 = j.val) (u v : Fin k) :
    (program k).inX (time j v u) = outX (time i u v) := by
  rw [inX, ← (program k).live_outX, xSlot_time, xSlot_time, path_next h]
  have hs := (xVisits (path i u v)).live_consecutive h
  rw [xTime_path, ← path_next h, xTime_path, path_next h] at hs
  exact hs.symm

theorem inY_first (i u v : Fin k) (hv : v.val = 0) :
    (program k).inY (time i u v) = start (yWire i u) := by
  rw [inY, ySlot_time]
  exact (yVisits i u).live_first hv

theorem outY_last (i u v : Fin k) (hv : v.val + 1 = k) :
    (outY (time i u v) : Vert k) = (program k).finish (yWire i u) := by
  rw [← (program k).live_outY, ySlot_time]
  exact (yVisits i u).live_last hv

theorem inY_next (i u : Fin k) {v w : Fin k} (h : v.val + 1 = w.val) :
    (program k).inY (time i u w) = outY (time i u v) := by
  rw [inY, ← (program k).live_outY, ySlot_time, ySlot_time]
  exact ((yVisits i u).live_consecutive h).symm

/-- A complete bipartite interface. For any two vertices of consecutive
layers there is exactly one gate on the first whose X output is consumed
by a gate on the second. -/
theorem interface {i j : Fin k} (h : i.val + 1 = j.val) (u v : Fin k) :
    ∃! t : Fin (k^3), (program k).ySlot t = yWire i u ∧
      ∃ t', (program k).ySlot t' = yWire j v ∧
        (program k).inX t' = outX t := by
  refine ⟨time i u v, ⟨ySlot_time i u v, time j v u, ySlot_time j v u, inX_next h u v⟩, ?_⟩
  rintro t ⟨ht,t',ht',he⟩
  obtain ⟨w,rfl⟩ := (yVisits i u).cover t (.inr ht.symm)
  obtain ⟨z,rfl⟩ := (yVisits j v).cover t' (.inr ht'.symm)
  rw [inX_next h z v] at he
  obtain ⟨_,_,hvw⟩ := time_injective (outX_injective he)
  rw [hvw]

/-- No seed is idle. All k² X paths and all k² Y chains are used. -/
theorem all_used (j : Fin (Width k)) :
    ∃ t, (program k).inX t = start j ∨ (program k).inY t = start j := by
  obtain ⟨j|j,rfl⟩ := finSumFinEquiv.surjective j
  · obtain ⟨⟨u,v⟩,rfl⟩ := (wire k).surjective j
    refine ⟨time 0 u v, .inl ?_⟩
    exact inX_first 0 u v rfl
  · obtain ⟨⟨i,u⟩,rfl⟩ := (wire k).surjective j
    exact ⟨time i u 0, .inr (inY_first i u 0 rfl)⟩

end Solymosi.Layers

namespace Solymosi.Layers
open ER ER.Program

/-! ### Conservation in the interface matrices -/

private theorem chain_sum {n : ℕ} (a b : Fin n → ℤ)
    (ha : ∀ i : Fin n, i.val = 0 → a i = 0)
    (hb : ∀ i : Fin n, i.val + 1 = n → b i = 0)
    (hc : ∀ i j : Fin n, i.val + 1 = j.val → a j = b i) :
    ∑ i, a i = ∑ i, b i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ a, Fin.sum_univ_castSucc b, ha 0 rfl,
      hb (Fin.last n) rfl, zero_add, add_zero]
    exact Finset.sum_congr rfl (fun i _ => hc i.castSucc i.succ rfl)

private theorem propagate {n : ℕ} (a : Fin n → ℤ)
    (ha : ∀ i : Fin n, i.val = 0 → a i = 0)
    (hc : ∀ i j : Fin n, i.val + 1 = j.val → a j = a i) :
    ∀ i, a i = 0 := by
  cases n with
  | zero => exact fun i => i.elim0
  | succ n =>
    intro i
    induction i using Fin.induction with
    | zero => exact ha 0 rfl
    | succ j ih => exact (hc j.castSucc j.succ rfl).trans ih

private theorem matrix_zero {n : ℕ} (M : Fin n → Fin n → ℤ)
    (h : ∑ u, ∑ v, M u v = 0) (hn : ∀ u v, M u v ≤ 0) : ∀ u v, M u v = 0 := by
  have h' : ∑ p : Fin n × Fin n, M p.1 p.2 = 0 := by
    rw [Fintype.sum_prod_type]
    exact h
  exact fun u v =>
    (Finset.sum_eq_zero_iff_of_nonpos (fun p _ => hn p.1 p.2)).mp h' (u,v) (Finset.mem_univ _)

/-- The X output matrix at every layer sums to zero. If any entry is
positive and the other layers vanish, its own row and column each have
zero sum. A negative entry in that row then needs a positive in a
different column. -/
private theorem matrices {n : ℕ} (M : Fin n → Fin n → Fin n → ℤ)
    (hfirst : ∀ i : Fin n, i.val = 0 → ∀ u, ∑ v, M i u v = 0)
    (hlast : ∀ i : Fin n, i.val + 1 = n → ∀ u v, M i u v = 0)
    (hnext : ∀ i j : Fin n, i.val + 1 = j.val →
      ∀ u, ∑ v, M j u v = ∑ v, M i v u)
    (hone : ∀ i u v j w z, 0 < M i u v → 0 < M j w z → i = j ∧ u = w ∧ v = z) :
    ∀ i u v, M i u v = 0 := by
  have hsum : ∀ i, ∑ u, ∑ v, M i u v = 0 := by
    apply propagate
    · intro i hi
      exact Finset.sum_eq_zero (fun u _ => hfirst i hi u)
    · intro i j hij
      simp_rw [hnext i j hij]
      exact Finset.sum_comm
  intro i
  apply matrix_zero _ (hsum i)
  intro u v
  by_contra! hp
  have off : ∀ j, j ≠ i → ∀ w z, M j w z = 0 := by
    intro j hj
    apply matrix_zero _ (hsum j)
    intro w z
    exact not_lt.mp (fun h => hj (hone j w z i u v h hp).1)
  have row : ∑ w, M i u w = 0 := by
    by_cases hi : i.val = 0
    · exact hfirst i hi u
    let j : Fin n := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 = i.val := Nat.sub_add_cancel (by omega)
    rw [hnext j i hj u]
    exact Finset.sum_eq_zero (fun w _ => off j (by omega) w u)
  have col : ∀ w, ∑ z, M i z w = 0 := by
    intro w
    by_cases hi : i.val + 1 = n
    · exact Finset.sum_eq_zero (fun z _ => hlast i hi z w)
    let j : Fin n := ⟨i.val + 1, by omega⟩
    have hj : i.val + 1 = j.val := rfl
    rw [← hnext i j hj w]
    exact Finset.sum_eq_zero (fun z _ => off j (by omega) w z)
  have hor : ∀ w, w ≠ v → M i u w = 0 := by
    intro w hw
    have hnon : ∀ z ∈ Finset.univ, M i z w ≤ 0 :=
      fun z _ => not_lt.mp (fun h => hw (hone i z w i u v h hp).2.2)
    exact (Finset.sum_eq_zero_iff_of_nonpos hnon).mp (col w) u (Finset.mem_univ u)
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _) (fun w _ => hor w)] at row
  exact (ne_of_gt hp) row

variable {k : ℕ} [NeZero k]

/-- Summing over the gates visited by a Y wire cancels every internal Y
coordinate. The two remaining Y terms vanish at the pinned endpoints. -/
theorem vertex_sum (q : Vert k → ℤ)
    (hs : ∀ j, q (start j) = 0) (hf : ∀ j, q ((program k).finish j) = 0)
    (hg : ∀ i, q ((program k).inX i) + q ((program k).inY i) =
      q (outX i) + q (outY i)) (i u : Fin k) :
    ∑ v, q (outX (time i u v)) = ∑ v, q ((program k).inX (time i u v)) := by
  have hy : ∑ v, q ((program k).inY (time i u v)) = ∑ v, q (outY (time i u v)) := by
    apply chain_sum
    · intro v hv
      rw [inY_first i u v hv, hs]
    · intro v hv
      rw [outY_last i u v hv, hf]
    · intro v w h
      rw [inY_next i u h]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => hg (time i u v))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hy] at h
  exact (add_right_cancel h).symm

/-- Positive weights here correspond to poles of `u(X)`. Apart from the
identically zero flow, at least two distinct X outputs have positive
weight. Neither can be a boundary output by the pinning hypothesis. -/
theorem two_poles (k : ℕ) [NeZero k] (q : Vert k → ℤ)
    (hs : ∀ j, q (start j) = 0) (hf : ∀ j, q ((program k).finish j) = 0)
    (hg : ∀ i, q ((program k).inX i) + q ((program k).inY i) =
      q (outX i) + q (outY i)) :
    (∀ j, q j = 0) ∨ ∃ i j : Fin (k^3), i ≠ j ∧ 0 < q (outX i) ∧ 0 < q (outX j) := by
  by_cases h : ∃ i j : Fin (k^3), i ≠ j ∧ 0 < q (outX i) ∧ 0 < q (outX j)
  · exact .inr h
  left
  have hx : ∀ i u v : Fin k, q (outX (time i u v)) = 0 := by
    apply matrices
    · intro i hi u
      rw [vertex_sum q hs hf hg]
      exact Finset.sum_eq_zero (fun v _ => by rw [inX_first i u v hi, hs])
    · intro i hi u v
      rw [outX_last i u v hi, hf]
    · intro i j hij u
      rw [vertex_sum q hs hf hg]
      exact Finset.sum_congr rfl (fun v _ => by rw [inX_next hij v u])
    · intro i u v j w z hp hp'
      apply time_injective
      by_contra hne
      exact h ⟨_,_,hne,hp,hp'⟩
  have hi : ∀ i u v : Fin k, q ((program k).inX (time i u v)) = 0 := by
    intro i u v
    by_cases hz : i.val = 0
    · rw [inX_first i u v hz, hs]
    let j : Fin k := ⟨i.val-1,by omega⟩
    have hj : j.val + 1 = i.val := Nat.sub_add_cancel (by omega)
    rw [inX_next hj v u, hx]
  have hy : ∀ i u v : Fin k, q (outY (time i u v)) = 0 := by
    intro i u
    have he (v : Fin k) : q (outY (time i u v)) = q ((program k).inY (time i u v)) := by
      have ht := hg (time i u v)
      rwa [hi, hx, zero_add, zero_add, eq_comm] at ht
    apply propagate
    · intro v hv
      rw [he, inY_first i u v hv, hs]
    · intro v w hvw
      rw [he w, inY_next i u hvw]
  rintro (t|j)
  · obtain ⟨i,u,v,rfl⟩ := time_surjective t
    exact hy i u v
  obtain ⟨j | t,rfl⟩ := finSumFinEquiv.surjective j
  · exact hs j
  obtain ⟨i,u,v,rfl⟩ := time_surjective t
  exact hx i u v

end Solymosi.Layers
