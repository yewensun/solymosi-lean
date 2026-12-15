import ER.TwistedVertex

/-!
# From program vertices to padded diagonal paths

The two oriented slots at a gate go from input X to input Y, and from
output Y to output X. A vertex weight is copied onto its track. Outside
the portion of a diagonal meeting the rectangle the weight is set to
zero. The zero boundary condition ensures agreement at all ends, and
each actual slot contributes exactly once to sums along the paths.
-/

namespace ER.Twisted

open Program Finset

variable {a b m u v s : ℕ}

abbrev SlotID (u v s : ℕ) := (Fin u × Fin v × ZMod s) × Bool

namespace SlotID

def path (e : SlotID u v s) : Track u v s :=
  if e.2 then outTrack e.1.1 e.1.2.1 e.1.2.2 else inTrack e.1.1 e.1.2.1 e.1.2.2

def pos (e : SlotID u v s) : ℕ := stage e.1.1 e.1.2.1

def location (e : SlotID u v s) : Track u v s × ℕ := (e.path, e.pos)

theorem pos_lt (e : SlotID u v s) : e.pos < u + v - 1 := stage_lt _ _

theorem location_injective : Function.Injective (location (u := u) (v := v) (s := s)) := by
  rintro ⟨⟨i, j, z⟩, c⟩ ⟨⟨i', j', z'⟩, c'⟩ h
  cases c <;> cases c' <;> simp [location, path, pos] at h
  · obtain ⟨rfl, rfl, rfl⟩ := inTrack_once h.2 h.1
    rfl
  · exact (inTrack_ne_outTrack_at h.2 h.1).elim
  · exact (inTrack_ne_outTrack_at h.2.symm h.1.symm).elim
  · obtain ⟨rfl, rfl, rfl⟩ := outTrack_once h.2 h.1
    rfl

theorem partner (e : SlotID u v s) : ∃ p, Meet u v s e.pos e.path p := by
  rcases e with ⟨⟨i, j, z⟩, c⟩
  cases c
  · exact ⟨outTrack i j z, Or.inl ⟨i, j, z, rfl, rfl, rfl⟩⟩
  · exact ⟨inTrack i j z, Or.inr ⟨i, j, z, rfl, rfl, rfl⟩⟩

end SlotID

namespace Layout

variable [NeZero s] (L : Layout a b m u v s)

def source (e : SlotID u v s) : Vertex a b m :=
  if e.2 then outY (L.time e.1.1 e.1.2.1 e.1.2.2)
  else L.program.inX (L.time e.1.1 e.1.2.1 e.1.2.2)

def target (e : SlotID u v s) : Vertex a b m :=
  if e.2 then outX (L.time e.1.1 e.1.2.1 e.1.2.2)
  else L.program.inY (L.time e.1.1 e.1.2.1 e.1.2.2)

variable {R : Type*} [Zero R] (w : Vertex a b m → R)

/-- Weights vanish at the two pinned cuts, including idle wires. -/
structure Pinned : Prop where
  first : ∀ q, w (start q) = 0
  last : ∀ q, w (L.program.finish q) = 0

variable {w}

/-- Every nonzero source is the target of a slot one stage earlier. -/
theorem predecessor (h : L.Pinned w) (e : SlotID u v s) (hw : w (L.source e) ≠ 0) :
    ∃ f, f.path = e.path ∧ f.pos + 1 = e.pos ∧ L.target f = L.source e := by
  rcases e with ⟨⟨i, j, z⟩, c⟩
  cases c
  · have hj : j.val ≠ 0 := by
      intro hz
      apply hw
      change w (L.program.inX (L.time i j z)) = 0
      rw [L.inX_first i j z hz, h.first]
    let j' : Fin v := ⟨j.val - 1, by omega⟩
    have he : j'.val + 1 = j.val := by simp only [j']; omega
    exact ⟨((i, j', z), true), outTrack_x_next i j' j z he,
      stage_x_next i j' j he, (L.inX_next i j' j z he).symm⟩
  · have hi : i.val + 1 ≠ u := by
      intro hz
      apply hw
      change w (outY (L.time i j z)) = 0
      rw [L.outY_last i j z hz, h.last]
    let i' : Fin u := ⟨i.val + 1, by omega⟩
    exact ⟨((i', j, z - (j.val : ZMod s)), false), (outTrack_y_next i i' j z rfl).symm,
      stage_y_next i i' j rfl, L.inY_next i i' j z rfl⟩

/-- Every nonzero target is the source of a slot one stage later. -/
theorem successor (h : L.Pinned w) (e : SlotID u v s) (hw : w (L.target e) ≠ 0) :
    ∃ f, f.path = e.path ∧ f.pos = e.pos + 1 ∧ L.source f = L.target e := by
  rcases e with ⟨⟨i, j, z⟩, c⟩
  cases c
  · have hi : i.val ≠ 0 := by
      intro hz
      apply hw
      change w (L.program.inY (L.time i j z)) = 0
      rw [L.inY_first i j z hz, h.first]
    let i' : Fin u := ⟨i.val - 1, by omega⟩
    have he : i'.val + 1 = i.val := by simp only [i']; omega
    let z' := z + (j.val : ZMod s)
    refine ⟨((i', j, z'), true), ?_, (stage_y_next i' i j he).symm, ?_⟩
    · change outTrack i' j z' = inTrack i j z
      rw [outTrack_y_next i' i j z' he, show z' - (j.val : ZMod s) = z by simp [z']]
    · change outY (L.time i' j z') = L.program.inY (L.time i j z)
      rw [← L.inY_next i' i j z' he, show z' - (j.val : ZMod s) = z by simp [z']]
  · have hj : j.val + 1 ≠ v := by
      intro hz
      apply hw
      change w (outX (L.time i j z)) = 0
      rw [L.outX_last i j z hz, h.last]
    let j' : Fin v := ⟨j.val + 1, by omega⟩
    exact ⟨((i, j', z), false), (outTrack_x_next i j j' z rfl).symm,
      (stage_x_next i j j' rfl).symm, L.inX_next i j j' z rfl⟩

/-- Zero extension of the source weights along the disjoint tracks. -/
noncomputable def trackWeight (w : Vertex a b m → R) (p : Track u v s) (t : ℕ) : R :=
  Function.extend SlotID.location (w ∘ L.source) (fun _ => 0) (p, t)

theorem weight_source (w : Vertex a b m → R) (e : SlotID u v s) :
    L.trackWeight w e.path e.pos = w (L.source e) :=
  SlotID.location_injective.extend_apply (w ∘ L.source) (fun _ => 0) e

theorem source_of_weight_ne {p : Track u v s} {t : ℕ} (h : L.trackWeight w p t ≠ 0) :
    ∃ e : SlotID u v s, e.path = p ∧ e.pos = t ∧ w (L.source e) ≠ 0 := by
  by_cases he : ∃ e, SlotID.location e = (p, t)
  · obtain ⟨e, he⟩ := he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨e, rfl, rfl, by rw [← L.weight_source w e]; exact h⟩
  · exact (h (Function.extend_apply' _ _ _ he)).elim

theorem weight_target (h : L.Pinned w) (e : SlotID u v s) :
    L.trackWeight w e.path (e.pos + 1) = w (L.target e) := by
  by_cases he : w (L.target e) = 0
  · rw [he]
    by_contra hne
    obtain ⟨f, hf, ht, hn⟩ := L.source_of_weight_ne hne
    obtain ⟨g, hg, hu, hgf⟩ := L.predecessor h f hn
    have heq : g = e := SlotID.location_injective (Prod.ext (hg.trans hf) (by
      change g.pos = e.pos
      omega))
    subst g
    exact hn (hgf ▸ he)
  · obtain ⟨f, hf, ht, heq⟩ := L.successor h e he
    rw [← hf, ← ht, L.weight_source w f, heq]

theorem weight_start (h : L.Pinned w) (p : Track u v s) :
    L.trackWeight w p 0 = 0 := by
  by_contra he
  obtain ⟨e, _, ht, hn⟩ := L.source_of_weight_ne he
  obtain ⟨f, _, hu, _⟩ := L.predecessor h e hn
  omega

theorem weight_finish (w : Vertex a b m → R) (p : Track u v s) :
    L.trackWeight w p (u + v - 1) = 0 := by
  by_contra he
  obtain ⟨e, _, ht, _⟩ := L.source_of_weight_ne he
  have := e.pos_lt
  omega

theorem active_slot (h : L.Pinned w) {p : Track u v s} {t : ℕ}
    (hw : L.trackWeight w p t ≠ 0 ∨ L.trackWeight w p (t + 1) ≠ 0) :
    ∃ e : SlotID u v s, e.path = p ∧ e.pos = t := by
  rcases hw with hw | hw
  · obtain ⟨e, hp, ht, _⟩ := L.source_of_weight_ne hw
    exact ⟨e, hp, ht⟩
  · obtain ⟨e, hp, ht, hn⟩ := L.source_of_weight_ne hw
    obtain ⟨f, hf, hu, _⟩ := L.predecessor h e hn
    exact ⟨f, hf.trans hp, by omega⟩

theorem active_partner (h : L.Pinned w) {p : Track u v s} {t : ℕ}
    (hw : L.trackWeight w p t ≠ 0 ∨ L.trackWeight w p (t + 1) ≠ 0) :
    ∃ q, Meet u v s t p q := by
  obtain ⟨e, rfl, rfl⟩ := L.active_slot h hw
  exact e.partner

theorem weight_inX (w : Vertex a b m → R) (i : Fin u) (j : Fin v) (z : ZMod s) :
    L.trackWeight w (inTrack i j z) (stage i j) = w (L.program.inX (L.time i j z)) :=
  L.weight_source w ((i,j,z),false)

theorem weight_inY (h : L.Pinned w) (i : Fin u) (j : Fin v) (z : ZMod s) :
    L.trackWeight w (inTrack i j z) (stage i j + 1) = w (L.program.inY (L.time i j z)) :=
  L.weight_target h ((i,j,z),false)

theorem weight_outX (h : L.Pinned w) (i : Fin u) (j : Fin v) (z : ZMod s) :
    L.trackWeight w (outTrack i j z) (stage i j + 1) = w (outX (L.time i j z)) :=
  L.weight_target h ((i,j,z),true)

theorem weight_outY (w : Vertex a b m → R) (i : Fin u) (j : Fin v) (z : ZMod s) :
    L.trackWeight w (outTrack i j z) (stage i j) = w (outY (L.time i j z)) :=
  L.weight_source w ((i,j,z),true)

/-- Every nonzero vertex is realized on a track, including output vertices
which do not need to be identified using the next sampling step. -/
theorem weight_realized (h : L.Pinned w) (x : Vertex a b m) (hx : w x ≠ 0) :
    ∃ p : Track u v s, ∃ t ≤ u + v - 1, L.trackWeight w p t = w x := by
  rcases x with y | x
  · obtain ⟨i, j, z, rfl⟩ := L.time_surjective y
    exact ⟨outTrack i j z, stage i j, (stage_lt i j).le, L.weight_outY w i j z⟩
  · obtain ⟨x | x, rfl⟩ := finSumFinEquiv.surjective x
    · exact (hx (h.first x)).elim
    · obtain ⟨i, j, z, rfl⟩ := L.time_surjective x
      exact ⟨outTrack i j z, stage i j + 1, stage_lt i j, L.weight_outX h i j z⟩

variable {M : Type*} [AddCommMonoid M]

/-- Sum an arbitrary slot contribution on the padded tracks. Adjacent
zeros contribute nothing and the orientation of the outgoing slot is Y,X. -/
theorem sum_tracks (h : L.Pinned w) (f : R → R → M) (hf : f 0 0 = 0) :
    (∑ p, ∑ t ∈ range (u + v - 1), f (L.trackWeight w p t) (L.trackWeight w p (t+1))) =
    ∑ i : Fin m, (f (w (L.program.inX i)) (w (L.program.inY i)) +
      f (w (outY i)) (w (outX i))) := by
  classical
  let cost (e : SlotID u v s) := f (w (L.source e)) (w (L.target e))
  let pathCost (x : Track u v s × ℕ) :=
    f (L.trackWeight w x.1 x.2) (L.trackWeight w x.1 (x.2 + 1))
  have hs : (∑ e, cost e) = ∑ x ∈ univ ×ˢ range (u+v-1), pathCost x := by
    apply sum_of_injOn SlotID.location SlotID.location_injective.injOn
    · intro e _
      exact mem_product.mpr ⟨mem_univ _, mem_range.mpr e.pos_lt⟩
    · rintro ⟨p, t⟩ _ hx
      have hn : ¬ (L.trackWeight w p t ≠ 0 ∨ L.trackWeight w p (t+1) ≠ 0) := by
        intro ha
        obtain ⟨e, rfl, rfl⟩ := L.active_slot h ha
        exact hx ⟨e, mem_univ _, rfl⟩
      push Not at hn
      simp only [pathCost, hn.1, hn.2, hf]
    · intro e _
      simp only [pathCost, cost, SlotID.location, L.weight_source w, L.weight_target h]
  rw [sum_product] at hs
  refine hs.symm.trans ?_
  rw [Fintype.sum_prod_type]
  apply Fintype.sum_equiv L.timeEquiv
  rintro ⟨i,j,z⟩
  rw [Fintype.sum_bool, add_comm]
  rfl

/-- In particular the sum of absolute differences along paths equals
the sum of the two absolute differences at every gate. -/
theorem total_variation {w : Vertex a b m → ℤ} (h : L.Pinned w) :
    (∑ p, ∑ t ∈ range (u + v - 1), |L.trackWeight w p t - L.trackWeight w p (t+1)|) =
    ∑ i : Fin m, (|w (L.program.inX i) - w (L.program.inY i)| +
      |w (outX i) - w (outY i)|) := by
  refine (L.sum_tracks h (fun x y => |x-y|) (by simp)).trans ?_
  apply sum_congr rfl
  intro i _
  rw [abs_sub_comm (w (outY i))]

end Layout
end ER.Twisted
