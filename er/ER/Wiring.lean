import ER.ProgramVertex

/-!
# Realizing an ordered wiring by a replacement program

The two sorts of input propagate separately. A label is consumed at
most once, and a label supplied by a gate is used only at a later gate.
The initial wires are precisely the inputs not supplied by any gate.
-/

namespace ER

/-- An ordered list of gates equipped with concrete vertex labels. -/
structure Wiring (m : ℕ) (V : Type) where
  xIn : Fin m → V
  yIn : Fin m → V
  xOut : Fin m → V
  yOut : Fin m → V
  injIn : Function.Injective (Sum.elim xIn yIn)
  injOut : Function.Injective (Sum.elim xOut yOut)
  sepXY : ∀ i j, xOut i ≠ yIn j
  sepYX : ∀ i j, yOut i ≠ xIn j
  ltX : ∀ i j, xOut i = xIn j → i < j
  ltY : ∀ i j, yOut i = yIn j → i < j

namespace Wiring

open Program Finset

variable {m : ℕ} {V : Type} [DecidableEq V]

def freshX (W : Wiring m V) : Finset V := univ.image W.xIn \ univ.image W.xOut
def freshY (W : Wiring m V) : Finset V := univ.image W.yIn \ univ.image W.yOut

section Lane

variable {d : ℕ}

/-- Consume an input at a position carrying its label and place the
output there. The availability proof below rules out a missing input. -/
private noncomputable def trace (I O : Fin m → V) (u : Fin d → V) :
    Fin (m+1) → Fin d → V :=
  Fin.induction (motive := fun _ => Fin d → V) u fun i old =>
    if h : ∃ j, old j = I i then Function.update old h.choose (O i) else old

private theorem trace_step {I O : Fin m → V} {u : Fin d → V}
    {i : Fin m} (h : ∃ j, trace I O u i.castSucc j = I i) :
    trace I O u i.succ = Function.update (trace I O u i.castSucc) h.choose (O i) := by
  unfold trace at *
  rw [Fin.induction_succ, dite_eq_left h]

/-- An unconsumed input is already present once every gate that can
supply it has run. The current input is a special case of this invariant. -/
private theorem available (I O : Fin m → V) (u : Fin d → V)
    (hi : Function.Injective I) (hlt : ∀ i j, O i = I j → i < j)
    (hstart : ∀ j, (∀ i, O i ≠ I j) → ∃ p, u p = I j)
    (t : Fin (m+1)) (j : Fin m) (hj : t.val ≤ j.val)
    (hprev : ∀ i, O i = I j → i.val < t.val) :
    ∃ p, trace I O u t p = I j := by
  induction t using Fin.induction generalizing j with
  | zero =>
    have h := hstart j (fun i e => Nat.not_lt_zero _ (hprev i e))
    simpa only [trace, Fin.induction_zero] using h
  | succ i ih =>
    have ha := ih i le_rfl (fun k e => hlt k i e)
    rw [trace_step ha]
    by_cases he : O i = I j
    · exact ⟨ha.choose, (Function.update_self _ _ _).trans he⟩
    have hlt' : i.val < j.val := hj
    have hprev' (k : Fin m) (e : O k = I j) : k.val < i.castSucc.val := by
      have hk : k.val ≤ i.val := Nat.le_of_lt_succ (hprev k e)
      exact lt_of_le_of_ne hk (fun h => he ((Fin.ext h : k = i) ▸ e))
    obtain ⟨p,hp⟩ := ih j hlt'.le hprev'
    have hne : p ≠ ha.choose := by
      intro h
      have heq : I i = I j := ha.choose_spec.symm.trans ((congrArg _ h.symm).trans hp)
      exact (show i ≠ j from ne_of_lt hlt') (hi heq)
    exact ⟨p, (Function.update_of_ne hne _ _).trans hp⟩

private theorem schedule (I O : Fin m → V)
    (u : Fin d ≃ ↥(univ.image I \ univ.image O))
    (hi : Function.Injective I) (hlt : ∀ i j, O i = I j → i < j) :
    ∃ (s : Fin m → Fin d) (U : Fin (m+1) → Fin d → V),
      (∀ p, U 0 p = u p) ∧
      (∀ i, U i.castSucc (s i) = I i) ∧
      (∀ i, U i.succ = Function.update (U i.castSucc) (s i) (O i)) := by
  let f : Fin d → V := fun i => u i
  have hstart (j : Fin m) (h : ∀ i, O i ≠ I j) : ∃ p, f p = I j := by
    have hm : I j ∈ univ.image I \ univ.image O := by
      refine mem_sdiff.mpr ⟨mem_image_of_mem I (mem_univ j), ?_⟩
      intro he
      obtain ⟨i,_,e⟩ := mem_image.mp he
      exact h i e
    obtain ⟨p,hp⟩ := u.surjective ⟨_,hm⟩
    exact ⟨p, congrArg Subtype.val hp⟩
  have h (i : Fin m) : ∃ p, trace I O f i.castSucc p = I i :=
    available I O f hi hlt hstart _ i le_rfl (fun j e => hlt j i e)
  exact ⟨fun i => (h i).choose, trace I O f, fun _ => rfl,
    fun i => (h i).choose_spec, fun i => trace_step (h i)⟩

end Lane

variable {a b : ℕ}

theorem fresh_ne_outX (W : Wiring m V) {v : V} (hv : v ∈ W.freshX ∪ W.freshY)
    (i : Fin m) : v ≠ W.xOut i := by
  rcases mem_union.mp hv with h|h
  · rintro rfl
    exact (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ _))
  · obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_sdiff.mp h).1
    exact (W.sepXY i j).symm

theorem fresh_ne_outY (W : Wiring m V) {v : V} (hv : v ∈ W.freshX ∪ W.freshY)
    (i : Fin m) : v ≠ W.yOut i := by
  rcases mem_union.mp hv with h|h
  · obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_sdiff.mp h).1
    exact (W.sepYX i j).symm
  · rintro rfl
    exact (mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ _))

theorem disjoint_fresh (W : Wiring m V) : Disjoint W.freshX W.freshY := by
  apply Finset.disjoint_left.mpr
  intro v hx hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_sdiff.mp hx).1
  obtain ⟨j,_,h⟩ := mem_image.mp (mem_sdiff.mp hy).1
  exact (Sum.elim_injective.mp W.injIn).2.2 i j h.symm

/-- The labels of all program vertices are fixed once the initial
positions are enumerated. There are no collisions with any output. -/
private theorem label_vertices (W : Wiring m V) (x : Fin (a+1) ≃ ↥W.freshX)
    (y : Fin (b+1) ≃ ↥W.freshY) :
    ∃ label : Vertex a b m → V, Function.Injective label ∧
      (∀ j, label (start (j.castAdd (b+1))) = x j) ∧
      (∀ j, label (start (j.natAdd (a+1))) = y j) ∧
      (∀ i, label (outX i) = W.xOut i) ∧
      (∀ i, label (outY i) = W.yOut i) ∧
      ∀ j, label (start j) ∈ W.freshX ∪ W.freshY := by
  let f : Fin (a+1) → V := fun i => x i
  let h : Fin (b+1) → V := fun i => y i
  let U : Fin (width a b) → V := Sum.elim f h ∘ finSumFinEquiv.symm
  have hU : Function.Injective U := by
    apply Function.Injective.comp _ finSumFinEquiv.symm.injective
    refine Function.Injective.sumElim (Subtype.val_injective.comp x.injective)
      (Subtype.val_injective.comp y.injective) ?_
    intro i j e
    exact Finset.disjoint_left.mp W.disjoint_fresh (x i).property
      (show f i ∈ W.freshY from e.symm ▸ (y j).property)
  have hm (i) : U i ∈ W.freshX ∪ W.freshY := by
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := a+1) (n := b+1)).surjective i
    rw [show U (finSumFinEquiv j) = Sum.elim f h j by simp [U]]
    cases j with
    | inl j => exact mem_union.mpr (.inl (x j).property)
    | inr j => exact mem_union.mpr (.inr (y j).property)
  let R : Fin (width a b + m) → V := Sum.elim U W.xOut ∘ finSumFinEquiv.symm
  obtain ⟨hX,hY,hXY⟩ := Sum.elim_injective.mp W.injOut
  have hR : Function.Injective R :=
    (hU.sumElim hX (fun i j => W.fresh_ne_outX (hm i) j)).comp finSumFinEquiv.symm.injective
  have hsep (i j) : W.yOut i ≠ R j := by
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := width a b) (n := m)).surjective j
    rw [show R (finSumFinEquiv j) = Sum.elim U W.xOut j by simp [R]]
    cases j with
    | inl j => exact (W.fresh_ne_outY (hm j) i).symm
    | inr j => exact (hXY j i).symm
  let label : Vertex a b m → V := Sum.elim W.yOut R
  have hstart (j) : label (start j) = U j := by simp [label,start,R]
  refine ⟨label,hY.sumElim hR hsep,?_,?_,?_,fun _ => rfl,fun j => hstart j ▸ hm j⟩
  · intro j
    simp [hstart,U,f]
  · intro j
    simp [hstart,U,h]
  · intro i
    simp [label,R,outX]

private theorem slot_ne (i : Fin (a+1)) (j : Fin (b+1)) :
    i.castAdd (b+1) ≠ j.natAdd (a+1) := by
  intro e
  have h := congrArg Fin.val e
  change i.val = a+1+j.val at h
  omega

/-- Realize the wiring with prescribed numbers of initial positions.
The label of each initial position belongs to the appropriate input
family, and the labels of all vertices are distinct. -/
theorem program_of_card (W : Wiring m V) (hx : a+1 = W.freshX.card)
    (hy : b+1 = W.freshY.card) :
    ∃ (g : Program a b m) (label : Vertex a b m → V), Function.Injective label ∧
      (∀ i, label (g.inX i) = W.xIn i) ∧ (∀ i, label (g.inY i) = W.yIn i) ∧
      (∀ i, label (outX i) = W.xOut i) ∧ (∀ i, label (outY i) = W.yOut i) ∧
      ∀ j, label (start j) ∈ W.freshX ∪ W.freshY := by
  let x := (Finset.equivFinOfCardEq hx.symm).symm
  let y := (Finset.equivFinOfCardEq hy.symm).symm
  obtain ⟨label,hinj,hx₀,hy₀,hxo,hyo,hstart⟩ := W.label_vertices x y
  obtain ⟨hi,hj,_⟩ := Sum.elim_injective.mp W.injIn
  obtain ⟨r,X,hX₀,hXi,hX⟩ := schedule W.xIn W.xOut x hi W.ltX
  obtain ⟨c,Y,hY₀,hYi,hY⟩ := schedule W.yIn W.yOut y hj W.ltY
  let g : Program a b m := ⟨r,c⟩
  have hrow (t : Fin (m+1)) (j : Fin (a+1)) :
      label (g.live t (j.castAdd (b+1))) = X t j := by
    induction t using Fin.induction with
    | zero =>
      rw [live_zero]
      exact (hx₀ j).trans (hX₀ j).symm
    | succ i ih =>
      rw [hX]
      by_cases h : j = r i
      · subst j
        rw [Function.update_self]
        change label (g.live i.succ (g.xSlot i)) = _
        rw [live_outX,hxo]
      have hne : j.castAdd (b+1) ≠ g.xSlot i := by
        intro e
        have he := congrArg Fin.val e
        exact h (Fin.ext he)
      rw [Function.update_of_ne h, ← g.live_next i _ hne (slot_ne j (c i)), ih]
  have hcol (t : Fin (m+1)) (j : Fin (b+1)) :
      label (g.live t (j.natAdd (a+1))) = Y t j := by
    induction t using Fin.induction with
    | zero =>
      rw [live_zero]
      exact (hy₀ j).trans (hY₀ j).symm
    | succ i ih =>
      rw [hY]
      by_cases h : j = c i
      · subst j
        rw [Function.update_self]
        change label (g.live i.succ (g.ySlot i)) = _
        rw [live_outY,hyo]
      have hne : j.natAdd (a+1) ≠ g.ySlot i := by
        intro e
        have he := congrArg Fin.val e
        change a+1+j.val = a+1+(c i).val at he
        exact h (Fin.ext (Nat.add_left_cancel he))
      rw [Function.update_of_ne h, ← g.live_next i _ (slot_ne (r i) j).symm hne, ih]
  exact ⟨g,label,hinj,fun i => (hrow i.castSucc (r i)).trans (hXi i),
    fun i => (hcol i.castSucc (c i)).trans (hYi i),hxo,hyo,hstart⟩

theorem exists_program (W : Wiring m V) (hx : W.freshX.Nonempty) (hy : W.freshY.Nonempty) :
    ∃ a b : ℕ, a+1 = W.freshX.card ∧ b+1 = W.freshY.card ∧
      ∃ (g : Program a b m) (label : Vertex a b m → V), Function.Injective label ∧
        (∀ i, label (g.inX i) = W.xIn i) ∧ (∀ i, label (g.inY i) = W.yIn i) ∧
        (∀ i, label (outX i) = W.xOut i) ∧ (∀ i, label (outY i) = W.yOut i) ∧
        ∀ j, label (start j) ∈ W.freshX ∪ W.freshY := by
  have ha := Nat.sub_add_cancel (Finset.card_pos.mpr hx)
  have hb := Nat.sub_add_cancel (Finset.card_pos.mpr hy)
  exact ⟨_,_,ha,hb,W.program_of_card ha hb⟩

/-- The first gate requires one fresh input of each type. -/
theorem fresh_nonempty (W : Wiring m V) (hm : 0 < m) :
    W.freshX.Nonempty ∧ W.freshY.Nonempty := by
  let i : Fin m := ⟨0,hm⟩
  constructor
  · refine ⟨W.xIn i,mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),?_⟩⟩
    intro h
    obtain ⟨j,_,he⟩ := mem_image.mp h
    exact Nat.not_lt_zero j.val (W.ltX j i he)
  · refine ⟨W.yIn i,mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_univ _),?_⟩⟩
    intro h
    obtain ⟨j,_,he⟩ := mem_image.mp h
    exact Nat.not_lt_zero j.val (W.ltY j i he)

end Wiring

end ER
