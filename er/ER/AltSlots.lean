import ER.Alternating

/-!
# Slots and vertices in an alternating grid

Each gate uses two distinct slots. Interior paths use every position,
whereas an exterior tag names a single slot. Adding the right endpoints
of all slots therefore contributes exactly one extra vertex per path.
-/

namespace ER.Alternating.Grid

open Finset

variable {K L s : ℕ} [NeZero s] {p g : Index s} {i : ℕ}

/-- The path and the initial position of each slot used in a gate. -/
def edges (K L s : ℕ) [NeZero s] : Finset (Index s × ℕ) :=
  (gates K L s).image (fun g => (left K g, g.1.2)) ∪
  (gates K L s).image (fun g => (right K g, g.1.2))

theorem mem_edges_left (hg : g ∈ gates K L s) : (left K g,g.1.2) ∈ edges K L s :=
  mem_union_left _ (mem_image.mpr ⟨g,hg,rfl⟩)

theorem mem_edges_right (hg : g ∈ gates K L s) : (right K g,g.1.2) ∈ edges K L s :=
  mem_union_right _ (mem_image.mpr ⟨g,hg,rfl⟩)

omit [NeZero s] in
private theorem left_slot_injective (K : ℕ) :
    Function.Injective (fun g : Index s => (left K g,g.1.2)) := by
  intro g h he
  have hj := congrArg (fun z : Index s × ℕ => z.1.1.1) he
  have hi := congrArg (fun z : Index s × ℕ => z.2) he
  have hz := congrArg (fun z : Index s × ℕ => z.1.2) he
  exact Prod.ext (Prod.ext hj hi) hz

omit [NeZero s] in
private theorem right_slot_injective (K : ℕ) :
    Function.Injective (fun g : Index s => (right K g,g.1.2)) := by
  intro g h he
  have he' : right K g = right K h := congrArg Prod.fst he
  have hi : g.1.2 = h.1.2 := congrArg (fun z : Index s × ℕ => z.2) he
  have hj := congrArg (fun z : Index s => z.1.1) he'
  have hz := congrArg Prod.snd he'
  dsimp only [right] at hj hz
  rw [hi] at hz
  exact Prod.ext (Prod.ext (Nat.add_right_cancel hj) hi) (add_right_cancel hz)

/-- A slot cannot appear on opposite sides of two gates. The corresponding
interfaces would be consecutive with equal parity. -/
theorem edges_card (K L s : ℕ) [NeZero s] :
    (edges K L s).card = 2 * (gates K L s).card := by
  unfold edges
  rw [card_union_of_disjoint, card_image_of_injective _ (left_slot_injective K),
    card_image_of_injective _ (right_slot_injective K), two_mul]
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hv
  obtain ⟨h,hh,he⟩ := mem_image.mp hw
  have hi : h.1.2 = g.1.2 := congrArg (fun z : Index s × ℕ => z.2) he
  have hj : h.1.1 + 1 = g.1.1 := congrArg (fun z : Index s × ℕ => z.1.1.1) he
  have h₁ := (mem_gates.mp hg).2.2
  have h₂ := (mem_gates.mp hh).2.2
  omega

theorem mem_paths_iff_edge : p ∈ paths K L s ↔ ∃ i, (p,i) ∈ edges K L s := by
  constructor
  · intro hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp h
      exact ⟨_,mem_edges_left hg⟩
    · obtain ⟨g,hg,rfl⟩ := mem_image.mp h
      exact ⟨_,mem_edges_right hg⟩
  · rintro ⟨i,hi⟩
    rcases mem_union.mp hi with h | h
    · obtain ⟨g,hg,he⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image.mpr ⟨g,hg,congrArg Prod.fst he⟩)
    · obtain ⟨g,hg,he⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image.mpr ⟨g,hg,congrArg Prod.fst he⟩)

theorem edge_data (h : (p,i) ∈ edges K L s) :
    p.1.1 ≤ K ∧ i < L ∧ p.1.2 = tag K p.1.1 i := by
  rcases mem_union.mp h with h | h
  · obtain ⟨g,hg,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hj,hi,_⟩ := mem_gates.mp hg
    exact ⟨hj.le,hi,rfl⟩
  · obtain ⟨g,hg,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨hj,hi,_⟩ := mem_gates.mp hg
    exact ⟨hj,hi,rfl⟩

/-- Depending on parity, use the adjacent gate on the left or on the right. -/
theorem interior_edge (ha : 0 < p.1.1) (hb : p.1.1 < K) (ht : p.1.2 = 0) (hi : i < L) :
    (p,i) ∈ edges K L s := by
  rcases p with ⟨⟨j,t⟩,z⟩
  dsimp only at ha hb ht
  by_cases he : j % 2 = (i+1) % 2
  · apply mem_union_left
    refine mem_image.mpr ⟨((j,i),z),mem_gates.mpr ⟨hb,hi,he⟩,?_⟩
    simp [left,tag,ha.ne',hb.ne,ht]
  · apply mem_union_right
    refine mem_image.mpr ⟨((j-1,i),z - ((i+1 : ℕ) : ZMod s)),mem_gates.mpr ?_,?_⟩
    · dsimp only
      omega
    · simp [right,tag,Nat.sub_add_cancel ha,ha.ne',hb.ne,ht]

private def terminalPosition (K L : ℕ) (p : Index s) : ℕ :=
  if p.1.1 = 0 ∨ p.1.1 = K then p.1.2 else L

private theorem edge_before_terminal (h : (p,i) ∈ edges K L s) :
    i < terminalPosition K L p := by
  obtain ⟨_,hi,ht⟩ := edge_data h
  unfold terminalPosition
  split <;> simp_all [tag]

private theorem terminal_of_no_succ (h : (p,i) ∈ edges K L s)
    (hn : (p,i+1) ∉ edges K L s) : i+1 = terminalPosition K L p := by
  obtain ⟨hj,hi,ht⟩ := edge_data h
  unfold terminalPosition
  split
  · next he => exact (ht.trans (ite_eq_left he)).symm
  · next he =>
    have ht' : p.1.2 = 0 := ht.trans (ite_eq_right he)
    by_contra hne
    exact hn (interior_edge (by omega) (by omega) ht' (by omega))

private theorem terminal_of_path (hp : p ∈ paths K L s) :
    ∃ i, (p,i) ∈ edges K L s ∧ i+1 = terminalPosition K L p := by
  obtain ⟨i,h⟩ := mem_paths_iff_edge.mp hp
  obtain ⟨hj,hi,ht⟩ := edge_data h
  unfold terminalPosition
  split
  · next he => exact ⟨i,h,(ht.trans (ite_eq_left he)).symm⟩
  · next he =>
    have ht' : p.1.2 = 0 := ht.trans (ite_eq_right he)
    exact ⟨L-1,interior_edge (by omega) (by omega) ht' (by omega),by omega⟩

/-- The new endpoints are precisely the final vertices, one per path. -/
theorem vertices_card (K L s : ℕ) [NeZero s] :
    (edges K L s ∪ (edges K L s).image (fun u => (u.1,u.2+1))).card =
      (edges K L s).card + (paths K L s).card := by
  let last := fun p : Index s => (p,terminalPosition K L p)
  have hlast : Function.Injective last := fun _ _ h => congrArg Prod.fst h
  have hterminal :
      (edges K L s).image (fun u => (u.1,u.2+1)) \ edges K L s = (paths K L s).image last := by
    ext v
    rw [mem_sdiff]
    constructor
    · rintro ⟨hv,hn⟩
      obtain ⟨⟨p,i⟩,h,rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨p,mem_paths_iff_edge.mpr ⟨i,h⟩,
        Prod.ext rfl (terminal_of_no_succ h hn).symm⟩
    · intro hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      obtain ⟨i,hi,he⟩ := terminal_of_path hp
      exact ⟨mem_image.mpr ⟨(p,i),hi,Prod.ext rfl he⟩,
        fun h => (lt_irrefl _ (edge_before_terminal h))⟩
  rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff, hterminal,
    card_image_of_injective _ hlast]

end ER.Alternating.Grid
