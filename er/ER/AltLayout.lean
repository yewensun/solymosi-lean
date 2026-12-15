import ER.AltSchedule
import ER.AltSlots

/-!
# The size of the alternating program

All vertices occur among the initial labels and the two outputs of each
gate. On the path side, they are the initial vertices of the slots and
one terminal vertex per path. Cancelling the common slot count gives the
number of initial labels.
-/

open Finset

namespace ER.Wiring

variable {m : ℕ} {V : Type} [DecidableEq V] (W : Wiring m V)

def used : Finset V :=
  (univ.image W.xIn ∪ univ.image W.yIn) ∪ (univ.image W.xOut ∪ univ.image W.yOut)

theorem used_card : W.used.card = W.freshX.card + W.freshY.card + 2*m := by
  let O := univ.image W.xOut ∪ univ.image W.yOut
  have he : W.used = (W.freshX ∪ W.freshY) ∪ O := by
    ext v
    simp only [used, O, freshX, freshY, mem_union, mem_sdiff]
    tauto
  have hd : Disjoint (W.freshX ∪ W.freshY) O := by
    apply Finset.disjoint_left.mpr
    intro v hv ho
    rcases mem_union.mp ho with ho | ho
    · obtain ⟨i,_,hi⟩ := mem_image.mp ho
      exact W.fresh_ne_outX hv i hi.symm
    · obtain ⟨i,_,hi⟩ := mem_image.mp ho
      exact W.fresh_ne_outY hv i hi.symm
  obtain ⟨hx,hy,hxy⟩ := Sum.elim_injective.mp W.injOut
  have hd' : Disjoint (univ.image W.xOut) (univ.image W.yOut) := by
    apply Finset.disjoint_left.mpr
    intro v hv ho
    obtain ⟨i,_,hi⟩ := mem_image.mp hv
    obtain ⟨j,_,hj⟩ := mem_image.mp ho
    exact hxy i j (hi.trans hj.symm)
  rw [he,card_union_of_disjoint hd,card_union_of_disjoint W.disjoint_fresh]
  unfold O
  rw [card_union_of_disjoint hd',card_image_of_injective _ hx,
    card_image_of_injective _ hy,card_univ,Fintype.card_fin,two_mul]

end ER.Wiring

namespace ER.Alternating.Grid

variable {K L s m : ℕ} [NeZero s]
variable (e : Fin m ≃ Gate K L s) (h : Monotone (fun i => (e i).val.1.1))

private theorem image_enum (f : Index s → Raw s) :
    univ.image (fun i => f (e i).val) = (gates K L s).image f := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,_,hi⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_,(e i).property,hi⟩
  · intro hv
    obtain ⟨g,hg,he⟩ := mem_image.mp hv
    obtain ⟨i,hi⟩ := e.surjective ⟨g,hg⟩
    exact mem_image.mpr ⟨i,mem_univ _,by rw [hi]; exact he⟩

private theorem pair_images (f g : Index s → Raw s) (v : Raw s) :
    v ∈ (gates K L s).image f ∪ (gates K L s).image g ↔
      ∃ i ∈ gates K L s, f i = v ∨ g i = v := by
  simp only [mem_union, mem_image]
  grind

theorem wiring_used :
    (wiring e h).used = edges K L s ∪ (edges K L s).image (fun u => (u.1,u.2+1)) := by
  change (univ.image (fun i => xIn K (e i).val) ∪ univ.image (fun i => yIn K (e i).val)) ∪
      (univ.image (fun i => xOut K (e i).val) ∪ univ.image (fun i => yOut K (e i).val)) = _
  rw [image_enum e (xIn K),image_enum e (yIn K),image_enum e (xOut K),image_enum e (yOut K)]
  unfold edges
  rw [image_union,image_image,image_image]
  symm
  rw [union_union_union_comm]
  congr 1
  · ext v
    rw [pair_images, pair_images]
    apply exists_congr
    intro i
    simp only [Function.comp_apply,xIn,yIn]
    split <;> simp [or_comm]
  · ext v
    rw [pair_images, pair_images]
    apply exists_congr
    intro i
    simp only [Function.comp_apply,xOut,yOut]
    split <;> simp [or_comm]

theorem wiring_fresh_card :
    (wiring e h).freshX.card + (wiring e h).freshY.card = (paths K L s).card := by
  have hu := (wiring e h).used_card
  have hm : m = (gates K L s).card := by
    simpa using Fintype.card_congr e
  rw [wiring_used, vertices_card, edges_card] at hu
  omega

/-- The width counts all paths, including the singleton exterior paths. -/
theorem exists_layout (hK : 2 ≤ K) (hL : 2 ≤ L) (hm : (gates K L s).card = m) :
    ∃ a b, Program.width a b = (paths K L s).card ∧ Nonempty (Layout K L s a b m) := by
  obtain ⟨e,h⟩ := ordered_gates hm
  let W := wiring e h
  have hpos : 0 < m := by
    rw [← hm]
    apply Finset.card_pos.mpr
    exact ⟨((0,1),0), mem_gates.mpr ⟨by dsimp; omega,by dsimp; omega,by simp⟩⟩
  obtain ⟨hx,hy⟩ := W.fresh_nonempty hpos
  obtain ⟨a,b,ha,hb,g,v,hv,hxi,hyi,hxo,hyo,hs⟩ := W.exists_program hx hy
  refine ⟨a,b,?_,⟨⟨e,g,v,hv,hxi,hyi,hxo,hyo,?_⟩⟩⟩
  · rw [Program.width,ha,hb]
    exact wiring_fresh_card e h
  · intro j
    refine ⟨?_,fun i => ⟨W.fresh_ne_outX (hs j) i,W.fresh_ne_outY (hs j) i⟩⟩
    rcases mem_union.mp (hs j) with h | h
    · obtain ⟨i,_,hi⟩ := mem_image.mp (mem_sdiff.mp h).1
      exact ⟨i,.inl hi.symm⟩
    · obtain ⟨i,_,hi⟩ := mem_image.mp (mem_sdiff.mp h).1
      exact ⟨i,.inr hi.symm⟩

end ER.Alternating.Grid
