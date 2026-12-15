import ER.AltInternal
import ER.AltSlots
import ER.VertexGT

/-! At the two extreme gate positions one of the two coordinate types is
inactive on both sides. At poles the level equality charges both slots. -/
noncomputable section
namespace Solymosi.DoubleSum
open ER ER.Program ER.Alternating ER.Alternating.Grid Finset

variable {K L s a b m : ℕ} [NeZero s]

def sx (g : Program a b m) (i : Fin m) (t : Bool) := g.newX t i
def sy (g : Program a b m) (i : Fin m) (t : Bool) := g.newY (!t) i

def Crossing (g : Program a b m) (P : Vertex a b m → Prop) (i : Fin m) : Prop :=
  (∃ t, P (sx g i t) ∨ P (sy g i t)) ∧
    ((∀ t, ¬ P (sx g i t)) ∨ (∀ t, ¬ P (sy g i t)))

section Positions
variable (D : Layout K L s a b m)

def index (i : Fin m) := (D.e i).val.1.2
def pos (j : Vertex a b m) := (D.v j).2
def track (i : Fin m) (t : Bool) :=
  if t then left K (D.e i).val else right K (D.e i).val

theorem sx_label (i : Fin m) (t : Bool) :
    D.v (sx D.g i t) = (track D i t, if index D i % 2 = 0 then index D i else index D i + 1) := by
  cases t
  · exact D.xOut i
  · exact D.xIn i

theorem sy_label (i : Fin m) (t : Bool) :
    D.v (sy D.g i t) = (track D i t, if index D i % 2 = 0 then index D i + 1 else index D i) := by
  cases t
  · exact D.yOut i
  · exact D.yIn i

theorem pos_x (i : Fin m) (t : Bool) :
    pos D (sx D.g i t) = if index D i % 2 = 0 then index D i else index D i + 1 :=
  congrArg Prod.snd (sx_label D i t)

theorem pos_y (i : Fin m) (t : Bool) :
    pos D (sy D.g i t) = if index D i % 2 = 0 then index D i + 1 else index D i :=
  congrArg Prod.snd (sy_label D i t)

private theorem incident {j : Vertex a b m} (hn : ∀ u, j ≠ D.g.pin u)
    {d : ℕ} (hd : pos D j = d ∨ pos D j = d + 1) (hl : d < L) :
    ∃ i, index D i = d ∧ ∃ t, sx D.g i t = j ∨ sy D.g i t = j := by
  obtain ⟨h₁,h₂,h₃,_⟩ := D.internal_of_not_pin j hn
  have he : ((D.v j).1,d) ∈ edges K L s := interior_edge h₁ h₂ h₃ hl
  have h : ∃ i t, (track D i t, index D i) = ((D.v j).1,d) := by
    rcases mem_union.mp he with h | h
    · obtain ⟨p,hp,e⟩ := mem_image.mp h
      obtain ⟨i,hi⟩ := D.e.surjective ⟨p,hp⟩
      exact ⟨i,true,by simp only [track,index,hi,↓reduceIte]; exact e⟩
    · obtain ⟨p,hp,e⟩ := mem_image.mp h
      obtain ⟨i,hi⟩ := D.e.surjective ⟨p,hp⟩
      exact ⟨i,false,by simp only [track,index,hi,Bool.false_eq_true,↓reduceIte]; exact e⟩
  obtain ⟨i,t,he⟩ := h
  obtain ⟨ht,hi⟩ := Prod.mk.inj he
  refine ⟨i,hi,t,?_⟩
  refine Or.imp (fun h => D.inj h) (fun h => D.inj h) ?_
  rw [sx_label,sy_label,ht,hi]
  unfold pos at hd
  rcases hd with h | h <;> split_ifs <;> simp [← h]

private theorem extremes {P : Vertex a b m → Prop} (hp : ∀ j, ¬ P (D.g.pin j))
    (hex : ∃ j, P j) :
    ∃ i j, i ≠ j ∧ Crossing D.g P i ∧ Crossing D.g P j := by
  classical
  let S := univ.filter P
  have hS (u) : u ∈ S ↔ P u := by simp [S]
  obtain ⟨u,hu⟩ := hex
  have hn : S.Nonempty := ⟨u,(hS u).mpr hu⟩
  obtain ⟨l,hl,hmin⟩ := exists_min_image S (pos D) hn
  obtain ⟨r,hr,hmax⟩ := exists_max_image S (pos D) hn
  have hlp : ∀ j, l ≠ D.g.pin j := fun j e => hp j (e ▸ (hS l).mp hl)
  have hrp : ∀ j, r ≠ D.g.pin j := fun j e => hp j (e ▸ (hS r).mp hr)
  have h1 : 0 < pos D l ∧ pos D l < L := (D.internal_of_not_pin l hlp).2.2.2
  have h2 : pos D r < L := (D.internal_of_not_pin r hrp).2.2.2.2
  obtain ⟨i,hi,t,ht⟩ := incident D (d := pos D l - 1) hlp (.inr (by omega)) (by omega)
  obtain ⟨j,hj,v,hv⟩ := incident D hrp (.inl rfl) h2
  have hle := hmin r hr
  refine ⟨i,j,fun h => by rw [h] at hi; omega,⟨⟨t,?_⟩,?_⟩,⟨⟨v,?_⟩,?_⟩⟩
  · rcases ht with e|e
    · exact .inl (e.symm ▸ (hS l).mp hl)
    · exact .inr (e.symm ▸ (hS l).mp hl)
  · by_cases he : index D i % 2 = 0
    · left
      intro z hz
      have h := hmin _ ((hS _).mpr hz)
      rw [pos_x D, ite_eq_left he] at h
      omega
    · right
      intro z hz
      have h := hmin _ ((hS _).mpr hz)
      rw [pos_y D, ite_eq_right he] at h
      omega
  · rcases hv with e|e
    · exact .inl (e.symm ▸ (hS r).mp hr)
    · exact .inr (e.symm ▸ (hS r).mp hr)
  · by_cases he : index D j % 2 = 0
    · right
      intro z hz
      have h := hmax _ ((hS _).mpr hz)
      rw [pos_y D, ite_eq_left he] at h
      omega
    · left
      intro z hz
      have h := hmax _ ((hS _).mpr hz)
      rw [pos_x D, ite_eq_right he] at h
      omega

end Positions

variable (g : Program a b m)

def gap (M : Vertex a b m → ℤ) (i : Fin m) (t : Bool) : ℤ :=
  |M (sx g i t) - M (sy g i t)|

def changeSum (M : Vertex a b m → ℤ) : ℤ :=
  ∑ i, (gap g M i true + gap g M i false)

variable {g} (D : Layout K L s a b m) {M : Vertex a b m → ℤ}

private theorem two_crossings {P : Vertex a b m → Prop} {d : ℤ}
    (hp : ∀ j, ¬ P (D.g.pin j)) (hex : ∃ j, P j)
    (h : ∀ i, Crossing D.g P i → d ≤ gap D.g M i true + gap D.g M i false) :
    d + d ≤ changeSum D.g M := by
  obtain ⟨i,j,hn,hi,hj⟩ := extremes D hp hex
  unfold changeSum
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ {i,j})
    (fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)))
  rw [sum_pair hn]
  exact add_le_add (h i hi) (h j hj)

theorem change_nonzero (hp : ∀ j, M (D.g.pin j) = 0)
    (hm : ∀ j, M j ≠ 0 → 2 ≤ |M j|) (hex : ∃ j, M j ≠ 0) :
    4 ≤ changeSum D.g M := by
  refine two_crossings D (d := 2) (fun j => not_not.mpr (hp j)) hex ?_
  rintro i ⟨⟨t,ht⟩,h⟩
  have hs : 2 ≤ gap D.g M i t := by
    unfold gap
    rcases h with h|h
    · have he := not_not.mp (h t)
      rw [he, zero_sub,abs_neg]
      exact hm _ (ht.resolve_left (h t))
    · have he := not_not.mp (h t)
      rw [he, sub_zero]
      exact hm _ (ht.resolve_right (h t))
  have hn (z) : 0 ≤ gap D.g M i z := abs_nonneg _
  cases t
  · exact le_add_of_nonneg_of_le (hn _) hs
  · exact le_add_of_le_of_nonneg hs (hn _)

theorem change_pole (hp : ∀ j, M (D.g.pin j) = 0)
    (hm : ∀ j, M j ≠ 0 → 2 ≤ |M j|) (hex : ∃ j, 0 < M j)
    (hg : ∀ i, Crossing D.g (fun j => 0 < M j) i →
      ∀ t, 0 < M (sx D.g i t) ∨ 0 < M (sy D.g i t)) :
    8 ≤ changeSum D.g M := by
  refine two_crossings D (P := fun j => 0 < M j) (d := 4) (fun j => not_lt.mpr (hp j).le) hex ?_
  intro i hi
  have hs (t) : 2 ≤ gap D.g M i t := by
    unfold gap
    rw [abs_eq_max_neg]
    rcases hg i hi t with h | h
    · have hh := hm _ h.ne'
      rw [abs_of_pos h] at hh
      have hx := (hi.2.resolve_left (fun he => he t h)) t
      omega
    · have hh := hm _ h.ne'
      rw [abs_of_pos h] at hh
      have hx := (hi.2.resolve_right (fun he => he t h)) t
      omega
  exact add_le_add (hs _) (hs _)


/-- Each vertex is counted once in each sweep, after adding the pins,
whose weights vanish. -/
theorem balance (g : Program a b m) (Z : Vertex a b m → ℤ)
    (hz : ∀ j, Z (g.pin j) = 0) (t : Bool) :
    (∑ i, (Z (sx g i t) + Z (sy g i t))) = ∑ j, Z j := by
  have h (j : Fin (width a b)) : Z (g.chronoPerm t (start j)) = 0 := by
    rw [chronoPerm_start]
    split
    · exact hz (.inr j)
    · exact hz (.inl j)
  conv_rhs =>
    rw [← Equiv.sum_comp (g.chronoPerm t) Z, Fintype.sum_sum_type,
      ← (finSumFinEquiv (m := width a b) (n := m)).sum_comp,
      Fintype.sum_sum_type]
  change _ = (∑ i, Z (g.chronoPerm t (outY i))) +
    ((∑ j, Z (g.chronoPerm t (start j))) + ∑ i, Z (g.chronoPerm t (outX i)))
  simp only [h, sum_const_zero, zero_add, chronoPerm_outX, chronoPerm_outY,
    sx,sy,sum_add_distrib]
  exact add_comm _ _

def localWeight (g : Program a b m) (M W : Vertex a b m → ℤ)
    (i : Fin m) (t : Bool) : ℤ :=
  max (M (sx g i t)) (M (sy g i t)) - W (sx g i t) - W (sy g i t)

theorem weight_le (g : Program a b m) (M W Z : Vertex a b m → ℤ)
    (hz : ∀ j, Z (g.pin j) = 0) (h : ∀ j, Z j ≤ M j - 2 * W j) :
    changeSum g M ≤ 2 * ((∑ i, (localWeight g M W i true + localWeight g M W i false))
      - ∑ j, Z j) := by
  have hslot (i t) :
      gap g M i t ≤ 2 * localWeight g M W i t - (Z (sx g i t) + Z (sy g i t)) := by
    have hx := h (sx g i t)
    have hy := h (sy g i t)
    rw [gap, abs_eq_max_neg, localWeight]
    omega
  have hsum (t : Bool) :=
    sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hslot i t)
  have h₁ := hsum true
  have h₂ := hsum false
  rw [sum_sub_distrib, balance g Z hz, ← Finset.mul_sum] at h₁ h₂
  rw [changeSum, sum_add_distrib, sum_add_distrib]
  omega

end Solymosi.DoubleSum
