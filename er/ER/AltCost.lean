import ER.AltWiring

/-!
# Summing the alternating-grid exponents

The two slots of a gate give separate path-position pairs. Parity
makes this map injective, and the partner lemma covers every interior
path. The padded exterior paths contribute zero, so the sum of the slot
exponents equals the negative of the path cost.
-/

namespace ER.Alternating.Grid

open Finset

variable {K L s a b m : ℕ} [NeZero s]

def slotLoss (r : ℕ → ℕ) (w : Raw s → ℤ) (p : Index s) (i : ℕ) : ℤ :=
  min (((r i : ℤ) - 1) * w (p,i+1)) (w (p,i) - w (p,i+1))

def Layout.loss (D : Layout K L s a b m) (r : ℕ → ℕ) (w : Raw s → ℤ) : ℤ :=
  ∑ i : Fin m,
    (slotLoss r w (left K (D.e i).val) (D.e i).val.1.2 +
     slotLoss r w (right K (D.e i).val) (D.e i).val.1.2)

private def slotKey (x : Gate K L s × Bool) : Raw s :=
  (if x.2 then left K x.1.val else right K x.1.val, x.1.val.1.2)

private theorem slotKey_injective :
    Function.Injective (slotKey (K := K) (L := L) (s := s)) := by
  rintro ⟨g,t⟩ ⟨h,u⟩ he
  have hg := (mem_gates.mp g.property).2.2
  have hh := (mem_gates.mp h.property).2.2
  have hi : g.val.1.2 = h.val.1.2 := congrArg (fun x : Raw s => x.2) he
  have hj := congrArg (fun x : Raw s => x.1.1.1) he
  have hz := congrArg (fun x : Raw s => x.1.2) he
  cases t <;> cases u <;> simp only [slotKey, Bool.false_eq_true, ↓reduceIte,
    left, right] at hj hz
  · rw [hi] at hz
    exact Prod.ext (Subtype.ext (Prod.ext (Prod.ext (Nat.succ.inj hj) hi) (add_right_cancel hz))) rfl
  · omega
  · omega
  · exact Prod.ext (Subtype.ext (Prod.ext (Prod.ext hj hi) hz)) rfl

private def slotSet (K L s : ℕ) [NeZero s] : Finset (Raw s) :=
  (univ : Finset (Gate K L s × Bool)).image slotKey

private theorem slotSet_subset :
    slotSet K L s ⊆ ((univ : Finset (Track K L s)).image label) ×ˢ range L := by
  intro x hx
  obtain ⟨⟨g,t⟩,_,rfl⟩ := mem_image.mp hx
  obtain ⟨p,q,hf,hp,hq⟩ := gate_forward g.property
  refine mem_product.mpr ⟨mem_image.mpr ?_,mem_range.mpr hf.1⟩
  cases t
  · exact ⟨q,mem_univ _,hq.symm⟩
  · exact ⟨p,mem_univ _,hp.symm⟩

private theorem interior_mem (p : Track K L s)
    (hp : 0 < p.1.val) (hp' : p.1.val < K) (ht : p.2.2.val = 0)
    {i : ℕ} (hi : i < L) : (label p,i) ∈ slotSet K L s := by
  obtain ⟨q,hm⟩ := (partner hi p hp hp' ht).exists
  apply mem_image.mpr
  rcases hm with h | h
  · obtain ⟨g,hg,hgi,hgp,_⟩ := forward_gate h
    exact ⟨(⟨g,hg⟩,true),mem_univ _,Prod.ext hgp hgi⟩
  · obtain ⟨g,hg,hgi,_,hgp⟩ := forward_gate h
    exact ⟨(⟨g,hg⟩,false),mem_univ _,Prod.ext hgp hgi⟩

variable (D : Layout K L s a b m) {r : ℕ → ℕ} {w : Raw s → ℤ}
  (hs : L < s)
  (hr : ∀ i < L, 2 ≤ r i)
  (hpad : ∀ p i, w (p,i) ≠ 0 →
    0 < p.1.1 ∧ p.1.1 < K ∧ p.1.2 = 0 ∧ 0 < i ∧ i < L)
  (hgate : ∀ g : Gate K L s, let i := g.val.1.2
    NoUniquePole (w (left K g.val,i)) ((r i:ℤ) * w (left K g.val,i+1))
      (w (right K g.val,i)) ((r i:ℤ) * w (right K g.val,i+1)))

private theorem Layout.loss_slots :
    D.loss r w = ∑ x ∈ slotSet K L s, slotLoss r w x.1 x.2 := by
  rw [slotSet, sum_image slotKey_injective.injOn, Fintype.sum_prod_type, ← D.e.sum_comp]
  simp only [Fintype.sum_bool, slotKey, Bool.false_eq_true, ↓reduceIte, loss]

include hpad in
theorem Layout.loss_tracks :
    D.loss r w = ∑ p : Track K L s, ∑ i ∈ range L, slotLoss r w (label p) i := by
  rw [D.loss_slots]
  have he : ∀ x ∈ ((univ : Finset (Track K L s)).image label) ×ˢ range L,
      x ∉ slotSet K L s → slotLoss r w x.1 x.2 = 0 := by
    rintro ⟨p,i⟩ hm hn
    obtain ⟨hp,hi⟩ := mem_product.mp hm
    obtain ⟨t,_,rfl⟩ := mem_image.mp hp
    have hz (j : ℕ) : w (label t,j) = 0 := by
      by_contra hw
      obtain ⟨h₁,h₂,h₃,_⟩ := hpad _ _ hw
      exact hn (interior_mem t h₁ h₂ h₃ (mem_range.mp hi))
    simp [slotLoss, hz]
  rw [sum_subset slotSet_subset he, sum_product, sum_image label_injective.injOn]

include hpad in
omit [NeZero s] in
private theorem track_of_nonzero {p : Index s} {i : ℕ} (hw : w (p,i) ≠ 0) :
    ∃ q : Track K L s, label q = p ∧ i ≤ L := by
  obtain ⟨_,hk,ht,_,hi⟩ := hpad _ _ hw
  exact ⟨(⟨p.1.1,by omega⟩,p.2,⟨p.1.2,by omega⟩),rfl,hi.le⟩

include hs hr hpad hgate

theorem track_system : System L (fun i => (r i:ℤ))
    (fun p : Track K L s => fun i => w (label p,i)) Meet := by
  apply system hs
  · intro i hi
    exact_mod_cast hr i hi
  · intro p
    by_contra hn
    exact (Nat.lt_irrefl 0) (hpad _ _ hn).2.2.2.1
  · intro p
    by_contra hn
    exact (Nat.lt_irrefl L) (hpad _ _ hn).2.2.2.2
  · intro p hp i
    by_contra hn
    obtain ⟨h₁,h₂,h₃,_⟩ := hpad _ _ hn
    simp only [label] at h₁ h₂ h₃
    omega
  · intro i p q hf
    obtain ⟨g,hg,hgi,hgp,hgq⟩ := forward_gate hf
    have hn := hgate ⟨g,hg⟩
    dsimp only at hn
    rw [hgi,hgp,hgq] at hn
    exact hn

theorem Layout.loss_eq :
    D.loss r w = -cost L (fun i => (r i:ℤ))
      (fun p : Track K L s => fun i => w (label p,i)) := by
  rw [D.loss_tracks hpad]
  exact total_exponent (track_system hs hr hpad hgate)

theorem Layout.loss_lt (hp : ∃ p i, 0 < w (p,i)) : D.loss r w < -2 := by
  obtain ⟨p,i,hp⟩ := hp
  obtain ⟨q,hq,hi⟩ := track_of_nonzero hpad hp.ne'
  rw [D.loss_eq hs hr hpad hgate]
  have := cost_of_pole (track_system hs hr hpad hgate) ⟨q,i,hi,by rw [hq]; exact hp⟩
  omega

theorem Layout.loss_le (hn : ∃ p i, w (p,i) ≠ 0) : D.loss r w ≤ -2 := by
  obtain ⟨p,i,hn⟩ := hn
  obtain ⟨q,hq,hi⟩ := track_of_nonzero hpad hn
  rcases lt_or_gt_of_ne hn with hn | hn
  · rw [D.loss_eq hs hr hpad hgate]
    have := cost_of_negative (track_system hs hr hpad hgate) ⟨q,i,hi,by rw [hq]; exact hn⟩
    omega
  · exact (D.loss_lt hs hr hpad hgate ⟨p,i,hn⟩).le

end ER.Alternating.Grid
