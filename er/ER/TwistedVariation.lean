import ER.TwistedWeights

/-!
# Pole and mark transitions on shifted rectangular paths

Each nonconstant integral path, pinned to zero at both ends, contributes
at least two to the variation. If a transition from zero to a nonzero
weight or vice versa forces the other slot at the same gate to be active,
then the first and last such transitions on a single path force two
different partners. The total contribution is then at least six.
-/

namespace ER.Twisted

open Program Finset

/-- Exactly one endpoint of the slot has zero weight. -/
def Transition (x y : ℤ) : Prop := (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y = 0)

theorem Transition.symm {x y : ℤ} (h : Transition x y) : Transition y x :=
  h.elim (fun h => .inr h.symm) (fun h => .inl h.symm)

theorem Transition.active {x y : ℤ} (h : Transition x y) : x ≠ 0 ∨ y ≠ 0 :=
  h.elim (fun h => .inr h.2) (fun h => .inl h.1)

def pathVariation (n : ℕ) (w : ℕ → ℤ) := ∑ t ∈ range n, |w t - w (t+1)|

theorem pathVariation_nonneg (n : ℕ) (w : ℕ → ℤ) : 0 ≤ pathVariation n w :=
  sum_nonneg (fun _ _ => abs_nonneg _)

theorem endpoints_le_pathVariation (n : ℕ) (w : ℕ → ℤ) :
    |w 0 - w n| ≤ pathVariation n w := by
  rw [← sum_range_sub' w n]
  exact abs_sum_le_sum_abs _ _

theorem pathVariation_lower {n t : ℕ} {w : ℕ → ℤ} (h₀ : w 0 = 0) (hn : w n = 0)
    (ht : t ≤ n) : 2 * |w t| ≤ pathVariation n w := by
  have hl := endpoints_le_pathVariation t w
  have hr := endpoints_le_pathVariation (n-t) (fun i => w (t+i))
  simp only [h₀, zero_sub, abs_neg] at hl
  simp only [Nat.add_zero, Nat.add_sub_of_le ht, hn, sub_zero, pathVariation, ← Nat.add_assoc] at hr
  have hsum : pathVariation n w = pathVariation t w +
      ∑ i ∈ range (n-t), |w (t+i) - w (t+i+1)| := by
    simpa only [pathVariation, Nat.add_sub_of_le ht] using
      (sum_range_add (fun i => |w i - w (i+1)|) t (n-t))
  omega

/-- Choose the transition before the first nonzero and the transition
after the last nonzero. No connectedness of the support is needed. -/
theorem two_transitions {n : ℕ} {w : ℕ → ℤ} (h₀ : w 0 = 0) (hn : w n = 0)
    (hw : ∃ t ≤ n, w t ≠ 0) :
    ∃ i j, i < j ∧ j < n ∧ Transition (w i) (w (i+1)) ∧ Transition (w j) (w (j+1)) := by
  let S := (range (n+1)).filter (fun t => w t ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨t, ht, hw⟩ := hw
    exact ⟨t, mem_filter.mpr ⟨mem_range.mpr (by omega), hw⟩⟩
  let l := S.min' hs
  let r := S.max' hs
  have hl : w l ≠ 0 := (mem_filter.mp (min'_mem S hs)).2
  have hr : w r ≠ 0 := (mem_filter.mp (max'_mem S hs)).2
  have hle : l ≤ r := min'_le S r (max'_mem S hs)
  have hrn : r < n := by
    have hb : r < n+1 := mem_range.mp (mem_filter.mp (max'_mem S hs)).1
    exact lt_of_le_of_ne (by omega) (fun h => hr (h ▸ hn))
  have hzl : l ≠ 0 := by intro he; rw [he, h₀] at hl; exact hl rfl
  refine ⟨l-1, r, by omega, hrn, .inl ⟨?_, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ l)]⟩,
    .inr ⟨hr, ?_⟩⟩
  · by_contra he
    have : l ≤ l-1 := min'_le S _ (mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩)
    omega
  · by_contra he
    have : r+1 ≤ r := le_max' S _ (mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩)
    omega

namespace Layout

variable {a b m u v s : ℕ} [NeZero s] (L : Layout a b m u v s)

def variation (w : Vertex a b m → ℤ) : ℤ :=
  ∑ i : Fin m, (|w (L.program.inX i) - w (L.program.inY i)| +
    |w (outX i) - w (outY i)|)

def Active (w : Vertex a b m → ℤ) (p : Track u v s) : Prop :=
  ∃ t ≤ u+v-1, L.trackWeight w p t ≠ 0

/-- In the pole application a unique polar endpoint gives a polar level,
so some endpoint of the opposite slot is polar too. -/
def Linked (w : Vertex a b m → ℤ) : Prop :=
  ∀ i : Fin m,
    (Transition (w (L.program.inX i)) (w (L.program.inY i)) →
      w (outX i) ≠ 0 ∨ w (outY i) ≠ 0) ∧
    (Transition (w (outX i)) (w (outY i)) →
      w (L.program.inX i) ≠ 0 ∨ w (L.program.inY i) ≠ 0)

variable {w : Vertex a b m → ℤ} {p q r : Track u v s}

theorem variation_nonneg (w : Vertex a b m → ℤ) : 0 ≤ L.variation w :=
  sum_nonneg (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem variation_eq_sum (h : L.Pinned w) :
    L.variation w = ∑ p, pathVariation (u+v-1) (L.trackWeight w p) :=
  (L.total_variation h).symm

theorem exists_active (h : L.Pinned w) (hw : ∃ x, w x ≠ 0) : ∃ p, L.Active w p := by
  obtain ⟨x, hx⟩ := hw
  obtain ⟨p, t, ht, he⟩ := L.weight_realized h x hx
  exact ⟨p, t, ht, by rwa [he]⟩

theorem active_two (h : L.Pinned w) (hp : L.Active w p) :
    2 ≤ pathVariation (u+v-1) (L.trackWeight w p) := by
  obtain ⟨t, ht, hne⟩ := hp
  have := pathVariation_lower (L.weight_start h p) (L.weight_finish w p) ht
  have ha := abs_pos.mpr hne
  omega

theorem variation_two (h : L.Pinned w) (hw : ∃ x, w x ≠ 0) : 2 ≤ L.variation w := by
  obtain ⟨p, hp⟩ := L.exists_active h hw
  rw [L.variation_eq_sum h]
  exact (L.active_two h hp).trans (single_le_sum (fun _ _ => pathVariation_nonneg _ _)
    (mem_univ p))

theorem variation_four (h : L.Pinned w) (hne : p ≠ q) (hp : L.Active w p)
    (hq : L.Active w q) : 4 ≤ L.variation w := by
  classical
  have hs := sum_le_sum_of_subset_of_nonneg
    (f := fun a => pathVariation (u+v-1) (L.trackWeight w a))
    (subset_univ ({p,q} : Finset (Track u v s))) (fun _ _ _ => pathVariation_nonneg _ _)
  rw [sum_pair hne] at hs
  rw [L.variation_eq_sum h]
  have := L.active_two h hp
  have := L.active_two h hq
  omega

theorem unique_active (h : L.Pinned w) (hsmall : L.variation w < 4)
    (hw : ∃ x, w x ≠ 0) : ∃! p, L.Active w p := by
  obtain ⟨p, hp⟩ := L.exists_active h hw
  exact ⟨p, hp, fun q hq => by_contra fun hne => (not_le_of_gt hsmall)
    (L.variation_four h hne hq hp)⟩

theorem active_input (h : L.Pinned w) (i : Fin u) (j : Fin v) (z : ZMod s)
    (hw : w (L.program.inX (L.time i j z)) ≠ 0 ∨ w (L.program.inY (L.time i j z)) ≠ 0) :
    L.Active w (inTrack i j z) := by
  rcases hw with hx | hy
  · exact ⟨stage i j, (stage_lt i j).le, by rwa [L.weight_inX]⟩
  · exact ⟨stage i j + 1, stage_lt i j, by rwa [L.weight_inY h]⟩

theorem active_output (h : L.Pinned w) (i : Fin u) (j : Fin v) (z : ZMod s)
    (hw : w (outX (L.time i j z)) ≠ 0 ∨ w (outY (L.time i j z)) ≠ 0) :
    L.Active w (outTrack i j z) := by
  rcases hw with hx | hy
  · exact ⟨stage i j + 1, stage_lt i j, by rwa [L.weight_outX h]⟩
  · exact ⟨stage i j, (stage_lt i j).le, by rwa [L.weight_outY]⟩

/-- With fewer than four transitions at most one side of each gate can
carry a nonzero endpoint. -/
theorem idle_slot (h : L.Pinned w) (hsmall : L.variation w < 4) (t : Fin m) :
    (w (L.program.inX t) = 0 ∧ w (L.program.inY t) = 0) ∨
    (w (outX t) = 0 ∧ w (outY t) = 0) := by
  obtain ⟨i, j, z, rfl⟩ := L.time_surjective t
  by_contra hn
  rw [not_or, not_and_or, not_and_or] at hn
  exact (not_le_of_gt hsmall) (L.variation_four h (inTrack_ne_outTrack i j z)
    (L.active_input h i j z hn.1) (L.active_output h i j z hn.2))

theorem active_opposite (h : L.Pinned w) (hl : L.Linked w) {t : ℕ}
    (he : Transition (L.trackWeight w p t) (L.trackWeight w p (t+1))) :
    ∃ q, Meet u v s t p q ∧ L.Active w q := by
  obtain ⟨⟨⟨i,j,z⟩,c⟩, rfl, rfl⟩ := L.active_slot h he.active
  cases c
  · change Transition (L.trackWeight w (inTrack i j z) (stage i j))
      (L.trackWeight w (inTrack i j z) (stage i j + 1)) at he
    rw [L.weight_inX, L.weight_inY h] at he
    exact ⟨outTrack i j z, Or.inl ⟨i,j,z,rfl,rfl,rfl⟩, L.active_output h i j z ((hl _).1 he)⟩
  · change Transition (L.trackWeight w (outTrack i j z) (stage i j))
      (L.trackWeight w (outTrack i j z) (stage i j + 1)) at he
    rw [L.weight_outY, L.weight_outX h] at he
    exact ⟨inTrack i j z, Or.inr ⟨i,j,z,rfl,rfl,rfl⟩, L.active_input h i j z ((hl _).2 he.symm)⟩

/-- On any chosen active track, its first and last transitions meet two
different additional tracks. -/
theorem two_partners (hs : v < s) (h : L.Pinned w) (hl : L.Linked w)
    (hp : L.Active w p) :
    ∃ q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ L.Active w q ∧ L.Active w r := by
  obtain ⟨i, j, hij, _, hi, hj⟩ := two_transitions (L.weight_start h p) (L.weight_finish w p) hp
  obtain ⟨q, hm, hq⟩ := L.active_opposite h hl hi
  obtain ⟨r, hn, hr⟩ := L.active_opposite h hl hj
  have M := matching u hs
  refine ⟨q, r, M.distinct hm, M.distinct hn, ?_, hq, hr⟩
  intro e
  subst r
  exact hij.ne (M.once hm hn)

theorem three_active (hs : v < s) (h : L.Pinned w) (hl : L.Linked w)
    (hw : ∃ x, w x ≠ 0) :
    ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ L.Active w p ∧ L.Active w q ∧ L.Active w r := by
  obtain ⟨p, hp⟩ := L.exists_active h hw
  obtain ⟨q,r,hpq,hpr,hqr,hq,hr⟩ := L.two_partners hs h hl hp
  exact ⟨p,q,r,hpq,hpr,hqr,hp,hq,hr⟩

/-- Retain the full height of one chosen vertex. A fourth-canonical
order at least variation minus four therefore cancels its pole directly. -/
theorem variation_vertex (hs : v < s) (h : L.Pinned w) (hl : L.Linked w)
    (x : Vertex a b m) (hx : w x ≠ 0) : 4 + 2 * |w x| ≤ L.variation w := by
  classical
  obtain ⟨p,t,ht,he⟩ := L.weight_realized h x hx
  have hp : L.Active w p := ⟨t, ht, by rwa [he]⟩
  obtain ⟨q,r,hpq,hpr,hqr,hq,hr⟩ := L.two_partners hs h hl hp
  have hsum := sum_le_sum_of_subset_of_nonneg
    (f := fun a => pathVariation (u+v-1) (L.trackWeight w a))
    (subset_univ ({p,q,r} : Finset (Track u v s))) (fun _ _ _ => pathVariation_nonneg _ _)
  simp [hpq,hpr,hqr] at hsum
  rw [L.variation_eq_sum h]
  have hp' := pathVariation_lower (L.weight_start h p) (L.weight_finish w p) ht
  rw [he] at hp'
  have := L.active_two h hq
  have := L.active_two h hr
  omega

theorem variation_six (hs : v < s) (h : L.Pinned w) (hl : L.Linked w)
    (hw : ∃ x, w x ≠ 0) : 6 ≤ L.variation w := by
  obtain ⟨x, hx⟩ := hw
  have := L.variation_vertex hs h hl x hx
  have := abs_pos.mpr hx
  omega

end Layout
end ER.Twisted
