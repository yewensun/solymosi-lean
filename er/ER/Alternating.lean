import Mathlib

/-!
# Integral pole orders for the alternating degeneration

An edge at position i (zero based) connects vertices i and i+1 on a path.
Exterior singleton paths can be padded out to the common length with zero weights.
The unused edges have zero cost. Matching is required only on active edges.

The local hypothesis records the valuation consequence of
A + U^r = B + V^r, namely that a strictly positive largest pole order
cannot occur exactly once among the four terms. No assumption on the signs of
the vertex weights, or on the hypergraph away from active edges, is needed.
-/

namespace ER.Alternating

open Finset

variable {α : Type*} {L : ℕ}

/-- Every pair consists of different paths, and a pair can occur only once. -/
structure Matching (M : ℕ → α → α → Prop) : Prop where
  symm : ∀ {i a b}, M i a b → M i b a
  distinct : ∀ {i a b}, M i a b → a ≠ b
  once : ∀ {i j a b}, M i a b → M j a b → i = j

/-- The four arguments are the orders of A, U^r, B, V^r in that order. -/
def NoUniquePole (p u q v : ℤ) : Prop :=
  p ≤ max 0 (max u (max q v)) ∧
  u ≤ max 0 (max p (max q v)) ∧
  q ≤ max 0 (max v (max p u)) ∧
  v ≤ max 0 (max q (max p u))

/-- Sum of the positive parts of p - r*u on a single path. -/
def pathCost (L : ℕ) (r w : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range L, max 0 (w i - r i * w (i+1))

/-- The total dyadic loss D. -/
def cost [Fintype α] (L : ℕ) (r : ℕ → ℤ) (w : α → ℕ → ℤ) : ℤ :=
  ∑ a, pathCost L r (w a)

theorem pathCost_nonneg (L : ℕ) (r w : ℕ → ℤ) : 0 ≤ pathCost L r w :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem slot_le_cost (r w : ℕ → ℤ) {i : ℕ} (hi : i < L) :
    w i - r i * w (i+1) ≤ pathCost L r w := by
  unfold pathCost
  exact (le_max_right _ _).trans
    (single_le_sum (f := fun j => max 0 (w j - r j * w (j+1)))
      (fun _ _ => le_max_left _ _) (mem_range.mpr hi))

/-- Conversion from the exponent in the one-slot density bound to D. -/
theorem path_exponent (r w : ℕ → ℤ) (h₀ : w 0 = 0) (hL : w L = 0) :
    (∑ i ∈ range L, min ((r i - 1) * w (i+1)) (w i - w (i+1))) =
      -pathCost L r w := by
  have cancel (k : ℕ) : (∑ i ∈ range k, (w i - w (i+1))) = w 0 - w k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; omega
  have slot (i : ℕ) :
      min ((r i - 1) * w (i+1)) (w i - w (i+1)) =
        (w i - w (i+1)) - max 0 (w i - r i * w (i+1)) := by
    rw [sub_mul, one_mul]
    omega
  simp_rw [slot]
  rw [sum_sub_distrib, cancel, h₀, hL]
  simp [pathCost]

/-- A negative vertex forces cost at least two at its first appearance. -/
theorem pathCost_of_negative (r w : ℕ → ℤ) (hr : ∀ i < L, 2 ≤ r i)
    (h₀ : w 0 = 0) (hn : ∃ i ≤ L, w i < 0) : 2 ≤ pathCost L r w := by
  classical
  let S := (range (L+1)).filter fun i => w i < 0
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hw⟩ := hn
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), hw⟩⟩
  obtain ⟨hi, hw⟩ := mem_filter.mp (min'_mem S hS)
  let i := S.min' hS
  change w i < 0 at hw
  have hiL : i < L+1 := mem_range.mp hi
  have hi0 : i ≠ 0 := by intro he; rw [he, h₀] at hw; omega
  have hp : 0 ≤ w (i-1) := by
    by_contra! h
    have hm : i-1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
    have : i ≤ i-1 := min'_le S _ hm
    omega
  have hs := slot_le_cost (L := L) r w (i := i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hs
  have hh := hr (i-1) (by omega)
  have hm := mul_le_mul_of_nonneg_left (show w i ≤ -1 by omega)
    (show 0 ≤ r (i-1) by omega)
  rw [mul_neg, mul_one] at hm
  omega

/-- A positive vertex forces cost at least one at the last positive vertex. -/
theorem pathCost_of_positive (r w : ℕ → ℤ) (hr : ∀ i < L, 2 ≤ r i)
    (hL : w L = 0) (hp : ∃ i ≤ L, 0 < w i) : 1 ≤ pathCost L r w := by
  classical
  let S := (range (L+1)).filter fun i => 0 < w i
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hw⟩ := hp
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), hw⟩⟩
  obtain ⟨hi, hw⟩ := mem_filter.mp (max'_mem S hS)
  let i := S.max' hS
  change 0 < w i at hw
  have hiL : i < L+1 := mem_range.mp hi
  have hi' : i < L := by
    have : i ≠ L := by intro he; rw [he, hL] at hw; omega
    omega
  have hn : w (i+1) ≤ 0 := by
    by_contra! h
    have hm : i+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩
    have : i+1 ≤ i := le_max' S _ hm
    omega
  have hs := slot_le_cost r w hi'
  have hm := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r i by linarith [hr i hi']) hn
  omega

/-- Assumptions at the transformed gates of a collection of paths. -/
structure System (L : ℕ) (r : ℕ → ℤ) (w : α → ℕ → ℤ)
    (M : ℕ → α → α → Prop) : Prop where
  matching : Matching M
  degree : ∀ i < L, 2 ≤ r i
  start : ∀ a, w a 0 = 0
  finish : ∀ a, w a L = 0
  active : ∀ {i a}, i < L → (0 < w a i ∨ 0 < w a (i+1)) → ∃ b, M i a b
  localOrder : ∀ {i a b}, i < L → M i a b →
    NoUniquePole (w a i) (r i * w a (i+1)) (w b i) (r i * w b (i+1))

variable {r : ℕ → ℤ} {w : α → ℕ → ℤ} {M : ℕ → α → α → Prop}

theorem cost_of_negative [Fintype α] (h : System L r w M)
    (hn : ∃ a i, i ≤ L ∧ w a i < 0) : 2 ≤ cost L r w := by
  obtain ⟨a, i, hi, hn⟩ := hn
  exact (pathCost_of_negative r (w a) h.degree (h.start a) ⟨i, hi, hn⟩).trans
    (single_le_sum (f := fun b => pathCost L r (w b))
      (fun _ _ => pathCost_nonneg ..) (mem_univ a))

/-- At the two ends of the positive time interval, two distinct paths must
have positive weights. The pairs at the two ends cannot be the same. -/
theorem two_meetings (h : System L r w M)
    (hp : ∃ a i, i ≤ L ∧ 0 < w a i) :
    ∃ i j a b c d, i < j ∧ j < L ∧ M i a b ∧ M j c d ∧
      0 < w a (i+1) ∧ 0 < w b (i+1) ∧ 0 < w c j ∧ 0 < w d j := by
  classical
  let S := (range (L+1)).filter fun i => ∃ a, 0 < w a i
  have hS : S.Nonempty := by
    obtain ⟨a, i, hi, hw⟩ := hp
    exact ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), a, hw⟩⟩
  let k := S.min' hS
  let j := S.max' hS
  obtain ⟨_, a, ha⟩ := mem_filter.mp (min'_mem S hS)
  obtain ⟨hj, c, hc⟩ := mem_filter.mp (max'_mem S hS)
  change 0 < w a k at ha
  change 0 < w c j at hc
  have hkj : k ≤ j := min'_le S _ (max'_mem S hS)
  have hk0 : k ≠ 0 := by intro he; rw [he, h.start] at ha; omega
  have hjL : j < L := by
    have : j < L+1 := mem_range.mp hj
    have : j ≠ L := by intro he; rw [he, h.finish] at hc; omega
    omega
  let i := k-1
  have hik : i+1 = k := by unfold i; omega
  have hij : i < j := by omega
  have hiL : i < L := by omega
  have prev (x : α) : w x i ≤ 0 := by
    by_contra! hx
    have hin : i ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), x, hx⟩
    have : k ≤ i := min'_le S _ hin
    omega
  have next (x : α) : w x (j+1) ≤ 0 := by
    by_contra! hx
    have hin : j+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega), x, hx⟩
    have : j+1 ≤ j := le_max' S _ hin
    omega
  rw [← hik] at ha
  obtain ⟨b, hab⟩ := h.active hiL (Or.inr ha)
  obtain ⟨d, hcd⟩ := h.active hjL (Or.inl hc)
  have hb : 0 < w b (i+1) := by
    by_contra! hb
    have hr : 0 < r i := by linarith [h.degree i hiL]
    have hpos := mul_pos hr ha
    have hneg := mul_nonpos_of_nonneg_of_nonpos hr.le hb
    have hu := (h.localOrder hiL hab).2.1
    have hpa := prev a
    have hpb := prev b
    omega
  have hd : 0 < w d j := by
    by_contra! hd
    have hr : 0 ≤ r j := by linarith [h.degree j hjL]
    have hnc := mul_nonpos_of_nonneg_of_nonpos hr (next c)
    have hnd := mul_nonpos_of_nonneg_of_nonpos hr (next d)
    have hu := (h.localOrder hjL hcd).1
    omega
  exact ⟨i, j, a, b, c, d, hij, hjL, hab, hcd, ha, hb, hc, hd⟩

/-- The non-repetition of pairs gives a third distinct path. -/
theorem three_positive_paths (h : System L r w M)
    (hp : ∃ a i, i ≤ L ∧ 0 < w a i) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∃ i ≤ L, 0 < w a i) ∧ (∃ i ≤ L, 0 < w b i) ∧ (∃ i ≤ L, 0 < w c i) := by
  obtain ⟨i, j, a, b, c, d, hij, hjL, hab, hcd, ha, hb, hc, hd⟩ := two_meetings h hp
  have h₁ := h.matching.distinct hab
  have h₂ := h.matching.distinct hcd
  have h₃ : (a ≠ c ∧ b ≠ c) ∨ (a ≠ d ∧ b ≠ d) := by
    by_contra! hn
    have Hc : a = c ∨ b = c := by tauto
    have Hd : a = d ∨ b = d := by tauto
    rcases Hc with rfl | rfl <;> rcases Hd with rfl | rfl
    · exact h₂ rfl
    · exact hij.ne (h.matching.once hab hcd)
    · exact hij.ne (h.matching.once hab (h.matching.symm hcd))
    · exact h₂ rfl
  rcases h₃ with ⟨hac, hbc⟩ | ⟨had, hbd⟩
  · exact ⟨a, b, c, h₁, hac, hbc, ⟨i+1, by omega, ha⟩, ⟨i+1, by omega, hb⟩,
      ⟨j, hjL.le, hc⟩⟩
  · exact ⟨a, b, d, h₁, had, hbd, ⟨i+1, by omega, ha⟩, ⟨i+1, by omega, hb⟩,
      ⟨j, hjL.le, hd⟩⟩

/-- Main pole cost lemma, with no sign assumptions about any other vertex. -/
theorem cost_of_pole [Fintype α] (h : System L r w M)
    (hp : ∃ a i, i ≤ L ∧ 0 < w a i) : 3 ≤ cost L r w := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := three_positive_paths h hp
  have h₁ := pathCost_of_positive r (w a) h.degree (h.finish a) ha
  have h₂ := pathCost_of_positive r (w b) h.degree (h.finish b) hb
  have h₃ := pathCost_of_positive r (w c) h.degree (h.finish c) hc
  have hsum : (∑ x ∈ ({a,b,c} : Finset α), pathCost L r (w x)) ≤ cost L r w :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => pathCost_nonneg ..)
  simp [hab, hac, hbc] at hsum
  omega

end ER.Alternating

namespace ER.Alternating

open Finset

/-- Interchanging the two slots in the local valuation condition. -/
theorem NoUniquePole.symm {p u q v : ℤ} (h : NoUniquePole p u q v) :
    NoUniquePole q v p u :=
  ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩

namespace Grid

/-!
The track label consists of a block, a residue, and an extra index.
Interior paths have index zero. The two exterior blocks use separate singleton
paths tagged by the one-based position. All unused labels and singleton paths
carry identically zero weights. Thus sums over the ambient finite type contain
only the original path costs.
-/

abbrev Track (K L s : ℕ) := Fin (K+1) × ZMod s × Fin (L+1)

variable {K L s : ℕ}

def tag (K j i : ℕ) : ℕ :=
  if j = 0 ∨ j = K then i+1 else 0

theorem tag_le (K j : ℕ) {i : ℕ} (hi : i < L) : tag K j i ≤ L := by
  unfold tag
  split <;> omega

/-- The directed matching across one interface. -/
def Forward (i : ℕ) (a b : Track K L s) : Prop :=
  i < L ∧ b.1.val = a.1.val + 1 ∧ a.1.val % 2 = (i+1) % 2 ∧
  b.2.1 = a.2.1 + ((i+1 : ℕ) : ZMod s) ∧
  a.2.2.val = tag K a.1.val i ∧ b.2.2.val = tag K b.1.val i

def Meet (i : ℕ) (a b : Track K L s) : Prop :=
  Forward i a b ∨ Forward i b a

private theorem forward_once (hs : L < s) {i j : ℕ} {a b : Track K L s}
    (h : Forward i a b) (g : Forward j a b) : i = j := by
  have eq := add_left_cancel (h.2.2.2.1.symm.trans g.2.2.2.1)
  have ev := congrArg ZMod.val eq
  have hi := h.1
  have hj := g.1
  rw [ZMod.val_natCast_of_lt (by omega : i+1 < s),
      ZMod.val_natCast_of_lt (by omega : j+1 < s)] at ev
  omega

private theorem no_reverse {i j : ℕ} {a b : Track K L s}
    (h : Forward i a b) (g : Forward j b a) : False := by
  have h₁ := h.2.1
  have h₂ := g.2.1
  omega

/-- As s is strictly larger than the path length, two different shifts cannot
match the same two paths, including when the pair is read backwards. -/
theorem matching (K : ℕ) (hs : L < s) :
    Matching (Meet (K := K) (L := L) (s := s)) where
  symm := fun h => Or.symm h
  distinct := by
    intro i a b h e
    subst b
    rcases h with h | h <;> exact no_reverse h h
  once := by
    intro i j a b h g
    rcases h with h | h <;> rcases g with g | g
    · exact forward_once hs h g
    · exact (no_reverse h g).elim
    · exact (no_reverse h g).elim
    · exact forward_once hs h g

private theorem track_ext {a b : Track K L s}
    (he : a.1.val = b.1.val) (hz : a.2.1 = b.2.1) (ht : a.2.2.val = b.2.2.val) :
    a = b := Prod.ext (Fin.ext he) (Prod.ext hz (Fin.ext ht))

/-- On one path at one position, the matching partner is unique. -/
theorem partner_unique {i : ℕ} {a b c : Track K L s}
    (h : Meet i a b) (g : Meet i a c) : b = c := by
  rcases h with h | h <;> rcases g with g | g
  · obtain ⟨_, hj, _, hz, _, ht⟩ := h
    obtain ⟨_, gj, _, gz, _, gt⟩ := g
    exact track_ext (hj.trans gj.symm) (hz.trans gz.symm) (by rw [ht, gt, hj, gj])
  · obtain ⟨_, _, hj, _⟩ := h
    obtain ⟨_, gj, gp, _⟩ := g
    omega
  · obtain ⟨_, hj, hp, _⟩ := h
    obtain ⟨_, _, gj, _⟩ := g
    omega
  · obtain ⟨_, hj, _, hz, ht, _⟩ := h
    obtain ⟨_, gj, _, gz, gt, _⟩ := g
    have he : b.1.val = c.1.val := by omega
    exact track_ext he (add_right_cancel (hz.symm.trans gz)) (by rw [ht, gt, he])

/-- An interior track is matched at every position. -/
theorem partner {i : ℕ} (hi : i < L) (a : Track K L s)
    (ha : 0 < a.1.val) (hb : a.1.val < K) (ht : a.2.2.val = 0) :
    ∃! b, Meet i a b := by
  have ha' : a.2.2.val = tag K a.1.val i := by
    simp [tag, ht, ha.ne', hb.ne]
  by_cases h : a.1.val % 2 = (i+1) % 2
  · let j := a.1.val + 1
    let b : Track K L s := (⟨j, by unfold j; omega⟩,
      a.2.1 + ((i+1 : ℕ) : ZMod s), ⟨tag K j i, Nat.lt_succ_of_le (tag_le K j hi)⟩)
    have hM : Meet i a b := Or.inl ⟨hi, rfl, h, rfl, ha', rfl⟩
    exact ⟨b, hM, fun _ h' => partner_unique h' hM⟩
  · let j := a.1.val - 1
    let b : Track K L s := (⟨j, by unfold j; omega⟩,
      a.2.1 - ((i+1 : ℕ) : ZMod s), ⟨tag K j i, Nat.lt_succ_of_le (tag_le K j hi)⟩)
    have hp : j % 2 = (i+1) % 2 := by unfold j; omega
    have hj : a.1.val = j+1 := by unfold j; omega
    have hz : a.2.1 = b.2.1 + ((i+1 : ℕ) : ZMod s) := (sub_add_cancel ..).symm
    have hM : Meet i a b := Or.inr ⟨hi, hj, hp, hz, rfl, ha'⟩
    exact ⟨b, hM, fun _ h' => partner_unique h' hM⟩

/-- The original block construction satisfies all the combinatorial hypotheses.
Here only the forward orientation of a gate needs to be tested. -/
theorem system (hs : L < s) (r : ℕ → ℤ) (w : Track K L s → ℕ → ℤ)
    (hr : ∀ i < L, 2 ≤ r i) (h₀ : ∀ a, w a 0 = 0) (hL : ∀ a, w a L = 0)
    (pad : ∀ a, (a.1.val = 0 ∨ a.1.val = K ∨ a.2.2.val ≠ 0) → ∀ i, w a i = 0)
    (hF : ∀ i a b, Forward i a b →
      NoUniquePole (w a i) (r i * w a (i+1)) (w b i) (r i * w b (i+1))) :
    System L r w Meet where
  matching := matching K hs
  degree := hr
  start := h₀
  finish := hL
  active := by
    intro i a hi hp
    have hn : ¬(a.1.val = 0 ∨ a.1.val = K ∨ a.2.2.val ≠ 0) := by
      intro hz
      rw [pad a hz, pad a hz] at hp
      omega
    exact (partner hi a (by omega) (by omega) (by omega)).exists
  localOrder := by
    intro i a b _ h
    rcases h with hf | hf
    · exact hF i a b hf
    · exact (hF i b a hf).symm

end Grid
end ER.Alternating

namespace ER.Alternating.Grid

open Finset

variable {K L s : ℕ} [NeZero s]

/-- Gate indices are ((interface, zero-based position), residue). -/
abbrev Index (s : ℕ) := (ℕ × ℕ) × ZMod s

def gates (K L s : ℕ) [NeZero s] : Finset (Index s) :=
  ((range K ×ˢ range L) ×ˢ (univ : Finset (ZMod s))).filter
    fun g => g.1.1 % 2 = (g.1.2 + 1) % 2

theorem mem_gates {g : Index s} : g ∈ gates K L s ↔
    g.1.1 < K ∧ g.1.2 < L ∧ g.1.1 % 2 = (g.1.2 + 1) % 2 := by
  simp [gates, and_assoc]

/-- The path labels at either slot. For a path, the second natural number
is the singleton tag, or zero on an interior block. -/
def left (K : ℕ) (g : Index s) : Index s :=
  ((g.1.1, tag K g.1.1 g.1.2), g.2)

def right (K : ℕ) (g : Index s) : Index s :=
  ((g.1.1+1, tag K (g.1.1+1) g.1.2), g.2 + ((g.1.2+1 : ℕ) : ZMod s))

def label (a : Track K L s) : Index s := ((a.1.val, a.2.2.val), a.2.1)

def paths (K L s : ℕ) [NeZero s] : Finset (Index s) :=
  (gates K L s).image (left K) ∪ (gates K L s).image (right K)

omit [NeZero s] in
theorem label_injective : Function.Injective (label (K := K) (L := L) (s := s)) := by
  intro a b he
  exact track_ext (congrArg (fun z : Index s => z.1.1) he)
    (congrArg Prod.snd he) (congrArg (fun z : Index s => z.1.2) he)

/-- Each directed matching has its designated gate. -/
theorem forward_gate {i : ℕ} {a b : Track K L s} (h : Forward i a b) :
    ∃ g ∈ gates K L s, g.1.2 = i ∧ left K g = label a ∧ right K g = label b := by
  obtain ⟨hi, hj, hpar, hz, ha, hb⟩ := h
  refine ⟨((a.1.val, i), a.2.1), mem_gates.mpr ⟨?_, hi, hpar⟩, rfl, ?_, ?_⟩
  · change a.1.val < K
    omega
  · simp [left, label, ha]
  · simp [right, label, hb, hj, hz]

/-- Each counted gate is realized by a directed matching. -/
theorem gate_forward {g : Index s} (hg : g ∈ gates K L s) :
    ∃ a b : Track K L s, Forward g.1.2 a b ∧ left K g = label a ∧ right K g = label b := by
  obtain ⟨hj, hi, hp⟩ := mem_gates.mp hg
  let a : Track K L s := (⟨g.1.1, by omega⟩, g.2,
    ⟨tag K g.1.1 g.1.2, Nat.lt_succ_of_le (tag_le K _ hi)⟩)
  let b : Track K L s := (⟨g.1.1+1, by omega⟩,
    g.2 + ((g.1.2+1 : ℕ) : ZMod s),
    ⟨tag K (g.1.1+1) g.1.2, Nat.lt_succ_of_le (tag_le K _ hi)⟩)
  exact ⟨a, b, ⟨hi, rfl, hp, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Each interface has at least floor(L/2) disjoint batches of s gates. -/
theorem gates_lower (K L s : ℕ) [NeZero s] :
    K * (L / 2) * s ≤ (gates K L s).card := by
  let A := (range K ×ˢ range (L / 2)) ×ˢ (univ : Finset (ZMod s))
  let f : Index s → Index s := fun g =>
    ((g.1.1, 2 * g.1.2 + (g.1.1+1) % 2), g.2)
  have hA : A.card = K * (L / 2) * s := by simp [A, ZMod.card]
  rw [← hA]
  apply card_le_card_of_injOn f
  · intro g hg
    have h : g.1.1 < K ∧ g.1.2 < L/2 := by simpa [A] using hg
    apply mem_gates.mpr
    dsimp [f]
    exact ⟨h.1, by omega, by omega⟩
  · intro g _ g' _ he
    have e₁ := congrArg (fun z : Index s => z.1.1) he
    have e₂ := congrArg (fun z : Index s => z.1.2) he
    have e₃ := congrArg Prod.snd he
    dsimp [f] at e₁ e₂ e₃
    exact Prod.ext (Prod.ext e₁ (by omega)) e₃

/-- At most (K-1)s interior paths and at most Ls singleton paths on each end. -/
theorem paths_upper (K L s : ℕ) [NeZero s] :
    (paths K L s).card ≤ (K-1) * s + 2 * L * s := by
  let A := (Ico 1 K ×ˢ ({0} : Finset ℕ)) ×ˢ (univ : Finset (ZMod s))
  let B := (({0, K} : Finset ℕ) ×ˢ Icc 1 L) ×ˢ (univ : Finset (ZMod s))
  have cover (j i : ℕ) (z : ZMod s) (hj : j ≤ K) (hi : i < L) :
      ((j, tag K j i), z) ∈ A ∪ B := by
    by_cases he : j = 0 ∨ j = K
    · apply mem_union_right
      exact mem_product.mpr ⟨mem_product.mpr ⟨by simpa using he,
        mem_Icc.mpr (by simp [tag, he]; omega)⟩, mem_univ _⟩
    · apply mem_union_left
      exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr (by simp only; omega),
        mem_singleton.mpr (by simp [tag, he])⟩, mem_univ _⟩
  have hsub : paths K L s ⊆ A ∪ B := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨g, hg, rfl⟩ := mem_image.mp h
      obtain ⟨hj, hi, _⟩ := mem_gates.mp hg
      exact cover _ _ _ hj.le hi
    · obtain ⟨g, hg, rfl⟩ := mem_image.mp h
      obtain ⟨hj, hi, _⟩ := mem_gates.mp hg
      exact cover (g.1.1+1) _ _ hj hi
  have hA : A.card = (K-1) * s := by simp [A, ZMod.card]
  have hB : B.card ≤ 2 * L * s := by
    have he : ({0, K} : Finset ℕ).card ≤ 2 := by
      by_cases hk : K = 0
      · simp [hk]
      · simp [Ne.symm hk]
    simpa [B, ZMod.card] using Nat.mul_le_mul_right s (Nat.mul_le_mul_right L he)
  exact (card_le_card hsub).trans ((card_union_le A B).trans (Nat.add_le_add hA.le hB))

/-- A square parameter choice beats any fixed positive loss parameter. -/
theorem counts (d s : ℕ) [NeZero s] (hd : 3 ≤ d) (η : ℝ) (hη : 0 < η)
    (h : 3 < η * d) :
    ((paths (2*d) (2*d) s).card : ℝ) < η * (gates (2*d) (2*d) s).card := by
  have h₁ : (paths (2*d) (2*d) s).card ≤ 3 * (2*d) * s := by
    refine (paths_upper ..).trans ?_
    rw [← Nat.add_mul]
    apply Nat.mul_le_mul_right
    omega
  have h₂ : (2*d) * d * s ≤ (gates (2*d) (2*d) s).card := by
    simpa only [Nat.mul_div_cancel_left _ (show 0 < 2 by omega)] using
      gates_lower (2*d) (2*d) s
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hs' : (0 : ℝ) < s := by exact_mod_cast (NeZero.pos s)
  calc
    _ ≤ 3 * (2*(d : ℝ)) * s := by exact_mod_cast h₁
    _ < (η * d) * (2*(d : ℝ)) * s := by gcongr
    _ = η * ((2*(d : ℝ)) * d * s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast h₂) hη.le

end ER.Alternating.Grid

namespace ER.Alternating.Grid

open Finset Relation

/-- In particular the actual cardinalities, with the singleton paths included,
can be chosen to satisfy the entropy condition at any positive exponent. -/
theorem parameter_choice {η : ℝ} (hη : 0 < η) :
    ∃ d : ℕ, 3 ≤ d ∧
      ((paths (2*d) (2*d) (2*d+1)).card : ℝ) <
        η * (gates (2*d) (2*d) (2*d+1)).card := by
  obtain ⟨d, hd⟩ := exists_nat_gt (max (3 : ℝ) (3 / η))
  have hd' : 3 ≤ d := by
    exact_mod_cast (le_max_left (3 : ℝ) (3 / η)).trans hd.le
  have h : 3 < η * d := by
    rw [mul_comm]
    exact (div_lt_iff₀ hη).mp ((le_max_right ..).trans_lt hd)
  exact ⟨d, hd', counts d _ hd' η hη h⟩

variable {K L s : ℕ} [NeZero s]

/-- Adjacency along the internal variable of a shared path. -/
def Step (K L : ℕ) (g h : Index s) : Prop :=
  g ∈ gates K L s ∧ h ∈ gates K L s ∧ h.1.1 = g.1.1+1 ∧
    (h.1.2+1 = g.1.2 ∨ g.1.2+1 = h.1.2) ∧ right K g = left K h

def Adj (K L : ℕ) (g h : Index s) : Prop := Step K L g h ∨ Step K L h g

private theorem step_mk {g h : Index s} (hg : g ∈ gates K L s) (hh : h ∈ gates K L s)
    (hj : h.1.1 = g.1.1+1) (hi : h.1.2+1 = g.1.2 ∨ g.1.2+1 = h.1.2)
    (hz : h.2 = g.2 + ((g.1.2+1 : ℕ) : ZMod s)) : Step K L g h := by
  refine ⟨hg, hh, hj, hi, ?_⟩
  have h₁ := (mem_gates.mp hh).1
  have he : g.1.1+1 ≠ K := by omega
  simp [right, left, tag, hj, hz, he]

/-- A gate in the first interface can move two positions at a time along
the boundary by passing once through the second interface. -/
theorem reach_side (hK : 2 ≤ K) {i : ℕ} {z : ZMod s}
    (h : ((0, i), z) ∈ gates K L s) :
    ∃ t, ReflTransGen (Adj K L) ((0, i), z) ((0, 1), t) := by
  induction i using Nat.strong_induction_on generalizing z with
  | h i ih =>
    by_cases h₁ : i = 1
    · subst i
      exact ⟨z, .refl⟩
    obtain ⟨_, hi, hp⟩ := mem_gates.mp h
    dsimp at hi hp
    have h₃ : 3 ≤ i := by omega
    let z' := z + ((i+1 : ℕ) : ZMod s)
    let z'' := z' - ((i-2+1 : ℕ) : ZMod s)
    have h' : ((1, i-1), z') ∈ gates K L s := by
      apply mem_gates.mpr
      simp only
      omega
    have h'' : ((0, i-2), z'') ∈ gates K L s := by
      apply mem_gates.mpr
      simp only
      omega
    have e₁ : Adj K L ((0,i), z) ((1,i-1), z') := by
      exact Or.inl (step_mk h h' rfl (Or.inl (Nat.sub_add_cancel (by omega : 1 ≤ i))) rfl)
    have e₂ : Adj K L ((1,i-1), z') ((0,i-2), z'') := by
      exact Or.inr (step_mk h'' h' rfl (Or.inr (by simp only; omega))
        (sub_add_cancel ..).symm)
    obtain ⟨t, ht⟩ := ih (i-2) (by omega) h''
    exact ⟨t, .head e₁ (.head e₂ ht)⟩

/-- Every gate can reach a lift of the first corner of the diamond. -/
theorem reach_corner (hK : 2 ≤ K) (hL : 2 ≤ L) {g : Index s}
    (hg : g ∈ gates K L s) :
    ∃ t, ReflTransGen (Adj K L) g ((0,1), t) := by
  rcases g with ⟨⟨j, i⟩, z⟩
  induction j generalizing i z with
  | zero => exact reach_side hK hg
  | succ j ih =>
    obtain ⟨hj, hi, hp⟩ := mem_gates.mp hg
    dsimp at hj hi hp
    let i' := if i = 0 then 1 else i-1
    let z' := z - ((i'+1 : ℕ) : ZMod s)
    have h' : ((j,i'), z') ∈ gates K L s := by
      apply mem_gates.mpr
      simp only
      unfold i'
      split <;> omega
    have e : Adj K L ((j+1,i), z) ((j,i'), z') := by
      apply Or.inr
      apply step_mk h' hg rfl
      · simp only
        unfold i'
        split <;> omega
      · exact (sub_add_cancel ..).symm
    obtain ⟨t, ht⟩ := ih z' i' h'
    exact ⟨t, .head e ht⟩

/-- Traversing the four corners sends the residue z to z-2. -/
def diamond (z : ZMod s) (n : ℕ) (k : Fin 4) : Index s :=
  let t := z - n • (2 : ZMod s)
  match k with
  | 0 => ((0, 1), t)
  | 1 => ((1, 0), t+2)
  | 2 => ((2, 1), t+3)
  | 3 => ((1, 2), t)

/-- A lifted diamond starting at each residue, before identifying the end. -/
theorem diamond_edges (hK : 3 ≤ K) (hL : 3 ≤ L) (z : ZMod s) (n : ℕ) :
    Adj K L (diamond z n 0) (diamond z n 1) ∧
    Adj K L (diamond z n 1) (diamond z n 2) ∧
    Adj K L (diamond z n 2) (diamond z n 3) ∧
    Adj K L (diamond z n 3) (diamond z (n+1) 0) := by
  have valid (m : ℕ) (k : Fin 4) : diamond z m k ∈ gates K L s := by
    apply mem_gates.mpr
    fin_cases k <;> norm_num [diamond] <;> omega
  refine ⟨Or.inl (step_mk (valid n 0) (valid n 1) rfl (Or.inl rfl) ?_),
    Or.inl (step_mk (valid n 1) (valid n 2) rfl (Or.inr rfl) ?_),
    Or.inr (step_mk (valid n 3) (valid n 2) rfl (Or.inl rfl) ?_),
    Or.inr (step_mk (valid (n+1) 0) (valid n 3) rfl (Or.inr rfl) ?_)⟩ <;>
    norm_num [diamond, succ_nsmul] <;> ring

omit [NeZero s] in
/-- All intermediate vertices of the repeated lift are different up to the
first return of the residue. -/
theorem diamond_injective (z : ZMod s) :
    Function.Injective (fun p : Fin (addOrderOf (2 : ZMod s)) × Fin 4 =>
      diamond z p.1.val p.2) := by
  rintro ⟨m, k⟩ ⟨n, l⟩ he
  change diamond z m.val k = diamond z n.val l at he
  have hkl : k = l := by
    have e := congrArg Prod.fst he
    fin_cases k <;> fin_cases l <;> simp [diamond] at e ⊢
  subst l
  have he' : m.val • (2 : ZMod s) = n.val • (2 : ZMod s) := by
    have e := congrArg Prod.snd he
    fin_cases k <;> simpa [diamond] using e
  have hmn : m = n := Fin.ext (nsmul_injOn_Iio_addOrderOf m.isLt n.isLt he')
  rw [hmn]

/-- A cycle certificate consists of a nonzero number of four-step arcs,
their consecutive edges, the return to the starting vertex and injectivity
before that return. -/
def DiamondCycle (K L : ℕ) (v : Index s) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ f : ℕ → Fin 4 → Index s,
    f 0 0 = v ∧ f n 0 = v ∧
    Function.Injective (fun p : Fin n × Fin 4 => f p.1.val p.2) ∧
    ∀ j < n, Adj K L (f j 0) (f j 1) ∧ Adj K L (f j 1) (f j 2) ∧
      Adj K L (f j 2) (f j 3) ∧ Adj K L (f j 3) (f (j+1) 0)

/-- Every connected component contains a simple cycle. -/
theorem cycle_in_component (hK : 3 ≤ K) (hL : 3 ≤ L) {g : Index s}
    (hg : g ∈ gates K L s) :
    ∃ v, ReflTransGen (Adj K L) g v ∧ DiamondCycle K L v := by
  obtain ⟨z, hz⟩ := reach_corner (by omega) (by omega) hg
  refine ⟨_, hz, addOrderOf (2 : ZMod s), addOrderOf_pos _, diamond z,
    ?_, ?_, diamond_injective z, fun j _ => diamond_edges hK hL z j⟩
  · simp [diamond]
  · simp only [diamond, addOrderOf_nsmul_eq_zero, sub_zero]

end ER.Alternating.Grid

namespace ER.Alternating.Grid

/-!
## An explicit real witness for full differential rank

The sequence of degrees now has values in the natural numbers. At edge i
the power in the equation is r i. On every block of the same parity we take
the same positive coordinates. The first two coordinates of even blocks
are 1,2 and on odd blocks they are 2^(r 0),1. Starting at the next
coordinate, the new powers equal the preceding values with parity exchanged.
-/

noncomputable section

open Finset Relation

def values (r : ℕ → ℕ) : ℕ → ℝ × ℝ
  | 0 => (1, 2 ^ r 0)
  | 1 => (2, 1)
  | i+2 =>
    let p := values r (i+1)
    (p.2 ^ ((r (i+1) : ℝ)⁻¹), p.1 ^ ((r (i+1) : ℝ)⁻¹))

theorem values_pos (r : ℕ → ℕ) (i : ℕ) :
    0 < (values r i).1 ∧ 0 < (values r i).2 := by
  induction i with
  | zero => simp [values]
  | succ i ih =>
    cases i with
    | zero => norm_num [values]
    | succ i =>
      rw [values]
      exact ⟨Real.rpow_pos_of_pos ih.2 _, Real.rpow_pos_of_pos ih.1 _⟩

def point (r : ℕ → ℕ) (j i : ℕ) : ℝ :=
  if j % 2 = 0 then (values r i).1 else (values r i).2

theorem point_pos (r : ℕ → ℕ) (j i : ℕ) : 0 < point r j i := by
  unfold point
  split
  · exact (values_pos r i).1
  · exact (values_pos r i).2

theorem values_equal (r : ℕ → ℕ) (i : ℕ) (hr : 2 ≤ r i) :
    (values r i).1 + (values r (i+1)).1 ^ r i =
    (values r i).2 + (values r (i+1)).2 ^ r i := by
  cases i with
  | zero => simp [values, add_comm]
  | succ i =>
    simp only [values]
    rw [Real.rpow_inv_natCast_pow (values_pos r (i+1)).2.le (by omega),
      Real.rpow_inv_natCast_pow (values_pos r (i+1)).1.le (by omega), add_comm]

/-- These values lie on every transformed gate, even without a parity test. -/
theorem satisfies (r : ℕ → ℕ) (j i : ℕ) (hr : 2 ≤ r i) :
    point r j i + (point r j (i+1)) ^ r i =
    point r (j+1) i + (point r (j+1) (i+1)) ^ r i := by
  have he := values_equal r i hr
  by_cases hj : j % 2 = 0
  · simpa [point, hj, show (j+1)%2 ≠ 0 by omega] using he
  · simpa [point, hj, show (j+1)%2 = 0 by omega] using he.symm

/-- Coefficient of the terminal vertex in the derivative of one slot. -/
def slope (r : ℕ → ℕ) (j i : ℕ) : ℝ :=
  r i * (point r j (i+1)) ^ (r i - 1)

theorem slope_pos (r : ℕ → ℕ) (j i : ℕ) (hr : 2 ≤ r i) : 0 < slope r j i := by
  exact mul_pos (by exact_mod_cast (show 0 < r i by omega)) (pow_pos (point_pos r j _) _)

/-- Products of the two derivatives round a lifted diamond are unequal.
The strict inequality holds for every pair of degrees at least two. -/
theorem slope_gain (r : ℕ → ℕ) (h₀ : 2 ≤ r 0) (h₁ : 2 ≤ r 1) :
    slope r 1 0 * slope r 1 1 < slope r 2 0 * slope r 2 1 := by
  let t := (2 : ℝ) ^ ((r 1 : ℝ)⁻¹)
  have ht : t ^ r 1 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have ht' : 1 < t := by
    apply (one_lt_pow_iff_of_nonneg (show 0 ≤ t by unfold t; positivity)
      (show r 1 ≠ 0 by omega)).mp
    rw [ht]
    norm_num
  have hp : t ^ (r 1 - 1) < (2 : ℝ) ^ (r 0 - 1) := by
    calc
      _ < t ^ r 1 := pow_lt_pow_right₀ ht' (by omega)
      _ = 2 := ht
      _ = (2 : ℝ) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hr₀ : (0 : ℝ) < r 0 := by exact_mod_cast (show 0 < r 0 by omega)
  have hr₁ : (0 : ℝ) < r 1 := by exact_mod_cast (show 0 < r 1 by omega)
  have hh := mul_lt_mul_of_pos_left hp (mul_pos hr₀ hr₁)
  norm_num [slope, point, values]
  unfold t at hh
  convert hh using 1 <;> ring

variable {K L s : ℕ}

/-- For adjacent gates, the earlier position contributes its terminal
derivative and the later position contributes 1. The shared block is the
larger of their two interface numbers. -/
def factor (r : ℕ → ℕ) (g h : Index s) : ℝ :=
  if g.1.2 < h.1.2 then slope r (max g.1.1 h.1.1) g.1.2 else 1

theorem factor_pos {r : ℕ → ℕ} (hr : ∀ i < L, 2 ≤ r i) (g h : Index s)
    (hg : g.1.2 < L) : 0 < factor r g h := by
  unfold factor
  split
  · exact slope_pos r _ _ (hr _ hg)
  · exact one_pos

variable [NeZero s] {r : ℕ → ℕ}

/-- A row dependence must cancel the two coefficients of every shared
internal coordinate. This condition is symmetric in the two rows. -/
def Cancels (K L : ℕ) (r : ℕ → ℕ) (u : Index s → ℝ) : Prop :=
  ∀ g h, Adj K L g h → u g * factor r g h = u h * factor r h g

private theorem diamond_ratio {u : Index s → ℝ} (hK : 3 ≤ K) (hL : 3 ≤ L)
    (hu : Cancels K L r u) (z : ZMod s) :
    u ((0,1), z) * (slope r 2 0 * slope r 2 1) =
      u ((0,1), z-2) * (slope r 1 0 * slope r 1 1) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := diamond_edges hK hL z 0
  have e₁ := hu _ _ h₁
  have e₂ := hu _ _ h₂
  have e₃ := hu _ _ h₃
  have e₄ := hu _ _ h₄
  norm_num [diamond, factor] at e₁ e₂ e₃ e₄
  rw [e₁, ← mul_assoc, mul_right_comm (u _), e₂, mul_right_comm, e₃, e₄]
  ring

/-- The absolute value of a nonzero row multiplier would strictly increase
each time the diamond is traversed. Take a maximum over the finite residues. -/
private theorem corner_zero {u : Index s → ℝ} (hK : 3 ≤ K) (hL : 3 ≤ L)
    (hr : ∀ i < L, 2 ≤ r i) (hu : Cancels K L r u) (t : ZMod s) :
    u ((0,1), t) = 0 := by
  obtain ⟨z, _, hm⟩ := exists_max_image (univ : Finset (ZMod s))
    (fun x => |u ((0,1), x)|) univ_nonempty
  have h₁ := hr 0 (by omega)
  have h₂ := hr 1 (by omega)
  have hp := mul_pos (slope_pos r 1 0 h₁) (slope_pos r 1 1 h₂)
  have hg := slope_gain r h₁ h₂
  have hh := congrArg abs (diamond_ratio hK hL hu z)
  rw [abs_mul, abs_of_pos (hp.trans hg), abs_mul, abs_of_pos hp] at hh
  by_contra ht
  have ht' : 0 < |u ((0,1), z)| := (abs_pos.mpr ht).trans_le (hm t (mem_univ _))
  have hlt := mul_lt_mul_of_pos_left hg ht'
  rw [hh] at hlt
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (hm (z-2) (mem_univ _)) hp.le)) hlt

/-- The vanishing of one multiplier propagates throughout its component. -/
theorem multipliers_zero {u : Index s → ℝ} (hK : 3 ≤ K) (hL : 3 ≤ L)
    (hr : ∀ i < L, 2 ≤ r i) (hu : Cancels K L r u)
    {g : Index s} (hg : g ∈ gates K L s) : u g = 0 := by
  obtain ⟨z, hz⟩ := reach_corner (by omega) (by omega) hg
  have prop {a b : Index s} (hab : ReflTransGen (Adj K L) a b) : u b = 0 → u a = 0 := by
    induction hab with
    | refl => exact id
    | @tail a b _ edge ih =>
      intro hb
      apply ih
      have eq := hu _ _ edge
      have ha : a ∈ gates K L s := edge.elim (fun h => h.1) (fun h => h.2.1)
      have hp := factor_pos hr a b (mem_gates.mp ha).2.1
      rw [hb, zero_mul] at eq
      exact (mul_eq_zero.mp eq).resolve_right hp.ne'
  exact prop hz (corner_zero hK hL hr hu z)

end
end ER.Alternating.Grid

namespace ER.Alternating.Grid

noncomputable section

open Finset

/-- An interior column is a non-endpoint vertex of an interior path. -/
abbrev Column (K L s : ℕ) := {x : Index s × ℕ //
  0 < x.1.1.1 ∧ x.1.1.1 < K ∧ x.1.1.2 = 0 ∧ 0 < x.2 ∧ x.2 < L}

variable {K L s : ℕ}

/-- Partial derivative in coordinate k of the slot at position i in block j. -/
def partialSlot (r : ℕ → ℕ) (j i k : ℕ) : ℝ :=
  if k = i then 1 else if k = i+1 then slope r j i else 0

/-- Actual matrix of the gate differentials in the unpinned coordinates
at the explicit witness. A gate subtracts its right slot from its left. -/
def row (r : ℕ → ℕ) (g : Index s) (x : Column K L s) : ℝ :=
  (if left K g = x.val.1 then partialSlot r g.1.1 g.1.2 x.val.2 else 0) -
  (if right K g = x.val.1 then partialSlot r (g.1.1+1) g.1.2 x.val.2 else 0)

private theorem left_ne_right (K : ℕ) (g : Index s) : left K g ≠ right K g := by
  intro he
  have hh := congrArg (fun z : Index s => z.1.1) he
  simp [left, right] at hh

variable [NeZero s] {r : ℕ → ℕ} {g h : Index s}

private theorem Step.ne (e : Step K L g h) : g ≠ h := by
  intro he
  have eq := e.2.2.1
  rw [he] at eq
  omega

/-- The shared column has position equal to the larger of the two positions. -/
def Step.column (e : Step K L g h) : Column K L s := by
  have hj := e.2.2.1
  have hi := e.2.2.2.1
  have hg := mem_gates.mp e.1
  have hh := mem_gates.mp e.2.1
  refine ⟨(right K g, max g.1.2 h.1.2), ?_⟩
  dsimp [right, tag]
  split <;> omega

theorem Step.row_left (e : Step K L g h) :
    row r g e.column = -factor r g h := by
  have hj := e.2.2.1
  rcases e.2.2.2.1 with hi | hi
  · have hgt : ¬g.1.2 < h.1.2 := by omega
    simp [row, column, left_ne_right, partialSlot, factor, hgt, max_eq_left (le_of_not_gt hgt)]
  · have hlt : g.1.2 < h.1.2 := by omega
    simp [row, column, left_ne_right, partialSlot, factor, hlt, max_eq_right hlt.le,
      hi, hlt.ne', hj]

theorem Step.row_right (e : Step K L g h) :
    row r h e.column = factor r h g := by
  have hj := e.2.2.1
  have hl := e.2.2.2.2
  rcases e.2.2.2.1 with hi | hi
  · have hlt : h.1.2 < g.1.2 := by omega
    simp [row, column, hl, (left_ne_right K h).symm, partialSlot, factor, hlt,
      max_eq_left hlt.le, max_eq_left (show g.1.1 ≤ h.1.1 by omega), hi, hlt.ne']
  · have hgt : ¬h.1.2 < g.1.2 := by omega
    simp [row, column, hl, (left_ne_right K h).symm, partialSlot, factor, hgt,
      max_eq_right (le_of_not_gt hgt)]

/-- The parity condition precludes a third gate on the shared column. -/
theorem Step.row_other (e : Step K L g h) {a : Index s}
    (ha : a ∈ gates K L s) (hag : a ≠ g) (hah : a ≠ h) :
    row r a e.column = 0 := by
  have hg := (mem_gates.mp e.1).2.2
  have hh := (mem_gates.mp e.2.1).2.2
  have hp := (mem_gates.mp ha).2.2
  have hi := e.2.2.2.1
  have hl := e.2.2.2.2
  have hL : left K a = right K g → a.1.2 ≠ h.1.2 := by
    intro he ei
    have e₁ := congrArg (fun z : Index s => z.1.1) (he.trans hl)
    have e₂ := congrArg Prod.snd (he.trans hl)
    exact hah (Prod.ext (Prod.ext e₁ ei) e₂)
  have hR : right K a = right K g → a.1.2 ≠ g.1.2 := by
    intro he ei
    have e₁ := congrArg (fun z : Index s => z.1.1) he
    have e₂ := congrArg Prod.snd he
    dsimp [right] at e₁ e₂
    rw [ei] at e₂
    exact hag (Prod.ext (Prod.ext (Nat.add_right_cancel e₁) ei) (add_right_cancel e₂))
  have hl' (he : left K a = right K g) :
      partialSlot r a.1.1 a.1.2 (max g.1.2 h.1.2) = 0 := by
    have hn := hL he
    have hj := congrArg (fun z : Index s => z.1.1) (he.trans hl)
    dsimp [left] at hj
    unfold partialSlot
    split_ifs <;> first | rfl | omega
  have hr' (he : right K a = right K g) :
      partialSlot r (a.1.1+1) a.1.2 (max g.1.2 h.1.2) = 0 := by
    have hn := hR he
    have hj := congrArg (fun z : Index s => z.1.1) he
    dsimp [right] at hj
    unfold partialSlot
    split_ifs <;> first | rfl | omega
  dsimp [row, column]
  split_ifs with el er er <;> simp_all only [sub_self]

abbrev Gate (K L s : ℕ) [NeZero s] := {g // g ∈ gates K L s}

/-- Extract the two nonzero entries of a shared column in a row dependence. -/
private theorem cancel_column (c : Gate K L s → ℝ)
    (hc : ∑ a, c a • (row r a.val : Column K L s → ℝ) = 0)
    (e : Step K L g h) :
    c ⟨g, e.1⟩ * factor r g h = c ⟨h, e.2.1⟩ * factor r h g := by
  let a : Gate K L s := ⟨g, e.1⟩
  let b : Gate K L s := ⟨h, e.2.1⟩
  have hab : a ≠ b := fun he => e.ne (congrArg Subtype.val he)
  have hh := congrFun hc e.column
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hh
  have ht : (∑ x ∈ ({a,b} : Finset (Gate K L s)), c x * row r x.val e.column) = 0 := by
    refine Eq.trans (sum_subset (subset_univ _) ?_) hh
    intro x _ hx
    simp only [mem_insert, mem_singleton, not_or] at hx
    have hxg : x.val ≠ g := fun he => hx.1 (Subtype.ext he)
    have hxh : x.val ≠ h := fun he => hx.2 (Subtype.ext he)
    rw [e.row_other x.property hxg hxh, mul_zero]
  rw [sum_insert (by simpa using hab), sum_singleton] at ht
  dsimp [a, b] at ht
  rw [e.row_left, e.row_right, mul_neg] at ht
  linarith

/-- Linear independence of all rows of the pinned Jacobian at the real point. -/
theorem row_independent (hK : 3 ≤ K) (hL : 3 ≤ L) (hr : ∀ i < L, 2 ≤ r i) :
    LinearIndependent ℝ (fun g : Gate K L s => (row r g.val : Column K L s → ℝ)) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc x
  let u : Index s → ℝ := fun g => if hg : g ∈ gates K L s then c ⟨g,hg⟩ else 0
  have hu : Cancels K L r u := by
    intro g h e
    rcases e with e | e
    · simpa [u, e.1, e.2.1] using cancel_column c hc e
    · simpa [u, e.1, e.2.1] using (cancel_column c hc e).symm
  simpa [u, x.property] using multipliers_zero hK hL hr hu x.property

end
end ER.Alternating.Grid

namespace ER.Alternating.Grid

noncomputable section

variable {K L s : ℕ}

/-- Perturb exactly one unpinned coordinate, leaving the others fixed. -/
def vary (r : ℕ → ℕ) (p : Index s) (i : ℕ) (x : Column K L s) (t : ℝ) : ℝ :=
  point r p.1.1 i + if p = x.val.1 ∧ x.val.2 = i then t else 0

def slotAlong (r : ℕ → ℕ) (p : Index s) (i : ℕ) (x : Column K L s) (t : ℝ) : ℝ :=
  vary r p i x t + (vary r p (i+1) x t) ^ r i

def gateAlong (r : ℕ → ℕ) (g : Index s) (x : Column K L s) (t : ℝ) : ℝ :=
  slotAlong r (left K g) g.1.2 x t - slotAlong r (right K g) g.1.2 x t

theorem vary_deriv (r : ℕ → ℕ) (p : Index s) (i : ℕ) (x : Column K L s) :
    HasDerivAt (vary r p i x) (if p = x.val.1 ∧ x.val.2 = i then 1 else 0) 0 := by
  unfold vary
  by_cases h : p = x.val.1 ∧ x.val.2 = i
  · simpa [h] using (hasDerivAt_id' (0 : ℝ)).const_add (point r p.1.1 i)
  · simpa [h] using hasDerivAt_const (0 : ℝ) (point r p.1.1 i)

theorem slotAlong_deriv (r : ℕ → ℕ) (p : Index s) (i : ℕ) (x : Column K L s) :
    HasDerivAt (slotAlong r p i x)
      (if p = x.val.1 then partialSlot r p.1.1 i x.val.2 else 0) 0 := by
  have hd := (vary_deriv r p i x).fun_add ((vary_deriv r p (i+1) x).fun_pow (r i))
  have eq :
      (if p = x.val.1 ∧ x.val.2 = i then (1:ℝ) else 0) +
        r i * vary r p (i+1) x 0 ^ (r i - 1) *
        (if p = x.val.1 ∧ x.val.2 = i+1 then 1 else 0) =
      (if p = x.val.1 then partialSlot r p.1.1 i x.val.2 else 0) := by
    by_cases h : p = x.val.1
    · by_cases hi : x.val.2 = i
      · simp [h, hi, partialSlot]
      · by_cases hj : x.val.2 = i+1
        · simp [h, hj, partialSlot, slope, vary]
        · simp [h, hi, hj, partialSlot]
    · simp [h]
  rw [← eq]
  exact hd

theorem gateAlong_deriv (r : ℕ → ℕ) (g : Index s) (x : Column K L s) :
    HasDerivAt (gateAlong r g x) (row r g x) 0 :=
  (slotAlong_deriv r (left K g) g.1.2 x).fun_sub
    (slotAlong_deriv r (right K g) g.1.2 x)

variable [NeZero s] {r : ℕ → ℕ}

/-- A zero of every gate and independence of the actual partial derivative
rows at that same zero, with both endpoints of every path held fixed. -/
theorem pinned_jacobian (hK : 3 ≤ K) (hL : 3 ≤ L) (hr : ∀ i < L, 2 ≤ r i) :
    (∀ g : Gate K L s, ∀ x : Column K L s, gateAlong r g.val x 0 = 0) ∧
    LinearIndependent ℝ (fun g : Gate K L s =>
      fun x : Column K L s => deriv (gateAlong r g.val x) 0) := by
  constructor
  · intro g x
    have hg := (mem_gates.mp g.property).2.1
    have hv (p : Index s) (i : ℕ) : vary r p i x 0 = point r p.1.1 i := by
      unfold vary
      split <;> simp
    simpa [gateAlong, slotAlong, hv, left, right, sub_eq_zero] using
      satisfies r g.val.1.1 g.val.1.2 (hr _ hg)
  · have he (g : Gate K L s) (x : Column K L s) :
        deriv (gateAlong r g.val x) 0 = row r g.val x :=
      (gateAlong_deriv r _ _).deriv
    simp_rw [he]
    exact row_independent hK hL hr

end
end ER.Alternating.Grid

namespace ER.Alternating

/-!
## From a discrete valuation on the equations to pole cost

A finite weight p means that the additive valuation is -p. The valuation of
a sum is allowed to be infinite. In particular, the intermediate common
level of a gate need not have a finite prescribed weight.
-/

variable {R : Type*} [Ring R] {v : AddValuation R (WithTop ℤ)}

private theorem order_bound_one {A U B V : R} {p u q b : ℤ}
    (h : A + U = B + V) (ha : v A = ↑(-p)) (hu : v U = ↑(-u))
    (hb : v B = ↑(-q)) (hv : v V = ↑(-b)) :
    p ≤ max 0 (max u (max q b)) := by
  have hs := v.map_sub (B+V) U
  rw [← h, add_sub_cancel_right, h] at hs
  have hn := (min_le_min (v.map_add B V) (le_refl (v U))).trans hs
  rw [ha, hu, hb, hv, ← WithTop.coe_min, ← WithTop.coe_min, WithTop.coe_le_coe] at hn
  omega

private theorem order_pow {U : R} {u : ℤ} (k : ℕ) (hu : v U = ↑(-u)) :
    v (U^k) = ↑(-(↑k * u)) := by
  rw [v.map_pow, hu, ← WithTop.coe_nsmul, nsmul_eq_mul, mul_neg]

/-- Local condition proved directly from the equation in the valued ring. -/
theorem noUniquePole_of_equation {A U B V : R} {p u q b : ℤ} {k : ℕ}
    (h : A + U^k = B + V^k) (ha : v A = ↑(-p)) (hu : v U = ↑(-u))
    (hb : v B = ↑(-q)) (hv : v V = ↑(-b)) :
    NoUniquePole p (k * u) q (k * b) := by
  have hu' := order_pow k hu
  have hv' := order_pow k hv
  exact ⟨order_bound_one h ha hu' hb hv',
    order_bound_one ((add_comm _ _).trans h) hu' ha hb hv',
    order_bound_one h.symm hb hv' ha hu',
    order_bound_one ((add_comm _ _).trans h.symm) hv' hb ha hu'⟩

namespace Grid

variable {K L s : ℕ}

/-- Input for the geometric application, with an actual additive valuation
and the power equations on the matched paths. Unused slots are padded by units. -/
theorem valued_system (hs : L < s) (r : ℕ → ℕ) (w : Track K L s → ℕ → ℤ)
    (x : Track K L s → ℕ → R)
    (hr : ∀ i < L, 2 ≤ r i) (h₀ : ∀ a, w a 0 = 0) (hL : ∀ a, w a L = 0)
    (pad : ∀ a, (a.1.val = 0 ∨ a.1.val = K ∨ a.2.2.val ≠ 0) → ∀ i, w a i = 0)
    (val : ∀ a i, i ≤ L → v (x a i) = ↑(-(w a i)))
    (eqs : ∀ i a b, Forward i a b →
      x a i + x a (i+1) ^ r i = x b i + x b (i+1) ^ r i) :
    System L (fun i => (r i : ℤ)) w Meet := by
  apply system hs _ _ _ h₀ hL pad
  · intro i a b f
    exact noUniquePole_of_equation (eqs i a b f) (val a _ f.1.le)
      (val a _ f.1) (val b _ f.1.le) (val b _ f.1)
  · intro i hi
    exact_mod_cast hr i hi

end Grid

open Finset

variable {α : Type*} [Fintype α] {L : ℕ} {r : ℕ → ℤ}
  {w : α → ℕ → ℤ} {M : ℕ → α → α → Prop}

/-- The sum of all one-slot operator exponents is exactly -D. -/
theorem total_exponent (h : System L r w M) :
    (∑ a, ∑ i ∈ range L,
      min ((r i - 1) * w a (i+1)) (w a i - w a (i+1))) = -cost L r w := by
  unfold cost
  rw [← sum_neg_distrib]
  exact sum_congr rfl (fun a _ => path_exponent r (w a) (h.start a) (h.finish a))

/-- Consequence for an order d satisfying the transverse slab estimate.
The case of all weights zero uses regularity on the unit chart. -/
theorem order_conclusion (h : System L r w M) (d : ℤ)
    (bound : cost L r w ≤ d + 2)
    (units : (∀ a i, i ≤ L → w a i = 0) → 0 ≤ d) :
    0 ≤ d ∧ ((∃ a i, i ≤ L ∧ 0 < w a i) → 0 < d) := by
  have strict : (∃ a i, i ≤ L ∧ 0 < w a i) → 0 < d := by
    intro hp
    have := cost_of_pole h hp
    omega
  refine ⟨?_, strict⟩
  by_cases hp : ∃ a i, i ≤ L ∧ 0 < w a i
  · exact (strict hp).le
  by_cases hn : ∃ a i, i ≤ L ∧ w a i < 0
  · have := cost_of_negative h hn
    omega
  apply units
  intro a i hi
  exact le_antisymm (not_lt.mp (fun hh => hp ⟨a, i, hi, hh⟩))
    (not_lt.mp (fun hh => hn ⟨a, i, hi, hh⟩))

end ER.Alternating

namespace ER.Alternating.Grid

noncomputable section

variable {K L s : ℕ}

/-- Complex coordinate perturbations at the same real point. -/
def varyC (r : ℕ → ℕ) (p : Index s) (i : ℕ) (x : Column K L s) (t : ℂ) : ℂ :=
  (point r p.1.1 i : ℂ) + if p = x.val.1 ∧ x.val.2 = i then t else 0

def slotAlongC (r : ℕ → ℕ) (p : Index s) (i : ℕ) (x : Column K L s) (t : ℂ) : ℂ :=
  varyC r p i x t + (varyC r p (i+1) x t) ^ r i

def gateAlongC (r : ℕ → ℕ) (g : Index s) (x : Column K L s) (t : ℂ) : ℂ :=
  slotAlongC r (left K g) g.1.2 x t - slotAlongC r (right K g) g.1.2 x t

theorem gateAlongC_real (r : ℕ → ℕ) (g : Index s) (x : Column K L s) (t : ℝ) :
    gateAlongC r g x t = (gateAlong r g x t : ℂ) := by
  have he (p : Index s) (i : ℕ) : varyC r p i x t = (vary r p i x t : ℂ) := by
    unfold varyC vary
    split <;> simp
  simp [gateAlongC, gateAlong, slotAlongC, slotAlong, he]

theorem gateAlongC_deriv (r : ℕ → ℕ) (g : Index s) (x : Column K L s) :
    deriv (gateAlongC r g x) 0 = (row r g x : ℂ) := by
  have hv (p : Index s) (i : ℕ) : Differentiable ℂ (varyC r p i x) := by
    unfold varyC
    by_cases h : p = x.val.1 ∧ x.val.2 = i
    · simp only [h, and_self, ↓reduceIte]
      fun_prop
    · simp only [h, ↓reduceIte]
      fun_prop
  have hs (p : Index s) : Differentiable ℂ (slotAlongC r p g.1.2 x) :=
    (hv p _).add ((hv p _).pow _)
  have hd : Differentiable ℂ (gateAlongC r g x) := (hs _).sub (hs _)
  have hc := (hd ((0:ℝ) : ℂ)).hasDerivAt.comp_ofReal
  simp_rw [gateAlongC_real] at hc
  simpa using hc.unique (gateAlong_deriv r g x).ofReal_comp

variable [NeZero s] {r : ℕ → ℕ}

/-- The pinned differential rank conclusion over the complex numbers. -/
theorem pinned_jacobian_complex (hK : 3 ≤ K) (hL : 3 ≤ L) (hr : ∀ i < L, 2 ≤ r i) :
    (∀ g : Gate K L s, ∀ x : Column K L s, gateAlongC r g.val x 0 = 0) ∧
    LinearIndependent ℂ (fun g : Gate K L s =>
      fun x : Column K L s => deriv (gateAlongC r g.val x) 0) := by
  constructor
  · intro g x
    simpa [(pinned_jacobian hK hL hr).1 g x] using gateAlongC_real r g.val x 0
  · simp_rw [gateAlongC_deriv]
    refine Fintype.linearIndependent_iff.mpr ?_
    intro c hc g
    have h := Fintype.linearIndependent_iff.mp (row_independent (s := s) hK hL hr)
    apply Complex.ext
    · rw [Complex.zero_re]
      apply h (fun a => (c a).re) _ g
      ext x
      simpa [Finset.sum_apply, Complex.re_sum, Complex.mul_re] using
        congrArg Complex.re (congrFun hc x)
    · rw [Complex.zero_im]
      apply h (fun a => (c a).im) _ g
      ext x
      simpa [Finset.sum_apply, Complex.im_sum, Complex.mul_im] using
        congrArg Complex.im (congrFun hc x)

end
end ER.Alternating.Grid
