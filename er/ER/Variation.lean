import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two-root collision grids: integer orders

A slot is a gate together with an input/output bit.  The incoming pair links
left to top, the outgoing pair links bottom to right.  `Routing` encodes the
matching of edges on the crossed sweep and requires distinct path labels at
a gate.  Zero boundary edges may be paired arbitrarily to close the matching.

This file proves the arithmetic of the bicanonical exponents, the variation
lemma, and the order deductions.  The analytic volume bounds and regularity
of the form at a smooth center are explicit hypotheses in `Estimates`.
-/

namespace ER.Variation

abbrev Slot (G : Type*) := G × Bool

/-- Minus the coordinate orders and the two nonnegative root depths.
The signs of the two nonzero slopes may be arbitrary. -/
structure Weights (G : Type*) where
  a : ℤ
  b : ℤ
  r : ℤ
  s : ℤ
  m₁ : ℤ
  m₂ : ℤ
  hr : r ≠ 0
  hs : s ≠ 0
  hm₁ : 0 < m₁
  hm₂ : 0 < m₂
  u : Slot G → ℤ
  v : Slot G → ℤ
  δ₁ : Slot G → ℤ
  δ₂ : Slot G → ℤ
  hδ₁ : ∀ i, 0 ≤ δ₁ i
  hδ₂ : ∀ i, 0 ≤ δ₂ i

namespace Weights

variable {G : Type*} (W : Weights G)

def t (i : Slot G) : ℤ := W.r * W.u i + W.s * W.v i

def M (i : Slot G) : ℤ :=
  W.a * W.u i + W.b * W.v i + (W.m₁ + W.m₂) * max (W.t i) 0

def depth (i : Slot G) : ℤ := W.δ₁ i + W.δ₂ i

def pole (i : Slot G) : ℤ := W.M i - (W.m₁ * W.δ₁ i + W.m₂ * W.δ₂ i)

/-- Compatibility of the two polynomial orders at a gate. -/
def Compatible : Prop := ∀ g : G, W.pole (g, false) = W.pole (g, true)

/-- The exponent from the two shell radii and half of the internal edge
powers, plus the weighted pushforward exponent. -/
def exponent (i : Slot G) : ℤ :=
  (1 + (W.a + W.r - 1)) * W.u i + (1 + (W.b + W.s - 1)) * W.v i +
  ((W.m₁ - 1) + (W.m₂ - 1)) * max (W.t i) 0 - W.M i

theorem exponent_eq (i : Slot G) : W.exponent i = -|W.t i| := by
  calc
    W.exponent i = W.t i - 2 * max (W.t i) 0 := by
      unfold exponent M t
      ring
    _ = _ := by rw [abs_eq_max_neg]; omega

/-- Cancellation of the two Jacobian losses at a root gate in either
Schur direction. The multiplicities need not agree. -/
theorem crossed_exponent (k k' δ δ' : ℤ) (h : k * δ = k' * δ') :
    2 * (k - 1) * δ - 2 * δ' - ((k - 1) * δ + (k' - 1) * δ') =
      -(δ + δ') := by
  calc
    _ = k * δ - k' * δ' - (δ + δ') := by ring
    _ = _ := by rw [h]; omega

def src (i : Slot G) : ℤ := if i.2 then -(W.s * W.v i) else W.r * W.u i

def dst (i : Slot G) : ℤ := if i.2 then W.r * W.u i else -(W.s * W.v i)

def jump (i : Slot G) : ℤ := W.dst i - W.src i

def idle (i : Slot G) : Prop := W.u i = 0 ∧ W.v i = 0

theorem idle_of_zero (i : Slot G) (h₁ : W.src i = 0) (h₂ : W.dst i = 0) :
    W.idle i := by
  unfold idle
  cases i with
  | mk g side =>
    cases side <;> simp [src, dst, W.hr, W.hs] at h₁ h₂ <;> exact ⟨by assumption, by assumption⟩

theorem abs_jump (i : Slot G) : |W.jump i| = |W.t i| := by
  rcases i with ⟨g, b⟩
  cases b <;> simp [jump, src, dst, t, abs_eq_max_neg]
  omega

theorem depth_nonneg (i : Slot G) : 0 ≤ W.depth i :=
  add_nonneg (W.hδ₁ i) (W.hδ₂ i)

theorem idle_pole_le (i : Slot G) (h : W.idle i) : W.pole i ≤ -W.depth i := by
  have h₁ := Int.mul_nonneg (a := W.m₁ - 1) (by have := W.hm₁; omega) (W.hδ₁ i)
  have h₂ := Int.mul_nonneg (a := W.m₂ - 1) (by have := W.hm₂; omega) (W.hδ₂ i)
  rw [sub_mul, one_mul] at h₁ h₂
  simp only [pole, M, depth, t, h.1, h.2, mul_zero, add_zero, max_self]
  omega

theorem idle_pole_eq_zero (i : Slot G) (h : W.idle i) (hd : W.depth i = 0) :
    W.pole i = 0 := by
  have h₁ := W.hδ₁ i
  have h₂ := W.hδ₂ i
  unfold depth at hd
  simp [pole, M, t, h.1, h.2, show W.δ₁ i = 0 by omega, show W.δ₂ i = 0 by omega]

/-- The matching closes paths at zero-weight boundary edges. Away from
zero weights, the order strictly increases and the path label is preserved. -/
structure Routing where
  next : Equiv.Perm (Slot G)
  label : Slot G → ℤ
  step : Slot G → ℕ
  matched : ∀ i, W.dst i = W.src (next i)
  follows : ∀ i, W.dst i ≠ 0 →
    label (next i) = label i ∧ step i < step (next i)
  separate : ∀ g, label (g, false) ≠ label (g, true)

variable [Fintype G]

def D : ℤ := ∑ i, |W.t i|

theorem D_nonneg : 0 ≤ W.D := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem total_exponent : ∑ i, W.exponent i = -W.D := by
  simp only [exponent_eq, Finset.sum_neg_distrib, D]

/-- Signed increments telescope, even after restricting to one path. -/
theorem telescope (R : W.Routing) (f : ℤ → ℤ) :
    ∑ i, f (R.label i) * W.jump i = 0 := by
  simp only [jump, mul_sub, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  apply Fintype.sum_equiv R.next
  intro i
  by_cases h : W.dst i = 0
  · rw [← R.matched i, h, mul_zero, mul_zero]
  · rw [(R.follows i h).1, ← R.matched i]

/-- Exact evenness of the variation. -/
theorem D_eq (R : W.Routing) : W.D = 2 * ∑ i, max (W.jump i) 0 := by
  have h := W.telescope R fun _ => 1
  simp only [one_mul] at h
  have heq (i : Slot G) :
      |W.t i| = (max (W.jump i) 0 + max (W.jump i) 0) - W.jump i := by
    rw [← W.abs_jump, abs_eq_max_neg]
    omega
  simp only [D, heq, Finset.sum_sub_distrib, Finset.sum_add_distrib, h, sub_zero, two_mul]

omit [Fintype G] in
/-- If all jumps on a path vanish, chase predecessors back to its zero end. -/
theorem idle_of_no_jump (R : W.Routing) (c : ℤ)
    (h : ∀ j, R.label j = c → W.jump j = 0) (i : Slot G) (hi : R.label i = c) :
    W.idle i := by
  have hzero (n : ℕ) : ∀ j, R.step j < n → R.label j = c → W.dst j = 0 := by
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj hc
      by_contra hn
      have heq : W.dst (R.next.symm j) = W.dst j := by
        rw [R.matched, Equiv.apply_symm_apply]
        exact (sub_eq_zero.mp (h j hc)).symm
      have hf := R.follows (R.next.symm j) (by rw [heq]; exact hn)
      rw [Equiv.apply_symm_apply] at hf
      exact hn (heq.symm.trans (ih _ (by omega) (hf.1.symm.trans hc)))
  have hd := hzero (R.step i + 1) i (by omega) hi
  exact W.idle_of_zero i ((sub_eq_zero.mp (h i hi)).symm.trans hd) hd

/-- Every active path has a strictly positive jump somewhere. -/
theorem positive_jump (R : W.Routing) (i : Slot G) (hi : ¬ W.idle i) :
    ∃ j, R.label j = R.label i ∧ 0 < W.jump j := by
  by_contra h
  let f : ℤ → ℤ := fun c => if c = R.label i then 1 else 0
  have hn : ∀ j ∈ Finset.univ, f (R.label j) * W.jump j ≤ 0 := by
    intro j _
    by_cases hj : R.label j = R.label i
    · have hneg : ¬ 0 < W.jump j := fun hp => h ⟨j, hj, hp⟩
      simpa [f, hj] using le_of_not_gt hneg
    · simp [f, hj]
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hn).mp (W.telescope R f)
  apply hi
  apply W.idle_of_no_jump R (R.label i) _ i rfl
  intro j hj
  simpa [f, hj] using hz j (Finset.mem_univ j)

theorem D_zero_idle (R : W.Routing) (h : W.D = 0) (i : Slot G) : W.idle i := by
  by_contra hi
  obtain ⟨j, _, hj⟩ := W.positive_jump R i hi
  have hs := Finset.single_le_sum (f := fun k => max (W.jump k) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
  rw [W.D_eq R] at h
  omega

/-- Variation below four allows at most one active path. -/
theorem unique_active_label (R : W.Routing) (h : W.D < 4)
    {i j : Slot G} (hi : ¬ W.idle i) (hj : ¬ W.idle j) :
    R.label i = R.label j := by
  classical
  obtain ⟨k, hm, hk⟩ := W.positive_jump R i hi
  obtain ⟨l, hn, hl⟩ := W.positive_jump R j hj
  by_contra hne
  have hkl : k ≠ l := fun e => hne (hm.symm.trans ((congrArg R.label e).trans hn))
  have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => max (W.jump x) 0)
    (Finset.subset_univ ({k, l} : Finset (Slot G))) (fun _ _ _ => le_max_right _ _)
  rw [Finset.sum_pair hkl] at hs
  rw [W.D_eq R] at h
  omega

theorem low_variation_idle (R : W.Routing) (h : W.D < 4) (g : G) :
    W.idle (g, false) ∨ W.idle (g, true) := by
  by_cases hf : W.idle (g, false)
  · exact Or.inl hf
  · exact Or.inr (by_contra fun ht => R.separate g (W.unique_active_label R h hf ht))

theorem low_variation_no_pole (R : W.Routing) (hc : W.Compatible)
    (h : W.D < 4) (g : G) : W.pole (g, false) ≤ 0 := by
  rcases W.low_variation_idle R h g with hf | ht
  · exact (W.idle_pole_le _ hf).trans (neg_nonpos.mpr (W.depth_nonneg _))
  · rw [hc g]
    exact (W.idle_pole_le _ ht).trans (neg_nonpos.mpr (W.depth_nonneg _))

/-- At zero variation, a positive root depth implies positive depth on
both sides of its gate, even when their root multiplicities differ. -/
theorem two_depths (R : W.Routing) (hc : W.Compatible) (hz : W.D = 0)
    (i : Slot G) (hi : 0 < W.depth i) :
    0 < W.depth (i.1, false) ∧ 0 < W.depth (i.1, true) := by
  have hn : W.pole i < 0 := lt_of_le_of_lt (W.idle_pole_le i (W.D_zero_idle R hz i))
    (neg_neg_of_pos hi)
  have hp (j : Slot G) (hj : W.pole j = W.pole i) : 0 < W.depth j := by
    have h := W.depth_nonneg j
    by_contra hneg
    have he := W.idle_pole_eq_zero j (W.D_zero_idle R hz j) (by omega)
    omega
  rcases i with ⟨g, b⟩
  cases b
  · exact ⟨hp _ rfl, hp _ (hc g).symm⟩
  · exact ⟨hp _ (hc g), hp _ rfl⟩

theorem two_le_depth_sum (R : W.Routing) (hc : W.Compatible) (hz : W.D = 0)
    (i : Slot G) (hi : 0 < W.depth i) : 2 ≤ ∑ j, W.depth j := by
  classical
  obtain ⟨h₁, h₂⟩ := W.two_depths R hc hz i hi
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := W.depth)
    (Finset.subset_univ ({(i.1, false), (i.1, true)} : Finset (Slot G)))
    (fun j _ _ => W.depth_nonneg j)
  rw [Finset.sum_pair (by simp)] at h
  omega

/-- The transverse slab comparison, the crossed sweep at zero variation,
and regularity in the smooth case, respectively. No analytic or geometric
bound is assumed at any other valuation. -/
structure Estimates (ord : ℤ) : Prop where
  forward : -(∑ i, W.exponent i) ≤ ord + 2
  crossed : W.D = 0 → ∑ i, W.depth i ≤ ord + 2
  smooth : (∀ i, W.idle i) → (∀ i, W.depth i = 0) → 0 ≤ ord

theorem variation_le {ord : ℤ} (h : W.Estimates ord) : W.D ≤ ord + 2 := by
  simpa only [W.total_exponent, neg_neg] using h.forward

/-- Nonnegative bicanonical order, including variation zero and two. -/
theorem order_nonneg (R : W.Routing) (hc : W.Compatible) {ord : ℤ}
    (h : W.Estimates ord) : 0 ≤ ord := by
  by_cases hz : W.D = 0
  · by_cases hp : ∃ i, 0 < W.depth i
    · obtain ⟨i, hi⟩ := hp
      have := (W.two_le_depth_sum R hc hz i hi).trans (h.crossed hz)
      omega
    · apply h.smooth (W.D_zero_idle R hz)
      intro i
      have hn : ¬ 0 < W.depth i := fun hi => hp ⟨i, hi⟩
      exact le_antisymm (le_of_not_gt hn) (W.depth_nonneg i)
  · have := W.D_eq R
    have := W.variation_le h
    have := W.D_nonneg
    omega

/-- A pole on a level forces two active paths and hence order at least two. -/
theorem order_at_pole (R : W.Routing) (hc : W.Compatible) {ord : ℤ}
    (h : W.Estimates ord) (g : G) (hp : 0 < W.pole (g, false)) :
    4 ≤ W.D ∧ 2 ≤ ord := by
  have hd : ¬ W.D < 4 := fun hlt => (not_lt_of_ge (W.low_variation_no_pole R hc hlt g)) hp
  have := W.variation_le h
  omega

/-! ## An explicit power working simultaneously for all divisors

Cut the paths at the step of a chosen slot. Summing the change in absolute
weight up to this cut bounds every surviving weight by the total variation.
The resulting bound does not depend on the chosen compactification.
-/

theorem dst_le_D (R : W.Routing) (i : Slot G) : |W.dst i| ≤ W.D := by
  let cut (j : Slot G) (x : ℤ) : ℤ := if R.step j ≤ R.step i then |x| else 0
  let flow (j : Slot G) := cut j (W.dst j) - cut (R.next j) (W.dst j)
  have hnon (j : Slot G) : 0 ≤ flow j := by
    by_cases h : W.dst j = 0
    · simp [flow, cut, h]
    · have := (R.follows j h).2
      simp only [flow, cut, abs_eq_max_neg]
      split <;> split <;> omega
  have hself : flow i = |W.dst i| := by
    by_cases h : W.dst i = 0
    · simp [flow, cut, h]
    · have := (R.follows i h).2
      simp [flow, cut, not_le.mpr this]
  have hstep (j : Slot G) : cut j (W.dst j) - cut j (W.src j) ≤ |W.t j| := by
    rw [← W.abs_jump]
    simp only [jump, cut, abs_eq_max_neg]
    split <;> omega
  have hperm : ∑ j, cut (R.next j) (W.dst j) = ∑ j, cut j (W.src j) := by
    apply Fintype.sum_equiv R.next
    intro j
    rw [R.matched]
  calc
    |W.dst i| = flow i := hself.symm
    _ ≤ ∑ j, flow j := Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i)
    _ = ∑ j, (cut j (W.dst j) - cut j (W.src j)) := by
      simp only [flow, Finset.sum_sub_distrib, hperm]
    _ ≤ W.D := Finset.sum_le_sum (fun j _ => hstep j)

theorem src_le_D (R : W.Routing) (i : Slot G) : |W.src i| ≤ W.D := by
  have h := W.dst_le_D R (R.next.symm i)
  rw [R.matched, Equiv.apply_symm_apply] at h
  exact h

private theorem abs_le_scaled {x : ℤ} (hx : x ≠ 0) (y : ℤ) : |y| ≤ |x * y| := by
  have h : 0 < |x| := abs_pos.mpr hx
  rw [abs_mul]
  simpa using Int.mul_le_mul_of_nonneg_right (show 1 ≤ |x| by omega) (abs_nonneg y)

theorem coordinates_le_D (R : W.Routing) (i : Slot G) :
    |W.u i| ≤ W.D ∧ |W.v i| ≤ W.D := by
  have hd := W.dst_le_D R i
  have hs := W.src_le_D R i
  refine ⟨(abs_le_scaled W.hr _).trans ?_, (abs_le_scaled W.hs _).trans ?_⟩
  all_goals
    rcases i with ⟨g,b⟩
    cases b <;> simp [src, dst] at hs hd ⊢ <;> assumption

def coefficient : ℤ := |W.a| + |W.b| + (W.m₁ + W.m₂)

omit [Fintype G] in
theorem coefficient_pos : 0 < W.coefficient := by
  have := W.hm₁
  have := W.hm₂
  unfold coefficient
  rw [abs_eq_max_neg, abs_eq_max_neg]
  omega

theorem pole_le (R : W.Routing) (i : Slot G) : W.pole i ≤ W.coefficient * W.D := by
  have hcoord := W.coordinates_le_D R i
  have ha := Int.mul_le_mul_of_nonneg_left hcoord.1 (abs_nonneg W.a)
  have hb := Int.mul_le_mul_of_nonneg_left hcoord.2 (abs_nonneg W.b)
  rw [← abs_mul] at ha hb
  have hu := (le_abs_self _).trans ha
  have hv := (le_abs_self _).trans hb
  have ht : |W.t i| ≤ W.D :=
    Finset.single_le_sum (f := fun j => |W.t j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hm : 0 ≤ W.m₁ + W.m₂ := add_nonneg W.hm₁.le W.hm₂.le
  have hd := Int.mul_le_mul_of_nonneg_left (show max (W.t i) 0 ≤ W.D by
    rw [abs_eq_max_neg] at ht
    omega) hm
  have h₁ := Int.mul_nonneg W.hm₁.le (W.hδ₁ i)
  have h₂ := Int.mul_nonneg W.hm₂.le (W.hδ₂ i)
  unfold pole M coefficient
  rw [add_mul (|W.a| + |W.b|), add_mul |W.a|]
  omega

/-- A uniform positive exponent for all the pluricanonical generators.
The conclusion expresses nonnegative orders of Φ^N and H_g Φ^N. -/
theorem generator_orders (R : W.Routing) (hc : W.Compatible) {ord : ℤ}
    (h : W.Estimates ord) :
    let N := 2 * W.coefficient
    0 < N ∧ 0 ≤ N * ord ∧ ∀ g, 0 ≤ N * ord - W.pole (g, false) := by
  have hn := W.coefficient_pos
  have hp : 0 < 2 * W.coefficient := by omega
  have hpow := Int.mul_nonneg hp.le (W.order_nonneg R hc h)
  refine ⟨hp, hpow, ?_⟩
  intro g
  by_cases hlevel : 0 < W.pole (g, false)
  · have ho := (W.order_at_pole R hc h g hlevel).2
    have hd := W.variation_le h
    have htwo : W.D ≤ 2 * ord := by omega
    have hle := (W.pole_le R (g, false)).trans (Int.mul_le_mul_of_nonneg_left htwo hn.le)
    rw [← mul_assoc, mul_comm W.coefficient 2] at hle
    exact sub_nonneg.mpr hle
  · omega

end Weights
end ER.Variation

namespace ER.Variation.Rectangle

/-! ## The rectangular routing

Row indices increase northward and column indices increase eastward.
The labels are the two adjacent diagonals i − j and i − j − 1.
For the matching, pair the top with the bottom and the right with the
left in the same column or row. Only zero boundary weights wrap around.
-/

variable {p q : ℕ}

abbrev Gate (p q : ℕ) := Fin p × Fin q

/-- Actual edge data on a rectangular grid, with zero boundary weights.
Horizontal edges have one more column index, vertical ones one more row. -/
structure Edges (p q : ℕ) where
  x : Fin p → Fin (q + 1) → ℤ
  y : Fin (p + 1) → Fin q → ℤ
  left : ∀ i, x i 0 = 0
  right : ∀ i, x i (Fin.last q) = 0
  bottom : ∀ j, y 0 j = 0
  top : ∀ j, y (Fin.last p) j = 0

structure Realizes (E : Edges p q) (W : Weights (Gate p q)) : Prop where
  L : ∀ i j, W.u ((i, j), false) = E.x i j.castSucc
  T : ∀ i j, W.v ((i, j), false) = E.y i.succ j
  R : ∀ i j, W.u ((i, j), true) = E.x i j.succ
  B : ∀ i j, W.v ((i, j), true) = E.y i.castSucc j

private def advance {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val + 1 < n then i.val + 1 else 0, by split <;> omega⟩

private theorem advance_injective {n : ℕ} : Function.Injective (advance (n := n)) := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [advance] at hv
  apply Fin.ext
  split at hv <;> split at hv <;> omega

private theorem advance_match {n : ℕ} (i : Fin n) (w : Fin (n + 1) → ℤ)
    (h₀ : w 0 = 0) (hl : w (Fin.last n) = 0) :
    w i.succ = w (advance i).castSucc := by
  by_cases h : i.val + 1 < n
  · congr 1
    apply Fin.ext
    simp [advance, h]
  · have he : i.succ = Fin.last n := Fin.ext (by simp; omega)
    have he' : (advance i).castSucc = 0 := Fin.ext (by simp [advance, h])
    rw [he, he', h₀, hl]

private theorem advance_strict {n : ℕ} (i : Fin n) (w : Fin (n + 1) → ℤ)
    (hl : w (Fin.last n) = 0) (hn : w i.succ ≠ 0) :
    (advance i).val = i.val + 1 := by
  have h : i.val + 1 < n := by
    by_contra h
    have he : i.succ = Fin.last n := Fin.ext (by simp; omega)
    exact hn (he ▸ hl)
  simp [advance, h]

private def move : Slot (Gate p q) → Slot (Gate p q)
  | ((i, j), false) => ((advance i, j), true)
  | ((i, j), true) => ((i, advance j), false)

private theorem move_injective : Function.Injective (move (p := p) (q := q)) := by
  rintro ⟨⟨i, j⟩, b⟩ ⟨⟨k, l⟩, c⟩ h
  cases b <;> cases c <;> simp [move] at h
  · rw [advance_injective h.1, h.2]
  · rw [h.1, advance_injective h.2]

private def diagonal : Slot (Gate p q) → ℤ
  | ((i, j), false) => (i.val : ℤ) - j.val
  | ((i, j), true) => (i.val : ℤ) - j.val - 1

private def rank (s : Slot (Gate p q)) : ℕ := s.1.1.val + s.1.2.val

/-- All the path hypotheses follow from the four boundary conditions
and slot incidences alone. In particular separation is proved here. -/
noncomputable def routing {E : Edges p q} {W : Weights (Gate p q)}
    (h : Realizes E W) : W.Routing where
  next := Equiv.ofBijective move (Finite.injective_iff_bijective.mp move_injective)
  label := diagonal
  step := rank
  matched := by
    rintro ⟨⟨i, j⟩, b⟩
    cases b
    · simp [move, Weights.dst, Weights.src, h.T, h.B, W.hs]
      rw [advance_match i (fun k => E.y k j) (E.bottom j) (E.top j)]
    · simp [move, Weights.dst, Weights.src, h.R, h.L, W.hr]
      rw [advance_match j (E.x i) (E.left i) (E.right i)]
  follows := by
    rintro ⟨⟨i, j⟩, b⟩ hn
    cases b
    · have hv : E.y i.succ j ≠ 0 := by
        intro hz
        exact hn (by simp [Weights.dst, h.T, hz])
      have := advance_strict i (fun k => E.y k j) (E.top j) hv
      simp only [Equiv.ofBijective_apply, move, diagonal, rank]
      omega
    · have hu : E.x i j.succ ≠ 0 := by
        intro hz
        exact hn (by simp [Weights.dst, h.R, hz])
      have := advance_strict j (E.x i) (E.right i) hu
      simp only [Equiv.ofBijective_apply, move, diagonal, rank]
      omega
  separate := by
    rintro ⟨i, j⟩
    simp only [diagonal]
    omega

theorem generator_orders {E : Edges p q} {W : Weights (Gate p q)} (h : Realizes E W)
    (hc : W.Compatible) {ord : ℤ} (hb : W.Estimates ord) :
    let N := 2 * W.coefficient
    0 < N ∧ 0 ≤ N * ord ∧ ∀ g, 0 ≤ N * ord - W.pole (g, false) :=
  W.generator_orders (routing h) hc hb

/-- Sum over right edges equals sum over left edges, and sum over top
edges equals sum over bottom edges. Zero boundary makes the cyclic
matching preserve each of the two unscaled sums separately. -/
theorem balance {E : Edges p q} {W : Weights (Gate p q)} (h : Realizes E W) :
    (∑ g, W.u (g, true)) = (∑ g, W.u (g, false)) ∧
    (∑ g, W.v (g, false)) = (∑ g, W.v (g, true)) := by
  let hor : Gate p q → Gate p q := fun g => (g.1, advance g.2)
  let ver : Gate p q → Gate p q := fun g => (advance g.1, g.2)
  have hh : Function.Injective hor := by
    rintro ⟨i,j⟩ ⟨k,l⟩ ha
    simp only [hor, Prod.mk.injEq] at ha
    rw [ha.1, advance_injective ha.2]
  have hv : Function.Injective ver := by
    rintro ⟨i,j⟩ ⟨k,l⟩ ha
    simp only [ver, Prod.mk.injEq] at ha
    rw [advance_injective ha.1, ha.2]
  constructor
  · apply Fintype.sum_equiv (Equiv.ofBijective hor (Finite.injective_iff_bijective.mp hh))
    rintro ⟨i,j⟩
    simpa only [Equiv.ofBijective_apply, hor, h.L, h.R] using
      advance_match j (E.x i) (E.left i) (E.right i)
  · apply Fintype.sum_equiv (Equiv.ofBijective ver (Finite.injective_iff_bijective.mp hv))
    rintro ⟨i,j⟩
    simpa only [Equiv.ofBijective_apply, ver, h.T, h.B] using
      advance_match i (fun k => E.y k j) (E.bottom j) (E.top j)

/-- In the bicanonical form count horizontal edges by their left gates,
and vertical edges by their upper gates. Boundary edges have weight zero.
Each power can equivalently be split in half across incident slots. -/
theorem edge_power_split {E : Edges p q} {W : Weights (Gate p q)} (h : Realizes E W) :
    (∑ g, ((2 * (W.a + W.r) - 2) * W.u (g, true) +
           (2 * (W.b + W.s) - 2) * W.v (g, true))) =
    (∑ i, ((W.a + W.r - 1) * W.u i + (W.b + W.s - 1) * W.v i)) := by
  rw [Fintype.sum_prod_type (α₁ := Gate p q) (α₂ := Bool)]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, ← Finset.mul_sum,
    (balance h).1, (balance h).2]
  ring

/-- Accounting for all shell radii, edge powers, compensated root powers
and the two target-area normalizations at each gate. -/
theorem exponent_accounting {E : Edges p q} {W : Weights (Gate p q)} (h : Realizes E W) :
    (∑ g, ((2 * (W.a + W.r) - 2) * W.u (g, true) +
           (2 * (W.b + W.s) - 2) * W.v (g, true))) +
    (∑ i, (W.u i + W.v i + (W.m₁ - 1) * max (W.t i) 0 +
      (W.m₂ - 1) * max (W.t i) 0 - W.M i)) = -W.D := by
  rw [edge_power_split h, ← Finset.sum_add_distrib, ← W.total_exponent]
  apply Finset.sum_congr rfl
  intro i _
  unfold Weights.exponent
  ring

end ER.Variation.Rectangle

namespace ER.Variation.Dyadic

/-! ## Passage from local dyadic bounds to the order estimates

The slab and operator-norm inequalities are inputs here. The reduction to
integer inequalities handles arbitrary positive constants, with a common
threshold for the finitely many local bounds. -/

noncomputable def scale (n : ℕ) (e : ℤ) : ℝ := (2 : ℝ) ^ ((n : ℤ) * e)

theorem scale_add (n : ℕ) (a b : ℤ) :
    scale n (a + b) = scale n a * scale n b := by
  unfold scale
  rw [mul_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]

theorem scale_pos (n : ℕ) (e : ℤ) : 0 < scale n e :=
  zpow_pos (by norm_num : (0 : ℝ) < 2) _

theorem compare {a b : ℤ} {c C : ℝ} (hc : 0 < c) (n₀ : ℕ)
    (h : ∀ n ≥ n₀, c * scale n a ≤ C * scale n b) : a ≤ b := by
  by_contra hgt
  have hdiff : 1 ≤ a - b := by omega
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / c) (by norm_num : (1 : ℝ) < 2)
  let n := max k n₀
  have hlarge : C / c < scale n (a - b) := by
    apply lt_of_lt_of_le hk
    unfold scale
    rw [← zpow_natCast]
    apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    have := Int.mul_le_mul_of_nonneg_left hdiff (Int.natCast_nonneg n)
    have hkn : k ≤ n := le_max_left _ _
    omega
  have hbound := h n (le_max_right _ _)
  rw [show a = (a - b) + b by omega, scale_add, ← mul_assoc] at hbound
  have hsmall := (mul_le_mul_iff_left₀ (scale_pos n b)).mp hbound
  exact (not_lt_of_ge hsmall) (by simpa only [mul_comm] using (div_lt_iff₀ hc).mp hlarge)

theorem prod_scale {G : Type*} (s : Finset G) (e : G → ℤ) (n : ℕ) :
    ∏ i ∈ s, scale n (e i) = scale n (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scale]
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, scale_add]

variable {G : Type*} [Fintype G]

/-- A lower bound for the slab volume in a transverse parameter. -/
def Lower (vol : ℕ → ℝ) (ord : ℤ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, c * scale n (-(ord + 2)) ≤ vol n

/-- An upper bound by a product of local operator norms. The exponents
are given per slot, and two slots supply the bound at one gate. -/
structure Sweep (vol : ℕ → ℝ) (e : Slot G → ℤ) where
  norm : G → ℕ → ℝ
  C : ℝ
  localC : G → ℝ
  n₀ : ℕ
  C_nonneg : 0 ≤ C
  global_bound : ∀ n ≥ n₀, vol n ≤ C * ∏ g, norm g n
  local_bound : ∀ n ≥ n₀, ∀ g, 0 ≤ norm g n ∧
    norm g n ≤ localC g * scale n (e (g, false) + e (g, true))

theorem compare_sweep {vol : ℕ → ℝ} {ord : ℤ} {e : Slot G → ℤ}
    (hl : Lower vol ord) (S : Sweep vol e) :
    -(∑ i, e i) ≤ ord + 2 := by
  obtain ⟨c, hc, k, hk⟩ := hl
  suffices h : -(ord + 2) ≤ ∑ i, e i by omega
  apply compare (C := S.C * ∏ g, S.localC g) hc (max k S.n₀)
  intro n hn
  have h₁ := hk n (by omega)
  have h₂ := S.global_bound n (by omega)
  have h₃ := S.local_bound n (by omega)
  have hp := Finset.prod_le_prod₀ (s := Finset.univ) (fun g _ => (h₃ g).1)
    (fun g _ => (h₃ g).2)
  have he : ∑ i, e i = ∑ g, (e (g, false) + e (g, true)) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun _ _ => by rw [Fintype.sum_bool, add_comm])
  rw [Finset.prod_mul_distrib, prod_scale, ← he] at hp
  rw [mul_assoc]
  exact h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left hp S.C_nonneg))

theorem estimates {W : Weights G} {vol : ℕ → ℝ} {ord : ℤ}
    (lower : Lower vol ord) (forward : Sweep vol W.exponent)
    (crossed : W.D = 0 → Sweep vol (fun i => -W.depth i))
    (smooth : (∀ i, W.idle i) → (∀ i, W.depth i = 0) → 0 ≤ ord) :
    W.Estimates ord where
  forward := compare_sweep lower forward
  crossed := by
    intro h
    simpa only [Finset.sum_neg_distrib, neg_neg] using compare_sweep lower (crossed h)
  smooth := smooth

/-- The rectangular result from dyadic slab and operator estimates,
with explicit power and no finiteness restriction on the family of divisors. -/
theorem rectangle_orders {p q : ℕ} {E : Rectangle.Edges p q}
    {W : Weights (Rectangle.Gate p q)} {vol : ℕ → ℝ} {ord : ℤ}
    (h : Rectangle.Realizes E W) (hc : W.Compatible)
    (lower : Lower vol ord) (forward : Sweep vol W.exponent)
    (crossed : W.D = 0 → Sweep vol (fun i => -W.depth i))
    (smooth : (∀ i, W.idle i) → (∀ i, W.depth i = 0) → 0 ≤ ord) :
    let N := 2 * W.coefficient
    0 < N ∧ 0 ≤ N * ord ∧ ∀ g, 0 ≤ N * ord - W.pole (g, false) :=
  Rectangle.generator_orders h hc (estimates lower forward crossed smooth)

end ER.Variation.Dyadic

namespace ER.Variation.Weights

variable {G : Type*} (W : Weights G)

/-- Distinct nonzero roots cannot both have positive proximity order. -/
def Exclusive : Prop := ∀ i, W.δ₁ i = 0 ∨ W.δ₂ i = 0

def multiplicity (i : Slot G) : ℤ := if W.δ₁ i = 0 then W.m₂ else W.m₁

theorem idle_level (he : W.Exclusive) (i : Slot G) (h : W.idle i) :
    W.pole i = -(W.multiplicity i * W.depth i) := by
  simp only [pole, M, t, h.1, h.2, mul_zero, add_zero, max_self, zero_sub]
  by_cases hz : W.δ₁ i = 0
  · simp [multiplicity, depth, hz]
  · simp [multiplicity, depth, hz, (he i).resolve_left hz]

theorem balanced_depth [Fintype G] (R : W.Routing) (hc : W.Compatible)
    (he : W.Exclusive) (hz : W.D = 0) (g : G) :
    W.multiplicity (g, false) * W.depth (g, false) =
      W.multiplicity (g, true) * W.depth (g, true) := by
  have h := hc g
  rw [W.idle_level he _ (W.D_zero_idle R hz _),
      W.idle_level he _ (W.D_zero_idle R hz _)] at h
  exact neg_injective h

end ER.Variation.Weights

namespace ER.Variation.Dyadic

/-! ## The two Schur integrals at zero variation

Here the analytic input consists of bounds for their product, prior to
simplification of critical scales and before cancellation of root orders.
-/

/-- In a critical gate, the small-derivative integration and its reverse
have bounded product for arbitrary positive scales at most one. -/
theorem critical_product {u v : ℝ} {k l : ℕ}
    (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hv' : v ≤ 1)
    (hk : k ≤ 3) (hl : l ≤ 3) :
    u^2 * v^2 / max (u^(2*k)) (v^(2*l)) * min (u^2) (v^2) ≤ 1 := by
  rw [div_mul_eq_mul_div]
  apply (div_le_one ((pow_pos hu (2*k)).trans_le (le_max_left _ _))).mpr
  rcases le_total (u^2) (v^2) with h | h
  · calc
      _ ≤ v^2 * v^2 * v^2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right h (sq_nonneg v)) (min_le_right _ _)
          (le_min (sq_nonneg u) (sq_nonneg v)) (mul_nonneg (sq_nonneg v) (sq_nonneg v))
      _ = v^(2*3) := by ring
      _ ≤ v^(2*l) := pow_le_pow_of_le_one hv.le hv' (by omega)
      _ ≤ _ := le_max_right _ _
  · calc
      _ ≤ u^2 * u^2 * u^2 := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left h (sq_nonneg u)) (min_le_left _ _)
          (le_min (sq_nonneg u) (sq_nonneg v)) (mul_nonneg (sq_nonneg u) (sq_nonneg u))
      _ = u^(2*3) := by ring
      _ ≤ u^(2*k) := pow_le_pow_of_le_one hu.le hu' (by omega)
      _ ≤ _ := le_max_left _ _

/-- The three local products of Schur bounds, without scale-independent
constants. In the root case the same estimate holds in both directions. -/
inductive SchurProduct (n : ℕ) (m m' δ δ' : ℤ) : ℝ → Prop where
  | regular (h : δ = 0) (h' : δ' = 0) : SchurProduct n m m' δ δ' 1
  | critical {u v : ℝ} {k l : ℕ} (h : δ = 0) (h' : δ' = 0)
      (hu : 0 < u) (hu' : u ≤ 1) (hv : 0 < v) (hv' : v ≤ 1)
      (hk : k ≤ 3) (hl : l ≤ 3) :
      SchurProduct n m m' δ δ'
        (u^2 * v^2 / max (u^(2*k)) (v^(2*l)) * min (u^2) (v^2))
  | root (h : 0 < δ) (h' : 0 < δ') :
      SchurProduct n m m' δ δ'
        ((scale n (2 * (m - 1) * δ - 2 * δ') *
          scale n (-((m - 1) * δ + (m' - 1) * δ')))^2)

theorem SchurProduct.le {n : ℕ} {m m' δ δ' : ℤ} {x : ℝ}
    (p : SchurProduct n m m' δ δ' x) (h : m * δ = m' * δ') :
    x ≤ (scale n (-δ + -δ'))^2 := by
  cases p with
  | regular h₁ h₂ => simp [scale, h₁, h₂]
  | critical h₁ h₂ hu hu' hv hv' hk hl =>
    simpa [scale, h₁, h₂] using critical_product hu hu' hv hv' hk hl
  | root _ _ =>
    rw [← scale_add, ← sub_eq_add_neg, Weights.crossed_exponent _ _ _ _ h, neg_add]

variable {G : Type*} [Fintype G]

/-- Squared local norm estimates supplied by the two Schur integrations. -/
structure SchurSweep (vol : ℕ → ℝ) (W : Weights G) where
  norm : G → ℕ → ℝ
  C : ℝ
  localC : G → ℝ
  n₀ : ℕ
  C_nonneg : 0 ≤ C
  localC_nonneg : ∀ g, 0 ≤ localC g
  global_bound : ∀ n ≥ n₀, vol n ≤ C * ∏ g, norm g n
  local_bound : ∀ n ≥ n₀, ∀ g, 0 ≤ norm g n ∧ ∃ x,
    SchurProduct n (W.multiplicity (g, false)) (W.multiplicity (g, true))
      (W.depth (g, false)) (W.depth (g, true)) x ∧
    (norm g n)^2 ≤ (localC g)^2 * x

def SchurSweep.sweep {vol : ℕ → ℝ} {W : Weights G} (S : SchurSweep vol W)
    (R : W.Routing) (hc : W.Compatible) (he : W.Exclusive) (hz : W.D = 0) :
    Sweep vol (fun i => -W.depth i) where
  norm := S.norm
  C := S.C
  localC := S.localC
  n₀ := S.n₀
  C_nonneg := S.C_nonneg
  global_bound := S.global_bound
  local_bound := by
    intro n hn g
    obtain ⟨h₀, x, hx, hprod⟩ := S.local_bound n hn g
    refine ⟨h₀, le_of_sq_le_sq ?_ (mul_nonneg (S.localC_nonneg g) (scale_pos _ _).le)⟩
    rw [mul_pow]
    exact hprod.trans (mul_le_mul_of_nonneg_left
      (hx.le (W.balanced_depth R hc he hz g)) (sq_nonneg _))

theorem rectangle_schur_orders {p q : ℕ} {E : Rectangle.Edges p q}
    {W : Weights (Rectangle.Gate p q)} {vol : ℕ → ℝ} {ord : ℤ}
    (h : Rectangle.Realizes E W) (hc : W.Compatible) (he : W.Exclusive)
    (lower : Lower vol ord) (forward : Sweep vol W.exponent)
    (crossed : W.D = 0 → SchurSweep vol W)
    (smooth : (∀ i, W.idle i) → (∀ i, W.depth i = 0) → 0 ≤ ord) :
    let N := 2 * W.coefficient
    0 < N ∧ 0 ≤ N * ord ∧ ∀ g, 0 ≤ N * ord - W.pole (g, false) :=
  rectangle_orders h hc lower forward
    (fun hz => (crossed hz).sweep (Rectangle.routing h) hc he hz) smooth

end ER.Variation.Dyadic
