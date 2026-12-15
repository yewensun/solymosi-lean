import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Integer exponents for a grid with one binomial factor

This file treats the discrete part of Section 6. The exponents are integer pole
weights. No analytic volume estimate is assumed in the combinatorial lemmas.
-/

namespace ER.OneRoot

open Finset

/-- The negative of the upper bound exponent at one gate after normalization.
l and r are the coordinate exponents a*u+b*v, p and q are the positive
parts of the monomial weights and d,f are the two excess orders. -/
def decay (e l r m p _q d f : ℤ) : ℤ :=
  -(l + r + (-2*m - 2*d - 2*f) + 2*(e-1)*(p-d))

theorem decay_gate {e l r m p q d f : ℤ}
    (hl : l + e*(p-d) = m) (hr : r + e*(q-f) = m) :
    decay e l r m p q d f = (2-e)*p + e*q + e*d + (2-e)*f := by
  unfold decay
  linear_combination -hl - hr

/-- Cancellation of the coordinate exponents, for any finite network
whose internal coordinates are used exactly once on each side. -/
theorem decay_sum {ι : Type*} (S : Finset ι) {e : ℤ} (he : 0 < e)
    (l r m p q d f : ι → ℤ)
    (hl : ∀ i ∈ S, l i + e*(p i-d i) = m i)
    (hr : ∀ i ∈ S, r i + e*(q i-f i) = m i)
    (h : ∑ i ∈ S, l i = ∑ i ∈ S, r i) :
    ∑ i ∈ S, decay e (l i) (r i) (m i) (p i) (q i) (d i) (f i) =
      ∑ i ∈ S, (p i + q i + d i + f i) := by
  have h₁ := sum_congr (s₁ := S) (s₂ := S) rfl hl
  have h₂ := sum_congr (s₁ := S) (s₂ := S) rfl hr
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib] at h₁ h₂
  have eq : ∑ i ∈ S, p i - ∑ i ∈ S, d i = ∑ i ∈ S, q i - ∑ i ∈ S, f i := by
    apply mul_left_cancel₀ he.ne'
    linarith only [h₁, h₂, h]
  rw [sum_congr (s₁ := S) (s₂ := S) rfl (fun i hi => decay_gate (hl i hi) (hr i hi))]
  simp only [sum_add_distrib, ← mul_sum]
  linear_combination (1-e)*eq

/-- Boundary cancellation for a rectangle. Both coordinate directions
are oriented in increasing index order. -/
theorem rectangle_balance (n k : ℕ) (a b : ℤ) (x y : ℕ → ℕ → ℤ)
    (hx : ∀ i, x i 0 = x i k) (hy : ∀ j, y 0 j = y n j) :
    ∑ i ∈ range n, ∑ j ∈ range k, (a*x i j + b*y i j) =
      ∑ i ∈ range n, ∑ j ∈ range k, (a*x i (j+1) + b*y (i+1) j) := by
  simp only [sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [← sub_eq_zero, ← sum_sub_distrib, sum_range_sub' (fun j => a*x i j), hx, sub_self]
  · rw [sum_comm, sum_comm (s := range n) (t := range k)]
    apply sum_congr rfl
    intro j _
    rw [← sub_eq_zero, ← sum_sub_distrib, sum_range_sub' (fun i => b*y i j), hy, sub_self]

/-- The order is integral, so a positive cost proves regularity and a cost
of at least three gives vanishing. -/
theorem order_of_cost {ord D : ℤ} (h : D ≤ 2 * (ord+1)) :
    (0 < D → 0 ≤ ord) ∧ (2 < D → 0 < ord) := by omega

/-! ## A slot and a gate in the one-positive-endpoint normalization

Write x = r*u with r a positive integer, and v the vertical pole weight.
The two positive endpoint coefficients are B and B+e*s.
-/

def weight (s x v : ℤ) : ℤ := -x + s*v
def fee (s x v d : ℤ) : ℤ := max (weight s x v) 0 + d
def level (e B s x v d : ℤ) : ℤ := e*x + B*v + e*(max (weight s x v) 0 - d)

theorem level_alt (e B s x v d : ℤ) :
    level e B s x v d = (B+e*s)*v + e*max (x-s*v) 0 - e*d := by
  unfold level weight
  rcases le_total x (s*v) with h | h
  · rw [max_eq_left (by omega), max_eq_right (by omega)]
    ring
  · rw [max_eq_right (by omega), max_eq_left (by omega)]
    ring

structure Slot (s x v d : ℤ) : Prop where
  nonneg : 0 ≤ d
  cancel : d ≠ 0 → weight s x v = 0

/-- A gate with horizontal weights x,z, vertical weights v,w
and total cost c. -/
def Gate (e B s x v z w c : ℤ) : Prop :=
  ∃ d f, Slot s x v d ∧ Slot s z w f ∧
    level e B s x v d = level e B s z w f ∧
    c = fee s x v d + fee s z w f

variable {e B s x v z w c : ℤ}

theorem Gate.swap (g : Gate e B s x v z w c) : Gate e B s z w x v c := by
  obtain ⟨d,f,hd,hf,h,rfl⟩ := g
  exact ⟨f,d,hf,hd,h.symm,add_comm _ _⟩

theorem Gate.nonneg (g : Gate e B s x v z w c) : 0 ≤ c := by
  obtain ⟨d,f,hd,hf,_,rfl⟩ := g
  have := hd.nonneg
  have := hf.nonneg
  unfold fee
  omega


/-- Local form of a total budget. A rectangle is extended by zeros
(including its boundary edges) to the entire integer lattice. -/
def Budget (C : ℤ → ℤ → ℤ) (D : ℤ) : Prop :=
  ∀ S : Finset (ℤ × ℤ), ∑ ij ∈ S, C ij.1 ij.2 ≤ D

section LocalBudget
variable {C : ℤ → ℤ → ℤ} {D : ℤ}

theorem budget_of_sum (S : Finset (ℤ × ℤ))
    (hn : ∀ i j, 0 ≤ C i j)
    (hz : ∀ i j, (i,j) ∉ S → C i j = 0)
    (h : ∑ ij ∈ S, C ij.1 ij.2 ≤ D) : Budget C D := by
  intro U
  calc
    _ ≤ ∑ ij ∈ U ∪ S, C ij.1 ij.2 :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (fun i _ _ => hn i.1 i.2)
    _ = ∑ ij ∈ S, C ij.1 ij.2 :=
      (sum_subset subset_union_right (fun i _ hi => hz i.1 i.2 hi)).symm
    _ ≤ D := h

theorem Budget.single (h : Budget C D) (i j : ℤ) : C i j ≤ D := by
  simpa using h {(i,j)}

theorem Budget.pair (h : Budget C D) {i j k l : ℤ} (hne : (i,j) ≠ (k,l)) :
    C i j + C k l ≤ D := by
  simpa [hne] using h {(i,j),(k,l)}

theorem Budget.triple (h : Budget C D) {i j k l m n : ℤ}
    (h₁ : (i,j) ≠ (k,l)) (h₂ : (i,j) ≠ (m,n)) (h₃ : (k,l) ≠ (m,n)) :
    C i j + (C k l + C m n) ≤ D := by
  simpa [h₁, h₂, h₃] using h {(i,j),(k,l),(m,n)}

end LocalBudget

/-- A finite-support grid. X i j is the left edge and V i j the top edge
of the gate at (i,j). N is any support bound. -/
structure Grid (e B s : ℤ) where
  X : ℤ → ℤ → ℤ
  V : ℤ → ℤ → ℤ
  C : ℤ → ℤ → ℤ
  N : ℤ
  gate : ∀ i j, Gate e B s (X i j) (V i j) (X i (j+1)) (V (i+1) j) (C i j)
  bounded : ∀ i j, X i j ≠ 0 ∨ V i j ≠ 0 →
    -N ≤ i ∧ i ≤ N ∧ -N ≤ j ∧ j ≤ N

private theorem first {P : ℤ → Prop} {a : ℤ}
    (hex : ∃ i, P i) (h : ∀ i, P i → a ≤ i) :
    ∃ i, P i ∧ ∀ j, j < i → ¬ P j := by
  classical
  have hs : ∃ n : ℕ, P (a+n) := by
    obtain ⟨i,hi⟩ := hex
    have := h i hi
    exact ⟨(i-a).toNat, by convert hi using 1; omega⟩
  refine ⟨_, Nat.find_spec hs, ?_⟩
  intro j hj hj'
  have := h j hj'
  have hp : P (a+↑(j-a).toNat) := by convert hj' using 1; omega
  have := Nat.find_min' hs hp
  omega

section Negative

variable (he : 0 < e) (hs : s < 0) (hb : 0 < B+e*s)

include he hs hb in
private theorem leftEstimate (g : Gate e B s 0 v z w c)
    (hv : v ≤ 0) (hw : 0 ≤ w) (hf : c ≤ max (s*v) 0) :
    v = 0 ∧ z = 0 ∧ w = 0 := by
  obtain ⟨d,f,hd,hf',h,rfl⟩ := g
  have hd0 := hd.nonneg
  have hf0 := hf'.nonneg
  unfold fee weight at hf
  have ht : 0 ≤ s*v := mul_nonneg_of_nonpos_of_nonpos hs.le hv
  have ht' : s*w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs.le hw
  have hz : s*w ≤ z := by omega
  rw [level_alt, level_alt, max_eq_right (by omega), max_eq_left (by omega)] at h
  have ht₁ := mul_nonpos_of_nonneg_of_nonpos hb.le hv
  have ht₂ := mul_nonneg hb.le hw
  have hfz : f = 0 := by omega
  have hdz : d = 0 := by omega
  rw [hfz, hdz, mul_zero] at h
  have ht₃ := mul_nonneg he.le (sub_nonneg.mpr hz)
  have hh : z-s*w=0 := by
    by_contra hn
    have := mul_pos he (show 0 < z-s*w by omega)
    omega
  have h₁ : v = 0 := by
    by_contra hn
    have := mul_neg_of_pos_of_neg hb (show v < 0 by omega)
    omega
  have h₂ : w = 0 := by
    by_contra hn
    have := mul_pos hb (show 0 < w by omega)
    omega
  simp [h₂] at hh
  exact ⟨h₁,hh,h₂⟩

include hs in
private theorem fee_pos (g : Gate e B s x v z w c) (hv : v ≤ 0) (hx : x < 0 ∨ x = 0 ∧ v < 0) :
    0 < c := by
  obtain ⟨d,f,hd,hf,_,rfl⟩ := g
  have := hd.nonneg
  have := hf.nonneg
  have h : 0 < -x + s*v := by
    rcases hx with hx | ⟨rfl,hv'⟩
    · have := mul_nonneg_of_nonpos_of_nonpos hs.le hv
      omega
    · have := mul_pos_of_neg_of_neg hs hv'
      omega
  unfold fee weight
  omega

include he hs hb in
private theorem first_active (g : Gate e B s 0 0 z w c) (hw : 0 ≤ w)
    (hact : z ≠ 0 ∨ w ≠ 0) : 0 < c ∧ z < 0 := by
  have hc : 0 < c := by
    by_contra! h
    have := leftEstimate he hs hb g le_rfl hw (by simpa using h)
    omega
  refine ⟨hc, ?_⟩
  by_contra! hz
  obtain ⟨d,f,hd,hf,h,_⟩ := g
  have ht : -z + s*w < 0 := by
    rcases hact with ha | ha
    · have := mul_nonpos_of_nonpos_of_nonneg hs.le hw
      omega
    · have := mul_neg_of_neg_of_pos hs (show 0 < w by omega)
      omega
  have hfz : f = 0 := by
    by_contra hfz
    exact ht.ne (hf.cancel hfz)
  have hB : 0 < B := by
    have := mul_neg_of_pos_of_neg he hs
    omega
  unfold level weight at h
  rw [hfz, max_eq_right ht.le] at h
  simp at h
  have := mul_nonneg he.le hd.nonneg
  rcases hact with ha | ha
  · have := mul_pos he (show 0 < z by omega)
    have := mul_nonneg hB.le hw
    omega
  · have := mul_pos hB (show 0 < w by omega)
    have := mul_nonneg he.le hz
    omega


/- In a column with budget at most one and zero left edge, a negative
vertical weight would require a defect both here and at the next gate. -/
include he hs hb in
private theorem col_start {R V K : ℤ → ℤ} {a : ℤ}
    (g : ∀ i, Gate e B s 0 (V i) (R i) (V (i+1)) (K i))
    (bd : ∀ i, R i ≠ 0 ∨ V i ≠ 0 → a ≤ i)
    (act : ∃ i, R i ≠ 0 ∨ V i ≠ 0)
    (thin : ∀ i j, i ≠ j → K i + K j ≤ 1) :
    ∃ i, K i > 0 ∧ (R i < 0) ∧ ∀ k, k < i → R k = 0 := by
  have nonneg (i : ℤ) : 0 ≤ V i := by
    by_contra! hv
    have h₁ := fee_pos hs (g i) hv.le (Or.inr ⟨rfl,hv⟩)
    have h₂ := thin i (i+1) (by omega)
    have h₃ := (g (i+1)).nonneg
    have h₄ : V (i+1) < 0 := by
      by_contra! hw
      have := mul_pos_of_neg_of_neg hs hv
      have := leftEstimate he hs hb (g i) hv.le hw (by omega)
      omega
    have := fee_pos hs (g (i+1)) h₄.le (Or.inr ⟨rfl,h₄⟩)
    omega
  have existsRow : ∃ i, R i ≠ 0 ∨ V (i+1) ≠ 0 := by
    obtain ⟨i,hi | hi⟩ := act
    · exact ⟨i,Or.inl hi⟩
    · exact ⟨i-1, Or.inr (by simpa using hi)⟩
  obtain ⟨i,hi,hmin⟩ := first (a := a-1) existsRow (by
    rintro j (hj | hj)
    · have := bd j (Or.inl hj)
      omega
    · have := bd (j+1) (Or.inr hj)
      omega)
  have vi : V i = 0 := by
    by_contra hh
    exact hmin (i-1) (by omega) (Or.inr (by simpa using hh))
  have gi := g i
  rw [vi] at gi
  obtain ⟨h₁,h₂⟩ := first_active he hs hb gi (nonneg (i+1)) hi
  exact ⟨i,h₁,h₂,fun k hk => by
    by_contra h
    exact hmin k hk (Or.inl h)⟩

include he hs hb in
private theorem col_end {L V K : ℤ → ℤ} {a : ℤ}
    (g : ∀ i, Gate e B s (L i) (V i) 0 (V (i+1)) (K i))
    (bd : ∀ i, L i ≠ 0 ∨ V i ≠ 0 → i ≤ a)
    (act : ∃ i, L i ≠ 0)
    (thin : ∀ i j, i ≠ j → K i + K j ≤ 1) :
    ∃ i, K i > 0 ∧ (L i < 0) ∧ ∀ k, i < k → L k = 0 := by
  have rev (i : ℤ) :
      Gate e B s 0 (V (-i+1)) (L (-i)) (V (-(i+1)+1)) (K (-i)) := by
    rw [show -(i+1)+1 = -i by omega]
    exact (g (-i)).swap
  obtain ⟨k,hk⟩ := act
  obtain ⟨i,h₁,h₂,h₃⟩ := col_start he hs hb
    (a := -a) (R := fun i => L (-i)) (V := fun i => V (-i+1))
    (K := fun i => K (-i)) rev (by
      rintro j (hj | hj)
      · have := bd (-j) (Or.inl hj)
        omega
      · have := bd (-j+1) (Or.inr hj)
        omega)
    ⟨-k,Or.inl (by simpa using hk)⟩ (fun i j h => thin _ _ (by omega))
  exact ⟨-i,h₁,h₂,fun j hj => by simpa using h₃ (-j) (by omega)⟩

variable (G : Grid e B s)

include he hs hb in
private theorem next_defect {j i : ℤ}
    (before : ∀ k, k < i → G.X k j = 0)
    (at_i : G.X i j < 0) : ∃ k, k ≤ i ∧ 0 < G.C k j := by
  by_contra! hn
  have hv : 0 < G.V i j := by
    by_contra! h
    exact (hn i le_rfl).not_gt (fee_pos hs (G.gate i j) h (Or.inl at_i))
  obtain ⟨k,⟨hk,hv'⟩,hmin⟩ := first (a := -G.N)
    (P := fun k => k ≤ i ∧ 0 < G.V k j) ⟨i,le_rfl,hv⟩
    (fun k h => (G.bounded k j (Or.inr h.2.ne')).1)
  have hh := G.gate (k-1) j
  rw [before _ (by omega), sub_add_cancel] at hh
  have h₁ : G.V (k-1) j ≤ 0 := by
    by_contra! h
    exact hmin (k-1) (by omega) ⟨by omega,h⟩
  have h₂ := hn (k-1) (by omega)
  have := leftEstimate he hs hb hh h₁ hv'.le (by omega)
  omega

/- A nonzero horizontal support starts after one column with a defect,
and ends at another such column. -/
include he hs hb in
theorem negative_low_cost (cost : Budget G.C 2) : ∀ i j, G.X i j ≤ 0 := by
  intro u t
  by_contra! hp
  let Active (j : ℤ) := ∃ i, G.X i j ≠ 0
  have ha : Active t := ⟨u,hp.ne'⟩
  obtain ⟨l,h₁,hmin⟩ := first (a := -G.N) (P := Active) ⟨t,ha⟩ (by
    rintro j ⟨i,hi⟩
    exact (G.bounded i j (Or.inl hi)).2.2.1)
  obtain ⟨r₀,hr₀,hmax⟩ := first (a := -G.N) (P := fun j => Active (-j))
    ⟨-t, by simpa using ha⟩ (by
      rintro j ⟨i,hi⟩
      have := (G.bounded i (-j) (Or.inl hi)).2.2.2
      omega)
  let r := -r₀
  have h₂ : Active r := hr₀
  have left (i : ℤ) : G.X i (l-1) = 0 := by
    by_contra h
    exact hmin _ (show l-1 < l by omega) ⟨i,h⟩
  have right (i : ℤ) : G.X i (r+1) = 0 := by
    by_contra h
    exact hmax (-(r+1)) (by omega) (by simpa using (show Active (r+1) from ⟨i,h⟩))
  have hlt : l ≤ t := le_of_not_gt (fun h => hmin t h ha)
  have htr : t ≤ r := by
    by_contra! h
    exact hmax (-t) (by omega) (by simpa using ha)
  let Thin (j : ℤ) := ∀ i k, i ≠ k → G.C i j + G.C k j ≤ 1
  have firstCol (h : Thin (l-1)) :
      ∃ i, 0 < G.C i (l-1) ∧ G.X i l < 0 ∧ ∀ k, k < i → G.X k l = 0 := by
    apply col_start he hs hb (R := fun i => G.X i l) (V := fun i => G.V i (l-1))
      (K := fun i => G.C i (l-1)) (a := -G.N) _ _ _ h
    · intro i
      simpa [left] using G.gate i (l-1)
    · rintro i (hi | hi)
      · exact (G.bounded i l (Or.inl hi)).1
      · exact (G.bounded i (l-1) (Or.inr hi)).1
    · obtain ⟨i,hi⟩ := h₁
      exact ⟨i,Or.inl hi⟩
  have lastCol (h : Thin r) :
      ∃ i, 0 < G.C i r ∧ G.X i r < 0 ∧ ∀ k, i < k → G.X k r = 0 := by
    apply col_end he hs hb (L := fun i => G.X i r) (V := fun i => G.V i r)
      (K := fun i => G.C i r) (a := G.N) _ _ h₂ h
    · intro i
      simpa [right] using G.gate i r
    · exact fun i hi => (G.bounded i r hi).2.1
  have pf : ∃ i, 0 < G.C i (l-1) := by
    by_contra! h
    obtain ⟨i,hi,_⟩ := firstCol (fun i k _ => by linarith [h i,h k])
    exact (h i).not_gt hi
  obtain ⟨a,ha'⟩ := pf
  obtain ⟨j,hj,hjr,after⟩ := lastCol (by
    intro i k h
    have := cost.triple (i := a) (j := l-1) (k := i) (l := r) (m := k) (n := r)
      (by simp; omega) (by simp; omega) (by simp [h])
    omega)
  obtain ⟨i,hi,hil,before⟩ := firstCol (by
    intro b k h
    have := cost.triple (i := j) (j := r) (k := b) (l := l-1) (m := k) (n := l-1)
      (by simp; omega) (by simp; omega) (by simp [h])
    omega)
  obtain ⟨k,hki,hk⟩ := next_defect he hs hb G before hil
  have heq : (j,r) = (k,l) := by
    by_contra h
    have := cost.triple (i := i) (j := l-1)
      (by simp; omega) (by simp) h
    omega
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  have : t = r := by omega
  subst t
  rcases lt_or_ge u i with hu | hu
  · have := before u hu
    omega
  · rcases eq_or_lt_of_le hu with rfl | h
    · omega
    · have := after u (by omega)
      omega

end Negative


/-! ## Positive slope

Sweep from southwest to northeast. A gate receives the left and bottom
edges and emits its right and top edges. In this orientation e*x-B*w is
the incoming signed sum. The fee controls its increase. -/

theorem Gate.flow (g : Gate e B s x v z w c) (he : 0 < e) :
    e*z - B*v ≤ e*x - B*w + e*c := by
  obtain ⟨d,f,hd,hf,h,rfl⟩ := g
  have h₀ := mul_nonneg he.le hd.nonneg
  have h₁ := mul_nonneg he.le (le_max_right (weight s z w) 0)
  unfold level at h
  unfold fee
  linarith only [h, h₀, h₁]

theorem Gate.free (g : Gate e B s x v z w c) (hc : c = 0) :
    s*v ≤ x ∧ s*w ≤ z ∧ e*x + B*v = e*z + B*w := by
  obtain ⟨d,f,hd,hf,h,rfl⟩ := g
  have := hd.nonneg
  have := hf.nonneg
  unfold fee at hc
  have ht : weight s x v ≤ 0 := by omega
  have hu : weight s z w ≤ 0 := by omega
  have hz : d = 0 := by omega
  have hz' : f = 0 := by omega
  refine ⟨by unfold weight at ht; omega, by unfold weight at hu; omega, ?_⟩
  simpa [level, max_eq_right ht, max_eq_right hu, hz, hz'] using h

section Positive

variable (he : 0 < e) (hB : 0 < B) (hs : 0 < s)

include he hB hs in
private theorem emitted_zero (g : Gate e B s 0 v z 0 c) (hc : c = 0) :
    z = 0 ∧ v = 0 := by
  obtain ⟨h₁,h₂,h⟩ := g.free hc
  simp only [mul_zero,zero_add,add_zero] at h₂ h
  have hv : v ≤ 0 := by
    by_contra! hn
    exact h₁.not_gt (mul_pos hs hn)
  have hz : z = 0 := by
    by_contra hn
    have := mul_pos he (show 0 < z by omega)
    have := mul_nonpos_of_nonneg_of_nonpos hB.le hv
    omega
  exact ⟨hz, (mul_eq_zero.mp (show B*v = 0 by simpa [hz] using h)).resolve_left hB.ne'⟩

include he hB hs in
private theorem single_vertical_free (g : Gate e B s 0 v z w c) (hc : c = 0) :
    w ≤ 0 := by
  obtain ⟨h₁,h₂,h⟩ := g.free hc
  by_contra! hw
  have hv : v ≤ 0 := by
    by_contra! hn
    exact h₁.not_gt (mul_pos hs hn)
  have hz := (mul_pos hs hw).trans_le h₂
  have := mul_pos he hz
  have := mul_pos hB hw
  have := mul_nonpos_of_nonneg_of_nonpos hB.le hv
  simp only [mul_zero,zero_add] at h
  omega

include he hB hs in
private theorem single_horizontal_free (g : Gate e B s x v z 0 c) (hc : c = 0) :
    0 ≤ x := by
  obtain ⟨h₁,h₂,h⟩ := g.free hc
  by_contra! hx
  have hv : v < 0 := by
    by_contra! hn
    have := mul_nonneg hs.le hn
    omega
  simp only [mul_zero,add_zero] at h₂ h
  have := mul_neg_of_pos_of_neg he hx
  have := mul_neg_of_pos_of_neg hB hv
  have := mul_nonneg he.le h₂
  omega

include he hB hs in
private theorem single_vertical_last (g : Gate e B s 0 0 0 w c) : w ≤ 0 := by
  by_contra! hw
  obtain ⟨d,f,hd,hf,h,_⟩ := g
  have ht : 0 < weight s 0 w := by simpa [weight] using mul_pos hs hw
  have hfz : f = 0 := by
    by_contra hn
    exact ht.ne' (hf.cancel hn)
  unfold level at h
  rw [hfz, max_eq_left ht.le] at h
  simp only [mul_zero,zero_add, add_zero,sub_zero] at h
  have h₀ : weight s 0 0 = 0 := by simp [weight]
  rw [h₀, max_self, zero_sub, mul_neg] at h
  have := mul_nonneg he.le hd.nonneg
  have := mul_pos hB hw
  have := mul_pos he ht
  omega

namespace Grid

variable (G : Grid e B s)

/-- Incoming horizontal, incoming vertical, and gate cost at row i
on southwest-to-northeast stage n = j-i. -/
def L (n i : ℤ) := G.X i (n+i)
def W (n i : ℤ) := G.V (i+1) (n+i)
def K (n i : ℤ) := G.C i (n+i)

theorem diagonal (n i : ℤ) :
    Gate e B s (G.L n i) (G.W (n+1) (i-1)) (G.L (n+1) i) (G.W n i) (G.K n i) := by
  unfold L W K
  rw [sub_add_cancel, show n+1+(i-1) = n+i by omega, show n+1+i = n+i+1 by omega]
  exact G.gate i (n+i)

def Used (n : ℤ) : Prop := ∃ i, G.L n i ≠ 0 ∨ G.W n i ≠ 0

private theorem used_bounds {n : ℤ} (h : G.Used n) :
    -2*G.N ≤ n ∧ n ≤ 2*G.N+1 := by
  obtain ⟨i,hi | hi⟩ := h
  · have := G.bounded i (n+i) (Or.inl hi)
    omega
  · have := G.bounded (i+1) (n+i) (Or.inr hi)
    omega

/-- At a low-cost stage the input is concentrated at one site and the
signed sum cannot exceed e. Vertical weights are nonpositive. -/
def Pulse (n : ℤ) : Prop :=
  ∃ i, (∀ k, k ≠ i → G.L n k = 0 ∧ G.W n k = 0) ∧
    G.W n i ≤ 0 ∧ e*G.L n i - B*G.W n i ≤ e

/-- If not a free stage, this must be the last stage, with a single
possible defect and all outputs zero. -/
def Next (n : ℤ) : Prop :=
  (∀ k, G.K n k = 0) ∨
    ((∀ k, G.L (n+1) k = 0 ∧ G.W (n+1) k = 0) ∧
      ∃ j, ∀ k, k ≠ j → G.K n k = 0)

include he hB hs in
private theorem concentrate {n i : ℤ}
    (east : ∀ k, k ≠ i → G.L n k = 0)
    (north : ∀ k, k ≠ i-1 → G.W n k = 0)
    (flow : e*G.L n i - B*G.W n (i-1) ≤ e)
    (test : G.Next n) : G.Pulse n := by
  have g₁ := G.diagonal n (i-1)
  rw [east _ (by omega)] at g₁
  have g₂ := G.diagonal n i
  rw [north _ (by omega)] at g₂
  have hw : G.W n (i-1) ≤ 0 := by
    rcases test with free | ⟨last,_⟩
    · exact single_vertical_free he hB hs g₁ (free _)
    · rw [(last _).2, (last _).1] at g₁
      exact single_vertical_last he hB hs g₁
  have onlyOne : G.L n i = 0 ∨ G.W n (i-1) = 0 := by
    rcases test with free | ⟨last,j,hj⟩
    · have hl := single_horizontal_free he hB hs g₂ (free _)
      by_contra! hn
      have hn₁ := mul_le_mul_of_nonneg_left (show 1 ≤ G.L n i by omega) he.le
      have hn₂ := mul_neg_of_pos_of_neg hB (show G.W n (i-1) < 0 by omega)
      simp only [mul_one] at hn₁
      omega
    · rw [(last _).2, (last _).1] at g₁ g₂
      by_cases h : i = j
      · exact Or.inr (emitted_zero he hB hs g₁.swap (hj _ (by omega))).2
      · exact Or.inl (emitted_zero he hB hs g₂.swap (hj _ h)).1
  rcases onlyOne with hl | hw'
  · refine ⟨i-1,?_,hw,?_⟩
    · intro k hk
      exact ⟨by by_cases h : k = i; simpa [h] using hl; exact east k h, north k hk⟩
    · rw [east (i-1) (by omega), ← hl]
      exact flow
  · refine ⟨i,?_,le_of_eq (north _ (by omega)),?_⟩
    · intro k hk
      refine ⟨east k hk, ?_⟩
      by_cases h : k = i-1
      · exact h ▸ hw'
      · exact north k h
    · rw [north _ (by omega), ← hw']
      exact flow

include he hB hs in
private theorem advance {n i : ℤ}
    (far : ∀ k, k ≠ i → G.L n k = 0 ∧ G.W n k = 0 ∧ G.K n k = 0)
    (flow : e*G.L n i - B*G.W n i + e*G.K n i ≤ e)
    (test : G.Next (n+1)) : G.Pulse (n+1) := by
  have spread (k : ℤ) (hk : k ≠ i) :
      G.L (n+1) k = 0 ∧ G.W (n+1) (k-1) = 0 := by
    obtain ⟨h₁,h₂,h₃⟩ := far k hk
    have g := G.diagonal n k
    rw [h₁,h₂] at g
    exact emitted_zero he hB hs g h₃
  apply concentrate he hB hs G (i := i) (fun k hk => (spread k hk).1) _
    (((G.diagonal n i).flow he).trans flow) test
  intro k hk
  simpa using (spread (k+1) (by omega)).2


private theorem unused {n : ℤ} (h : ¬ G.Used n) (i : ℤ) :
    G.L n i = 0 ∧ G.W n i = 0 := by
  constructor
  · by_contra hi
    exact h ⟨i,Or.inl hi⟩
  · by_contra hi
    exact h ⟨i,Or.inr hi⟩

private theorem span {n : ℤ} (h : G.Used n) :
    ∃ l r, l ≤ n ∧ n ≤ r ∧ ¬ G.Used (l-1) ∧ G.Used l ∧ G.Used r ∧ ¬ G.Used (r+1) := by
  obtain ⟨l,hl,hmin⟩ := first (a := -2*G.N) (P := G.Used) ⟨n,h⟩
    (fun _ h => (G.used_bounds h).1)
  obtain ⟨q,hq,hmax⟩ := first (a := -(2*G.N+1)) (P := fun j => G.Used (-j))
    ⟨-n, by simpa using h⟩ (fun j h => by have := (G.used_bounds h).2; omega)
  refine ⟨l,-q,le_of_not_gt (fun hn => hmin n hn h),?_,hmin _ (by omega),hl,hq,?_⟩
  · by_contra! hn
    exact hmax (-n) (by omega) (by simpa using h)
  · simpa [sub_eq_add_neg,add_comm] using hmax (q-1) (by omega)

include he hB hs in
private theorem initial {l : ℤ} (a : ¬ G.Used (l-1)) (b : G.Used l) :
    ∃ p, 0 < G.K (l-1) p := by
  by_contra! h
  obtain ⟨i,hi⟩ := b
  have emitted (k : ℤ) : G.L l k = 0 ∧ G.W l (k-1) = 0 := by
    have g := G.diagonal (l-1) k
    rw [sub_add_cancel, (G.unused a k).1, (G.unused a k).2] at g
    exact emitted_zero he hB hs g (le_antisymm (h k) g.nonneg)
  have h₁ := (emitted i).1
  have h₂ : G.W l i = 0 := by simpa using (emitted (i+1)).2
  exact hi.elim (fun hn => hn h₁) (fun hn => hn h₂)

include he hB hs in
private theorem terminal {r : ℤ} (a : G.Used r) (b : ¬ G.Used (r+1)) :
    ∃ q, 0 < G.K r q := by
  obtain ⟨i,hi⟩ := a
  refine ⟨i,?_⟩
  have g := G.diagonal r i
  rw [(G.unused b _).1, (G.unused b _).2] at g
  by_contra! h
  have h₁ := emitted_zero he hB hs g.swap (le_antisymm h g.nonneg)
  exact hi.elim (fun hn => hn h₁.1) (fun hn => hn h₁.2)

/- Below cost three, every used stage has at most one nonzero
input site and its incoming vertical weight is nonpositive. -/
include he hB hs in
theorem pulse_of_budget (cost : Budget G.C 2) {n : ℤ} (hn : G.Used n) :
    G.Pulse n := by
  obtain ⟨l,r,hln,hnr,ha,hb,hc,hd⟩ := G.span hn
  obtain ⟨p,hp⟩ := initial he hB hs G ha hb
  obtain ⟨q,hq⟩ := terminal he hB hs G hc hd
  have pq : (p,l-1+p) ≠ (q,r+q) := by simp; omega
  have unit : G.K (l-1) p = 1 := by
    have budget : G.K (l-1) p + G.K r q ≤ 2 := cost.pair pq
    omega
  have zero (m i : ℤ) (h₁ : m ≠ l-1 ∨ i ≠ p) (h₂ : m ≠ r ∨ i ≠ q) :
      G.K m i = 0 := by
    have bound : G.K (l-1) p + (G.K r q + G.K m i) ≤ 2 :=
      cost.triple pq (by simp; omega) (by simp; omega)
    have := (G.diagonal m i).nonneg
    omega
  have free (m : ℤ) (hm : l ≤ m) (hm' : m < r) (i : ℤ) : G.K m i = 0 :=
    zero m i (Or.inl (by omega)) (Or.inl (by omega))
  have test (m : ℤ) (hm : l ≤ m) (hm' : m ≤ r) : G.Next m := by
    rcases eq_or_lt_of_le hm' with rfl | h
    · exact Or.inr ⟨G.unused hd, q, fun i hi =>
        zero m i (Or.inl (by omega)) (Or.inr hi)⟩
    · exact Or.inl (free m hm h)
  have start : G.Pulse l := by
    have base := advance he hB hs G (n := l-1) (i := p) (by
      intro k hk
      exact ⟨(G.unused ha k).1,(G.unused ha k).2,
        zero _ _ (Or.inr hk) (Or.inl (by omega))⟩)
      (by simp [(G.unused ha p).1,(G.unused ha p).2,unit])
      (by simpa using test l le_rfl (by omega))
    simpa using base
  have induction_step : ∀ m : ℤ, l ≤ m → m ≤ r → G.Pulse m := by
    apply Int.leInduction (motive := fun m _ => m ≤ r → G.Pulse m)
    · exact fun _ => start
    · intro m hm ih hm'
      have fr := free m hm (by omega)
      obtain ⟨i,hi,_,flow⟩ := ih (by omega)
      apply advance he hB hs G (i := i) _ _ (test _ (by omega) hm')
      · intro k hk
        exact ⟨(hi k hk).1, (hi k hk).2, fr k⟩
      · simpa [fr i] using flow
  exact induction_step n hln hnr

end Grid

include he hB hs in
theorem positive_low_cost (G : Grid e B s) (cost : Budget G.C 2) :
    ∀ i j, G.V i j ≤ 0 := by
  intro i j
  have test (n k : ℤ) : G.W n k ≤ 0 := by
    by_contra! hp
    obtain ⟨t,ht,hv,_⟩ := Grid.pulse_of_budget he hB hs G cost
      (n := n) ⟨k,Or.inr hp.ne'⟩
    by_cases h : k = t
    · exact hp.not_ge (h ▸ hv)
    · exact hp.ne' (ht k h).2
  simpa [Grid.W] using test (j-(i-1)) (i-1)

end Positive


/-! ## The zero-cost case -/

theorem zero_cost (G : Grid e B s) (he : 0 < e) (hB : 0 < B)
    (hs : s ≠ 0) (hb : 0 < B+e*s) (budget : Budget G.C 0) :
    ∀ i j, G.X i j = 0 ∧ G.V i j = 0 ∧ G.C i j = 0 := by
  have free (i j : ℤ) : G.C i j = 0 :=
    le_antisymm (budget.single i j) (G.gate i j).nonneg
  intro i j
  have finish (h : ¬ (G.X i j ≠ 0 ∨ G.V i j ≠ 0)) :
      G.X i j = 0 ∧ G.V i j = 0 ∧ G.C i j = 0 := by
    push Not at h
    exact ⟨h.1,h.2,free _ _⟩
  apply finish
  intro h
  rcases lt_or_gt_of_ne hs with hs | hs
  · let On (k : ℤ) := ∃ u, G.X u (k+1) ≠ 0 ∨ G.V u k ≠ 0
    have act : ∃ k, On k := by
      rcases h with hx | hv
      · exact ⟨j-1,i,Or.inl (by simpa using hx)⟩
      · exact ⟨j,i,Or.inr hv⟩
    obtain ⟨k,hk,hmin⟩ := first (a := -G.N-1) act (by
      rintro l ⟨u,hu|hu⟩
      · have := (G.bounded u (l+1) (Or.inl hu)).2.2.1
        omega
      · have := (G.bounded u l (Or.inr hu)).2.2.1
        omega)
    have left (u : ℤ) : G.X u k = 0 := by
      by_contra hu
      exact hmin (k-1) (by omega) ⟨u,Or.inl (by simpa using hu)⟩
    obtain ⟨u,hu,_⟩ := col_start he hs hb
      (R := fun u => G.X u (k+1)) (V := fun u => G.V u k) (K := fun u => G.C u k)
      (a := -G.N) (by
        intro u
        simpa [left] using G.gate u k) (by
        rintro u (hu|hu)
        · exact (G.bounded u (k+1) (Or.inl hu)).1
        · exact (G.bounded u k (Or.inr hu)).1) hk (by simp [free])
    exact hu.ne' (free _ _)
  · have act : ∃ n, G.Used n := by
      rcases h with hx | hv
      · exact ⟨j-i,i,Or.inl (by simpa [Grid.L] using hx)⟩
      · exact ⟨j-(i-1),i-1,Or.inr (by simpa [Grid.W] using hv)⟩
    obtain ⟨n,hn⟩ := act
    obtain ⟨l,_,_,_,ha,hb',_⟩ := G.span hn
    obtain ⟨p,hp⟩ := Grid.initial he hB hs G ha hb'
    exact hp.ne' (free _ _)

theorem gate_zero (e B s : ℤ) : Gate e B s 0 0 0 0 0 := by
  have h : Slot s 0 0 0 := ⟨le_rfl,fun hn => False.elim (hn rfl)⟩
  exact ⟨0,0,h,h,rfl,by simp [fee,weight]⟩

/-! ## From a finite rectangle to the lattice

The exterior edges have pole weight zero. Extending the rectangle by
zero makes the same local gate statement true at every lattice site.
-/

def inside (m n : ℕ) (i j : ℤ) : Prop := 0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < n

instance (m n : ℕ) (i j : ℤ) : Decidable (inside m n i j) := by
  unfold inside
  infer_instance

def pad (m n : ℕ) (A : ℕ → ℕ → ℤ) (i j : ℤ) : ℤ :=
  if inside m n i j then A i.toNat j.toNat else 0

variable {m n : ℕ}

private theorem pad_nat (A : ℕ → ℕ → ℤ) {i j : ℕ} (hi : i < m) (hj : j < n) :
    pad m n A i j = A i j := by
  simp [pad,inside,hi,hj]

private theorem pad_east (A : ℕ → ℕ → ℤ)
    (h₀ : ∀ i, A i 0 = 0) (h₁ : ∀ i, A i n = 0) (i j : ℤ) :
    pad m n A i (j+1) = if inside m n i j then A i.toNat (j.toNat+1) else 0 := by
  unfold pad
  split_ifs with h h' <;> unfold inside at *
  · rw [show (j+1).toNat = j.toNat+1 by omega]
  · rw [show (j+1).toNat = 0 by omega, h₀]
  · rw [show j.toNat+1 = n by omega, h₁]
  · rfl

private theorem pad_south (A : ℕ → ℕ → ℤ)
    (h₀ : ∀ j, A 0 j = 0) (h₁ : ∀ j, A m j = 0) (i j : ℤ) :
    pad m n A (i+1) j = if inside m n i j then A (i.toNat+1) j.toNat else 0 := by
  unfold pad
  split_ifs with h h' <;> unfold inside at *
  · rw [show (i+1).toNat = i.toNat+1 by omega]
  · rw [show (i+1).toNat = 0 by omega, h₀]
  · rw [show i.toNat+1 = m by omega, h₁]
  · rfl

def cells (m n : ℕ) := range m ×ˢ range n

theorem mem_cells {i j : ℕ} : (i,j) ∈ cells m n ↔ i < m ∧ j < n := by
  simp [cells]

private theorem pad_budget (A : ℕ → ℕ → ℤ) (nn : ∀ i j, 0 ≤ pad m n A i j) :
    Budget (pad m n A) (∑ ij ∈ cells m n, A ij.1 ij.2) := by
  let f (ij : ℕ × ℕ) : ℤ × ℤ := (ij.1,ij.2)
  refine budget_of_sum ((cells m n).image f) nn ?_ ?_
  · intro i j hz
    unfold pad
    split
    · rename_i h
      unfold inside at h
      exfalso
      apply hz
      refine mem_image.mpr ⟨(i.toNat,j.toNat), mem_cells.mpr (by omega), ?_⟩
      simp [f,Int.toNat_of_nonneg h.1,Int.toNat_of_nonneg h.2.2.1]
    · rfl
  · rw [sum_image (by
      intro x _ y _ h
      simpa [f,Prod.ext_iff] using h)]
    apply le_of_eq
    apply sum_congr rfl
    rintro ⟨i,j⟩ h
    exact pad_nat A (mem_cells.mp h).1 (mem_cells.mp h).2


/-- Raw slot data on an m by n rectangle with one vanishing endpoint
coordinate. The binomial monomial has exponents (-r,s). The horizontal
and vertical pole orders are U and V, without any rescaling. The excess
orders on the two slots of each gate are d and f. -/
structure Rectangle (m n : ℕ) (r e B s : ℤ) where
  U : ℕ → ℕ → ℤ
  V : ℕ → ℕ → ℤ
  d : ℕ → ℕ → ℤ
  f : ℕ → ℕ → ℤ
  left : ∀ i, U i 0 = 0
  right : ∀ i, U i n = 0
  top : ∀ j, V 0 j = 0
  bottom : ∀ j, V m j = 0
  inp : ∀ i j, i < m → j < n → Slot s (r*U i j) (V i j) (d i j)
  out : ∀ i j, i < m → j < n → Slot s (r*U i (j+1)) (V (i+1) j) (f i j)
  eqn : ∀ i j, i < m → j < n →
    level e B s (r*U i j) (V i j) (d i j) =
    level e B s (r*U i (j+1)) (V (i+1) j) (f i j)

namespace Rectangle

variable {r : ℤ} (R : Rectangle m n r e B s)

def X (i j : ℕ) := r*R.U i j
def C (i j : ℕ) := fee s (R.X i j) (R.V i j) (R.d i j) +
    fee s (R.X i (j+1)) (R.V (i+1) j) (R.f i j)

/-- Sum D₀ in Section 6. -/
def total := ∑ ij ∈ cells m n, R.C ij.1 ij.2

def P (i j : ℕ) := max (weight s (R.X i j) (R.V i j)) 0
def Q (i j : ℕ) := max (weight s (R.X i (j+1)) (R.V (i+1) j)) 0
def M (i j : ℕ) := level e B s (R.X i j) (R.V i j) (R.d i j)

/-- The bound from multiplying the individual Schur estimates, before
using any cancellation between adjacent gates. -/
def rawDecay :=
  ∑ ij ∈ cells m n,
    decay e (e*R.X ij.1 ij.2 + B*R.V ij.1 ij.2)
      (e*R.X ij.1 (ij.2+1) + B*R.V (ij.1+1) ij.2)
      (R.M ij.1 ij.2) (R.P ij.1 ij.2) (R.Q ij.1 ij.2)
      (R.d ij.1 ij.2) (R.f ij.1 ij.2)

/-- The exponent in the slab estimate is exactly D₀. -/
theorem decay_eq_total (he : 0 < e) : R.rawDecay = R.total := by
  unfold rawDecay total
  refine Eq.trans (decay_sum (cells m n) he
    (fun ij => e*R.X ij.1 ij.2 + B*R.V ij.1 ij.2)
    (fun ij => e*R.X ij.1 (ij.2+1) + B*R.V (ij.1+1) ij.2)
    (fun ij => R.M ij.1 ij.2) (fun ij => R.P ij.1 ij.2)
    (fun ij => R.Q ij.1 ij.2) (fun ij => R.d ij.1 ij.2) (fun ij => R.f ij.1 ij.2)
    (by intros; rfl) ?_ ?_) ?_
  · rintro ⟨i,j⟩ h
    exact (R.eqn i j (mem_cells.mp h).1 (mem_cells.mp h).2).symm
  · unfold cells
    rw [sum_product, sum_product]
    exact rectangle_balance m n e B R.X R.V
      (fun i => by simp [X,R.left,R.right])
      (fun j => by simp [R.top,R.bottom])
  · apply sum_congr rfl
    rintro ⟨i,j⟩ _
    simp only [C,fee,P,Q]
    ring

/-- Zero extension of the finite rectangle without any extra gates of
positive cost. -/
def grid : Grid e B s where
  X := pad m n R.X
  V := pad m n R.V
  C := pad m n R.C
  N := ↑m + ↑n
  gate i j := by
    rw [pad_east R.X (by simp [X,R.left]) (by simp [X,R.right]),
        pad_south R.V R.top R.bottom]
    by_cases h : inside m n i j
    · simp only [pad,h]
      unfold inside at h
      have hi : i.toNat < m := by omega
      have hj : j.toNat < n := by omega
      exact ⟨_,_,R.inp _ _ hi hj, R.out _ _ hi hj, R.eqn _ _ hi hj,rfl⟩
    · simp only [pad,h]
      exact gate_zero e B s
  bounded i j h := by
    by_cases h' : inside m n i j
    · unfold inside at h'
      omega
    · simp [pad,h'] at h

theorem budget : Budget R.grid.C R.total :=
  pad_budget R.C (fun i j => (R.grid.gate i j).nonneg)

theorem grid_at {i j : ℕ} (hi : i < m) (hj : j < n) :
    R.grid.X i j = r*R.U i j ∧ R.grid.V i j = R.V i j ∧ R.grid.C i j = R.C i j :=
  ⟨pad_nat R.X hi hj,pad_nat R.V hi hj,pad_nat R.C hi hj⟩

/-- In the zero-cost case both coordinate weights and both excess
orders vanish at every cell. -/
theorem all_zero (hr : 0 < r) (he : 0 < e) (hB : 0 < B)
    (hs : s ≠ 0) (hb : 0 < B+e*s) (h : R.total ≤ 0) :
    ∀ i j, i < m → j < n → R.U i j = 0 ∧ R.V i j = 0 ∧ R.d i j = 0 ∧ R.f i j = 0 := by
  have empty := zero_cost R.grid he hB hs hb (fun S => (R.budget S).trans h)
  intro i j hi hj
  obtain ⟨hx,hv,hc⟩ := R.grid_at hi hj
  have hh := empty i j
  rw [hx,hv,hc] at hh
  refine ⟨(mul_eq_zero.mp hh.1).resolve_left hr.ne', hh.2.1, ?_⟩
  have := (R.inp i j hi hj).nonneg
  have := (R.out i j hi hj).nonneg
  unfold C fee at hh
  omega

/-- For positive slope choose vertical generators, and for negative
slope choose horizontal generators. -/
def GeneratorPole : Prop :=
  ∃ i j, i < m ∧ j < n ∧
    ((0 < s ∧ 0 < R.V i j) ∨ (s < 0 ∧ 0 < R.U i j))

/-- A pole of a chosen generator forces at least three units of cost. -/
theorem cost_of_pole (hr : 0 < r) (he : 0 < e) (hB : 0 < B)
    (hb : 0 < B+e*s) (hp : R.GeneratorPole) : 3 ≤ R.total := by
  by_contra! h
  have low : Budget R.grid.C 2 := fun S => (R.budget S).trans (by omega)
  obtain ⟨i,j,hi,hj,hpole⟩ := hp
  obtain ⟨hx,hv,_⟩ := R.grid_at hi hj
  rcases hpole with ⟨hs,hp⟩ | ⟨hs,hp⟩
  · have := positive_low_cost he hB hs R.grid low i j
    omega
  · have := negative_low_cost he hs hb R.grid low i j
    have := mul_pos hr hp
    omega

/-- Complete discrete implication for Section 6. The two geometric
inputs are the raw slab estimate and regularity at a finite center
with all weights and excess orders zero. -/
theorem orders (hr : 0 < r) (he : 0 < e) (hB : 0 < B)
    (hs : s ≠ 0) (hb : 0 < B+e*s) {ord : ℤ}
    (slab : R.rawDecay ≤ 2*(ord+1))
    (center : (∀ i j, i < m → j < n →
      R.U i j = 0 ∧ R.V i j = 0 ∧ R.d i j = 0 ∧ R.f i j = 0) → 0 ≤ ord) :
    0 ≤ ord ∧ (R.GeneratorPole → 0 < ord) := by
  rw [R.decay_eq_total he] at slab
  constructor
  · rcases le_or_gt R.total 0 with h | h
    · exact center (R.all_zero hr he hB hs hb h)
    · exact (order_of_cost slab).1 h
  · intro hp
    have := R.cost_of_pole hr he hB hb hp
    omega

end Rectangle

end ER.OneRoot

