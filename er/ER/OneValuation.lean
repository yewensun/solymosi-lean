import ER.OneRoot
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.Order.GroupWithZero.Canonical

/-!
# Pole weights from a discrete valuation

This file connects the field equations for the single binomial in Section 6
to the discrete rectangle in ER.OneRoot. A multiplicative mathlib valuation
with values in ℤᵐ⁰ has a positive logarithm exactly at a pole. The logarithm
is used only on nonzero slot coordinates and nonzero binomial differences.
-/

namespace ER.OneRoot.Valued

open scoped WithZero

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)
variable {r e B s : ℤ} {x y c : K}

/-- Signed pole weight. For a divisor this is minus the order of vanishing. -/
def pole (x : K) : ℤ := WithZero.log (v x)

theorem pole_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    pole v (x*y) = pole v x + pole v y := by
  unfold pole
  rw [v.map_mul, WithZero.log_mul (v.ne_zero_iff.mpr hx) (v.ne_zero_iff.mpr hy)]

theorem pole_zpow (x : K) (k : ℤ) : pole v (x^k) = k*pole v x := by
  unfold pole
  rw [map_zpow₀, WithZero.log_zpow, zsmul_eq_mul, Int.cast_id]

theorem pole_zero (hc : v c = 1) : pole v c = 0 := by simp [pole,hc]

theorem unit_of_pole_zero (hx : x ≠ 0) (h : pole v x = 0) : v x = 1 := by
  have h' := WithZero.exp_log (v.ne_zero_iff.mpr hx)
  unfold pole at h
  rw [h,WithZero.exp_zero] at h'
  exact h'.symm

theorem pole_pos_iff (x : K) : 0 < pole v x ↔ 1 < v x := by
  by_cases hx : v x = 0
  · simp [pole,hx]
  · simpa [pole] using
      (WithZero.log_lt_log (one_ne_zero : (1 : ℤᵐ⁰) ≠ 0) hx)

/-- Excess order for z-c. The ultrametric inequality makes it
nonnegative, and a strict loss requires equal valuations of z and c. -/
def excess (c z : K) : ℤ := max (pole v z) 0 - pole v (z-c)

theorem excess_law {z : K} (hc : v c = 1) (hz : z ≠ 0) (hd : z-c ≠ 0) :
    0 ≤ excess v c z ∧ (excess v c z ≠ 0 → pole v z = 0) := by
  have hc' : v c ≠ 0 := by simp [hc]
  have hz' := v.ne_zero_iff.mpr hz
  have hd' := v.ne_zero_iff.mpr hd
  rcases lt_trichotomy (v z) (v c) with h | h | h
  · have hl : pole v z < 0 := by
      simpa [pole,hc] using (WithZero.log_lt_log hz' hc').mpr h
    have hh : pole v (z-c) = 0 := pole_zero v ((v.map_sub_eq_of_lt_right h).trans hc)
    simp [excess, max_eq_right hl.le, hh]
  · have hu := pole_zero v (h.trans hc)
    have ht : v (z-c) ≤ v c := by simpa [h] using v.map_sub z c
    have hh : pole v (z-c) ≤ 0 := by
      simpa [pole,hc] using (WithZero.log_le_log hd' hc').mpr ht
    unfold excess
    omega
  · have hl : 0 < pole v z := by
      simpa [pole,hc] using (WithZero.log_lt_log hc' hz').mpr h
    have hh : pole v (z-c) = pole v z := by
      unfold pole
      rw [v.map_sub_eq_of_lt_left h]
    simp [excess,max_eq_left hl.le,hh]

/-- The monomial and the polynomial on the torus. Signed exponents
allow one formula to cover both possible slopes. -/
def monomial (r s : ℤ) (x y : K) : K := x^(-r)*y^s

def binomial (r e B s : ℤ) (c x y : K) : K :=
  x^(e*r)*y^B*(monomial r s x y-c)^e

theorem pole_monomial (r s : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    pole v (monomial r s x y) = weight s (r*pole v x) (pole v y) := by
  unfold monomial weight
  rw [pole_mul v (zpow_ne_zero _ hx) (zpow_ne_zero _ hy), pole_zpow, pole_zpow]
  ring

theorem nonzero_slot (hr : 0 < r) (he : 0 < e) (hB : 0 < B)
    (hn : binomial r e B s c x y ≠ 0) :
    x ≠ 0 ∧ y ≠ 0 ∧ monomial r s x y-c ≠ 0 := by
  unfold binomial at hn
  refine ⟨?_,?_,?_⟩
  · intro hx
    exact hn (by rw [hx,zero_zpow _ (mul_pos he hr).ne',zero_mul,zero_mul])
  · intro hy
    exact hn (by rw [hy,zero_zpow _ hB.ne',mul_zero,zero_mul])
  · intro hd
    exact hn (by rw [hd,zero_zpow _ he.ne',mul_zero])

/-- Construction of both slot constraints and the actual polynomial
pole order from one nonzero polynomial value. -/
theorem slot (hr : 0 < r) (he : 0 < e) (hB : 0 < B)
    (hc : v c = 1) (hn : binomial r e B s c x y ≠ 0) :
    Slot s (r*pole v x) (pole v y) (excess v c (monomial r s x y)) ∧
    level e B s (r*pole v x) (pole v y) (excess v c (monomial r s x y)) =
      pole v (binomial r e B s c x y) := by
  obtain ⟨hx,hy,hd⟩ := nonzero_slot hr he hB hn
  have hm : monomial r s x y ≠ 0 := mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hy)
  obtain ⟨ha,hb⟩ := excess_law v hc hm hd
  constructor
  · exact ⟨ha, fun h => (pole_monomial v r s hx hy).symm.trans (hb h)⟩
  · unfold level binomial excess
    rw [pole_mul v (mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hy)) (zpow_ne_zero _ hd),
      pole_mul v (zpow_ne_zero _ hx) (zpow_ne_zero _ hy),
      pole_zpow, pole_zpow, pole_zpow, pole_monomial v r s hx hy]
    ring


/-- A grid over the field, in the chart with nonzero values and
valuation-one boundary coordinates. Unused coordinates of the arrays
can be set to one. No valuation conditions are imposed in the interior. -/
structure Collision (m n : ℕ) (r e B s : ℤ) (c : K) where
  X : ℕ → ℕ → K
  Y : ℕ → ℕ → K
  hr : 0 < r
  he : 0 < e
  hB : 0 < B
  hs : s ≠ 0
  hb : 0 < B + e*s
  coeff : v c = 1
  left : ∀ i, v (X i 0) = 1
  right : ∀ i, v (X i n) = 1
  top : ∀ j, v (Y 0 j) = 1
  bottom : ∀ j, v (Y m j) = 1
  nonzero : ∀ i j, i < m → j < n → binomial r e B s c (X i j) (Y i j) ≠ 0
  eqn : ∀ i j, i < m → j < n →
    binomial r e B s c (X i j) (Y i j) =
    binomial r e B s c (X i (j+1)) (Y (i+1) j)

namespace Collision

variable {v : Valuation K ℤᵐ⁰} {m n : ℕ} (R : Collision v m n r e B s c)

theorem nonzero_out (i j : ℕ) (hi : i < m) (hj : j < n) :
    binomial r e B s c (R.X i (j+1)) (R.Y (i+1) j) ≠ 0 := by
  rw [← R.eqn i j hi hj]
  exact R.nonzero i j hi hj

/-- The integer rectangle associated with the valuation. Its equal-level
identities are consequences of the original equations over K. -/
def rectangle : Rectangle m n r e B s where
  U i j := pole v (R.X i j)
  V i j := pole v (R.Y i j)
  d i j := excess v c (monomial r s (R.X i j) (R.Y i j))
  f i j := excess v c (monomial r s (R.X i (j+1)) (R.Y (i+1) j))
  left i := pole_zero v (R.left i)
  right i := pole_zero v (R.right i)
  top j := pole_zero v (R.top j)
  bottom j := pole_zero v (R.bottom j)
  inp i j hi hj := (slot v R.hr R.he R.hB R.coeff (R.nonzero i j hi hj)).1
  out i j hi hj := (slot v R.hr R.he R.hB R.coeff (R.nonzero_out i j hi hj)).1
  eqn i j hi hj := by
    rw [(slot v R.hr R.he R.hB R.coeff (R.nonzero i j hi hj)).2,
        (slot v R.hr R.he R.hB R.coeff (R.nonzero_out i j hi hj)).2,
        R.eqn i j hi hj]

/-- A pole of one of the coordinate generators on the field grid. -/
def HasPole : Prop :=
  ∃ i j, i < m ∧ j < n ∧
    ((0 < s ∧ 1 < v (R.Y i j)) ∨ (s < 0 ∧ 1 < v (R.X i j)))

theorem pole_iff : R.HasPole ↔ R.rectangle.GeneratorPole := by
  simp only [HasPole,Rectangle.GeneratorPole,rectangle,pole_pos_iff]

/-- This estimate uses no slab bound and no regularity hypothesis. -/
theorem cost_of_pole (h : R.HasPole) : 3 ≤ R.rectangle.total :=
  R.rectangle.cost_of_pole R.hr R.he R.hB R.hb (R.pole_iff.mp h)

/-- All edge coordinates and both binomial differences have valuation one.
This describes the center where geometric regularity is used. -/
def AllUnits : Prop :=
  ∀ i j, i < m → j < n →
    v (R.X i j) = 1 ∧ v (R.Y i j) = 1 ∧
    v (R.X i (j+1)) = 1 ∧ v (R.Y (i+1) j) = 1 ∧
    v (monomial r s (R.X i j) (R.Y i j) - c) = 1 ∧
    v (monomial r s (R.X i (j+1)) (R.Y (i+1) j) - c) = 1

private theorem diff_unit (hx : v x = 1) (hy : v y = 1)
    (h : monomial r s x y - c ≠ 0) (hd : excess v c (monomial r s x y) = 0) :
    v (monomial r s x y - c) = 1 := by
  have hx' : x ≠ 0 := v.ne_zero_iff.mp (by simp [hx])
  have hy' : y ≠ 0 := v.ne_zero_iff.mp (by simp [hy])
  unfold excess at hd
  rw [pole_monomial v r s hx' hy',pole_zero v hx,pole_zero v hy] at hd
  apply unit_of_pole_zero v h
  simpa [weight] using hd

/-- This implication is purely valuative. -/
theorem all_units (h : R.rectangle.total ≤ 0) : R.AllUnits := by
  have zero := R.rectangle.all_zero R.hr R.he R.hB R.hs R.hb h
  have inputs (i j : ℕ) (hi : i < m) (hj : j < n) :
      v (R.X i j) = 1 ∧ v (R.Y i j) = 1 := by
    obtain ⟨hx,hy,_⟩ := nonzero_slot R.hr R.he R.hB (R.nonzero i j hi hj)
    exact ⟨unit_of_pole_zero v hx (zero i j hi hj).1,
           unit_of_pole_zero v hy (zero i j hi hj).2.1⟩
  intro i j hi hj
  obtain ⟨hl,ht⟩ := inputs i j hi hj
  have hr : v (R.X i (j+1)) = 1 := by
    rcases eq_or_lt_of_le (show j+1 ≤ n by omega) with h | h
    · rw [h,R.right]
    · exact (inputs i (j+1) hi h).1
  have hb : v (R.Y (i+1) j) = 1 := by
    rcases eq_or_lt_of_le (show i+1 ≤ m by omega) with h | h
    · rw [h,R.bottom]
    · exact (inputs (i+1) j h hj).2
  have h₁ := (nonzero_slot R.hr R.he R.hB (R.nonzero i j hi hj)).2.2
  have h₂ := (nonzero_slot R.hr R.he R.hB (R.nonzero_out i j hi hj)).2.2
  exact ⟨hl,ht,hr,hb,diff_unit hl ht h₁ (zero i j hi hj).2.2.1,
    diff_unit hr hb h₂ (zero i j hi hj).2.2.2⟩

/-- Field-level version of the single-binomial order argument. The
geometric hypotheses are the raw volume bound and regularity where the
slot coordinates and binomial differences are units. -/
theorem orders {ord : ℤ} (slab : R.rectangle.rawDecay ≤ 2*(ord+1))
    (center : R.AllUnits → 0 ≤ ord) :
    0 ≤ ord ∧ (R.HasPole → 0 < ord) := by
  rw [R.rectangle.decay_eq_total R.he] at slab
  constructor
  · rcases le_or_gt R.rectangle.total 0 with h | h
    · exact center (R.all_units h)
    · exact (order_of_cost slab).1 h
  · intro hp
    have := R.cost_of_pole hp
    omega

end Collision

end ER.OneRoot.Valued

