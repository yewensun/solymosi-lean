import ER.DiscreteOrder
import Mathlib

/-!
# Contact weights for additive histories

The weights are normalized pole orders. For a bounded argument the weight
is the sum of its contacts with the distinct roots of the derivative.
At most one summand can be nonzero. The polynomial multiplier is independent
of the valuation and retains all but one copy of each critical factor.
-/

namespace Solymosi.AddWeights

noncomputable section

open Polynomial ER.DiscreteOrder
open scoped Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

def radical (p : k[X]) : k[X] :=
  ∏ a ∈ p.derivative.roots.toFinset, (X - C a)

def L (p : k[X]) : k[X] :=
  C p.derivative.leadingCoeff *
    ∏ a ∈ p.derivative.roots.toFinset, (X - C a) ^ (p.derivative.rootMultiplicity a - 1)

def W (O : ValuationSubring E) [IsDiscreteValuationRing O] (p : k[X]) (t : E) : ℤ :=
  if 0 < w O t then w O t else
    ∑ a ∈ p.derivative.roots.toFinset, w O (t - algebraMap k E a)

def M (O : ValuationSubring E) [IsDiscreteValuationRing O] (p : k[X]) (t : E) : ℤ :=
  W O p t + w O (aeval t (derivative p))

/-- A simultaneous certificate for the two elimination orders. -/
structure Data (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (p : k[X]) (t : E) : Prop where
  contact : ∃ a : k, W O p t = w O (t - algebraMap k E a)
  pole : 0 < W O p t ↔ 0 < w O t
  pole_eq : 0 < W O p t → M O p t = (p.natDegree : ℤ) * W O p t
  neg : W O p t < 0 → M O p t ≤ 2 * W O p t
  zero : W O p t = 0 → w O (aeval t (derivative p)) = 0
  bound : w O (aeval t (L p)) ≤ M O p t - 2 * W O p t
  poly_pole : 0 < w O (aeval t p) ↔ 0 < W O p t
  deriv_ne : aeval t (derivative p) ≠ 0
  L_ne : aeval t (L p) ≠ 0
  L_zero : W O p t = 0 → w O (aeval t (L p)) = 0
  boundary : (∀ a : k, w O (t - algebraMap k E a) = 0) → W O p t = 0

variable {p : k[X]} {t : E} {O : ValuationSubring E} [IsDiscreteValuationRing O]

theorem sub_ne (ht : Transcendental k t) (a : k) : t - algebraMap k E a ≠ 0 := by
  intro he
  exact X_sub_C_ne_zero a (transcendental_iff.mp ht (X - C a) (by simp [he]))

theorem radical_ne_zero (p : k[X]) : radical p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a _ => X_sub_C_ne_zero a

theorem radical_mul_L [IsAlgClosed k] [CharZero k] (hp : 2 ≤ p.natDegree) :
    radical p * L p = derivative p := by
  have hd : derivative p ≠ 0 := derivative_ne_zero.mpr (by omega)
  conv_rhs => rw [(IsAlgClosed.splits (derivative p)).eq_prod_roots,
    prod_multiset_root_eq_finset_root]
  unfold radical L
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro a ha
  have hpos := (rootMultiplicity_pos hd).mpr
    ((mem_roots hd).mp (Multiset.mem_toFinset.mp ha))
  rw [← pow_succ', Nat.sub_add_cancel hpos]

theorem L_ne_zero [CharZero k] (hp : 2 ≤ p.natDegree) : L p ≠ 0 := by
  have hd : derivative p ≠ 0 := derivative_ne_zero.mpr (by omega)
  exact mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hd))
    (Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (X_sub_C_ne_zero a))

theorem L_ne [CharZero k] (hp : 2 ≤ p.natDegree) (ht : Transcendental k t) :
    aeval t (L p) ≠ 0 := fun he => L_ne_zero hp (transcendental_iff.mp ht _ he)

theorem deriv_ne [CharZero k] (hp : 2 ≤ p.natDegree) (ht : Transcendental k t) :
    aeval t (derivative p) ≠ 0 := by
  have hd : derivative p ≠ 0 := derivative_ne_zero.mpr (by omega)
  exact fun he => hd (transcendental_iff.mp ht _ he)

theorem Data.W_zero_L (d : Data O p t) (h : W O p t = 0) :
    w O (aeval t (L p)) = 0 := d.L_zero h

theorem Data.nonpos (d : Data O p t) : W O p t ≤ 0 ↔ w O t ≤ 0 :=
  by rw [← not_lt, d.pole, not_lt]

theorem Data.M_zero (d : Data O p t) (h : W O p t = 0) : M O p t = 0 := by
  rw [M, h, d.zero h, zero_add]

end

end Solymosi.AddWeights
