import ER.AltCost
import ER.AltWeight
import ER.AltPowers
import ER.ChronoWeights
import ER.VertexProjection

/-!
# The alternating multiplier and the two sweeps

A slot has equation A + U^r. The logarithms of A and U give weights
(r-1)w(U) - w(A) and -w(U), respectively. Subtracting the weight of
U^(r-2) from the larger one gives the negative of the slot loss.
-/

noncomputable section
namespace ER.Alternating.Grid.Layout

open MvPolynomial Program DiscreteOrder

variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)
variable {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E]
variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
variable {r : ℕ → ℕ} {x : Vertex a b m → E}

/-- The path used by the input slot for true and the output slot for false. -/
def slotPath (i : Fin m) (t : Bool) : Index s :=
  if t then left K (D.e i).val else right K (D.e i).val

def slotMultiplier (r : ℕ → ℕ) (x : Vertex a b m → E) (i : Fin m) (t : Bool) : E :=
  let j := (D.e i).val.1.2
  D.extend x (D.slotPath i t,j+1) ^ (r j - 2)

def multiplier (r : ℕ → ℕ) (x : Vertex a b m → E) : E :=
  ∏ i, D.slotMultiplier r x i true * D.slotMultiplier r x i false

private theorem nonzero_extension (hn : ∀ v, x v ≠ 0) (p : Raw s) :
    D.extend x p ≠ 0 := by
  by_cases h : ∃ v, D.v v = p
  · obtain ⟨v,rfl⟩ := h
    rw [extend_v]
    exact hn _
  rw [extend,Function.extend_apply' _ _ _ h]
  exact one_ne_zero

private theorem slot_ne (hn : ∀ v, x v ≠ 0) (i : Fin m) (t : Bool) :
    D.slotMultiplier r x i t ≠ 0 :=
  pow_ne_zero _ (D.nonzero_extension hn _)

theorem multiplier_ne_zero (hn : ∀ v, x v ≠ 0) : D.multiplier r x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (D.slot_ne hn i true) (D.slot_ne hn i false)

private theorem multiplier_weight (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (hn : ∀ v, x v ≠ 0) :
    w O (D.multiplier r x) =
      ∑ i, (w O (D.slotMultiplier r x i true) + w O (D.slotMultiplier r x i false)) := by
  rw [multiplier,w_prod O _ _ (fun i _ => mul_ne_zero (D.slot_ne hn i true) (D.slot_ne hn i false))]
  exact Finset.sum_congr rfl fun i _ => w_mul O (D.slot_ne hn i true) (D.slot_ne hn i false)

/-- The order on the X and Y wires can switch the two coordinates of the path. -/
theorem pair_slot (x : Vertex a b m → E) (i : Fin m) (t : Bool) :
    D.g.pairAt (D.g.trajectory x) i t =
      let j := (D.e i).val.1.2
      let A := D.extend x (D.slotPath i t,j)
      let U := D.extend x (D.slotPath i t,j+1)
      if j % 2 = 0 then ![A,U] else ![U,A] := by
  have hi := D.extend_v x (D.g.inX i)
  have hj := D.extend_v x (D.g.inY i)
  have ho := D.extend_v x (outX i)
  have hp := D.extend_v x (outY i)
  rw [D.xIn] at hi
  rw [D.yIn] at hj
  rw [D.xOut] at ho
  rw [D.yOut] at hp
  by_cases h : (D.e i).val.1.2 % 2 = 0 <;>
    simp [Grid.xIn,Grid.yIn,Grid.xOut,Grid.yOut,h] at hi hj ho hp <;>
    cases t <;> simp [pairAt,newX,newY,slotPath,h,hi,hj,ho,hp]

omit [CharZero k] in
private theorem nat_weight (hk : ∀ t : k, algebraMap k E t ∈ O) (n : ℕ) :
    w O (n : E) = 0 := by
  simpa only [map_natCast] using w_const O hk (n : k)

private theorem nat_ne (k : Type) [Field k] [CharZero k] [Algebra k E] {n : ℕ}
    (hn : 2 ≤ n) : (n : E) ≠ 0 := by
  rw [← map_natCast (algebraMap k E)]
  exact (map_ne_zero_iff _ (algebraMap k E).injective).mpr
    (Nat.cast_ne_zero.mpr (by omega))

omit [CharZero k] in
private theorem achieved (i : Fin m) (t : Bool) (P : MvPolynomial (Fin 2) k)
    {v : E} (hv : v ≠ 0)
    (he : D.g.chronoFactor (D.powers k r i) (D.g.trajectory x) t i P = v ∨
      D.g.chronoFactor (D.powers k r i) (D.g.trajectory x) t i P = -v) :
    D.g.ChronoAttained (D.powers k r i) (D.g.trajectory x) O t i (w O v) := by
  refine ⟨P,?_⟩
  rcases he with he | he <;> simp [he,hv]

private theorem slot_bound (hr : ∀ i < L, 2 ≤ r i)
    (hn : ∀ v, x v ≠ 0) (hk : ∀ t : k, algebraMap k E t ∈ O) (i : Fin m) (t : Bool) :
    D.g.ChronoAttained (D.powers k r i) (D.g.trajectory x) O t i
      (w O (D.slotMultiplier r x i t) -
        slotLoss r (D.weight O x) (D.slotPath i t) (D.e i).val.1.2) := by
  let j := (D.e i).val.1.2
  let A := D.extend x (D.slotPath i t,j)
  let U := D.extend x (D.slotPath i t,j+1)
  have hA : A ≠ 0 := D.nonzero_extension hn _
  have hU : U ≠ 0 := D.nonzero_extension hn _
  have hrj : 2 ≤ r j := hr _ (mem_gates.mp (D.e i).property).2.1
  have hr0 : (r j : E) ≠ 0 := nat_ne k hrj
  let B := (r j : E) * U ^ (r j - 1)
  have hB : B ≠ 0 := mul_ne_zero hr0 (pow_ne_zero _ hU)
  have h₁ : D.g.ChronoAttained (D.powers k r i) (D.g.trajectory x) O t i (w O (B/A)) := by
    apply D.achieved i t (if j % 2 = 0 then X 0 else X 1) (div_ne_zero hB hA)
    rw [chronoFactor,D.pair_slot]
    by_cases h : (D.e i).val.1.2 % 2 = 0 <;> simp [powers,A,B,U,j,h,neg_div]
  have h₂ : D.g.ChronoAttained (D.powers k r i) (D.g.trajectory x) O t i (w O (1/U)) := by
    apply D.achieved i t (if j % 2 = 0 then X 1 else X 0) (div_ne_zero one_ne_zero hU)
    rw [chronoFactor,D.pair_slot]
    by_cases h : (D.e i).val.1.2 % 2 = 0 <;> simp [powers,U,j,h,neg_div]
  rw [w_div O hB hA,show w O B = ((r j : ℤ)-1) * w O U from by
    unfold B
    rw [w_mul O hr0 (pow_ne_zero _ hU),nat_weight hk,w_pow,
      Nat.cast_sub (by omega : 1 ≤ r j),Nat.cast_one,zero_add]] at h₁
  rw [w_div O one_ne_zero hU,w_one,zero_sub] at h₂
  change D.g.ChronoAttained _ _ _ _ _
    (w O (U^(r j - 2)) - min (((r j : ℤ)-1)*w O U) (w O A - w O U))
  rw [w_pow,Nat.cast_sub hrj,Nat.cast_ofNat]
  rcases le_total (((r j : ℤ)-1)*w O U) (w O A - w O U) with h | h
  · rw [min_eq_left h]
    convert h₂ using 1
    ring
  · rw [min_eq_right h]
    convert h₁ using 1
    ring

/-- Select the best of the two logarithmic coordinate derivatives at each
slot. The multiplier accounts for the full discrepancy from the path loss. -/
theorem estimate (hr : ∀ i < L, 2 ≤ r i) (hn : ∀ v, x v ≠ 0)
    (hk : ∀ t : k, algebraMap k E t ∈ O) :
    ∃ C : Fin m → Bool → ℤ,
      (∀ i t, D.g.ChronoAttained (D.powers k r i) (D.g.trajectory x) O t i (C i t)) ∧
      (∑ i, (C i true + C i false)) - w O (D.multiplier r x) = -D.loss r (D.weight O x) := by
  refine ⟨_,D.slot_bound hr hn hk,?_⟩
  rw [D.multiplier_weight O hn, ← Finset.sum_sub_distrib, loss, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [slotPath,Bool.false_eq_true,↓reduceIte]
  ring

/-- At a place with all vertex coordinates units, the multiplier and the
output derivatives used in the sampling normalizer have weight zero. -/
theorem estimate_units (hr : ∀ i < L, 2 ≤ r i) (hn : ∀ v, x v ≠ 0)
    (hk : ∀ t : k, algebraMap k E t ∈ O) (hu : ∀ v, w O (x v) = 0) :
    w O (D.multiplier r x) = 0 ∧
      ∀ i, w O (aeval ![x (outX i),x (outY i)] (pderiv 1 (D.powers k r i))) = 0 := by
  constructor
  · have he (p : Raw s) : w O (D.extend x p) = 0 := by
      by_cases hp : ∃ v, D.v v = p
      · obtain ⟨v,rfl⟩ := hp
        rw [extend_v,hu]
      exact D.weight_zero O x hp
    rw [D.multiplier_weight O hn]
    simp [slotMultiplier,w_pow,he]
  · intro i
    have h0 : (r (D.e i).val.1.2 : E) ≠ 0 :=
      nat_ne k (hr _ (mem_gates.mp (D.e i).property).2.1)
    unfold powers
    dsimp only
    split
    · simp only [map_add, pderiv_pow, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        pderiv_X_self, zero_add, mul_one, map_mul, map_pow, map_natCast,
        aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [w_mul O h0 (pow_ne_zero _ (hn _)),nat_weight hk,w_pow,hu]
      simp
    · simp

end ER.Alternating.Grid.Layout
