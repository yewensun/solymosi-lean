import Mathlib

/-!
# Smooth lifting with one series parameter

The parameter is the variable `none`. A right inverse for the Jacobian on the
remaining variables suffices, including for systems with extra variables.
The construction lifts one coefficient at a time with the same Jacobian.
-/

noncomputable section

namespace ER.SeriesLift

open MvPolynomial
open PowerSeries (constantCoeff coeff)

variable {k S ι σ : Type*} [CommRing k] [CommRing S] [Algebra k S]

/-- The Jacobian on the variable columns at parameter zero. -/
def jacobian (P : σ → MvPolynomial (Option ι) k) (x : ι → S) : Matrix σ ι S :=
  Matrix.of fun i j => aeval (fun l => Option.elim l 0 x) (pderiv (some j) (P i))

@[simp]
theorem jacobian_apply (P : σ → MvPolynomial (Option ι) k) (x : ι → S) (i : σ) (j : ι) :
    jacobian P x i j = aeval (fun l => Option.elim l 0 x) (pderiv (some j) (P i)) :=
  rfl

theorem constantCoeff_aeval {z : ι → PowerSeries S} {x : ι → S}
    (hz : ∀ i, constantCoeff (z i) = x i) (p : MvPolynomial ι k) :
    constantCoeff (aeval z p) = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [PowerSeries.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X, hz, map_mul, aeval_X]

/-- Taylor's formula for an increment divisible by a positive power of the parameter.
The constant coefficient of the divided difference is the directional derivative. -/
theorem difference [Fintype ι] {n : ℕ} (hn : 0 < n)
    {z w d : ι → PowerSeries S} {x : ι → S}
    (hz : ∀ i, constantCoeff (z i) = x i)
    (hw : ∀ i, w i - z i = PowerSeries.X ^ n * d i) (p : MvPolynomial ι k) :
    ∃ q : PowerSeries S, aeval w p - aeval z p = PowerSeries.X ^ n * q ∧
      constantCoeff q = ∑ i, aeval x (pderiv i p) * constantCoeff (d i) := by
  classical
  have hw₀ (i : ι) : constantCoeff (w i) = x i := by
    rw [← sub_add_cancel (w i) (z i), hw, map_add, map_mul, map_pow, hz,
      PowerSeries.constantCoeff_X, zero_pow hn.ne', zero_mul, zero_add]
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp, by simp⟩
  | add p r hp hr =>
    obtain ⟨q, hq, cq⟩ := hp
    obtain ⟨s, hs, cs⟩ := hr
    refine ⟨q + s, ?_, ?_⟩
    · rw [map_add, map_add, add_sub_add_comm, hq, hs, mul_add]
    · simp only [map_add, cq, cs, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    obtain ⟨q, hq, cq⟩ := hp
    refine ⟨q * w j + aeval z p * d j, ?_, ?_⟩
    · rw [map_mul, map_mul, aeval_X, aeval_X, mul_add, ← mul_assoc, ← hq,
        mul_left_comm (PowerSeries.X ^ n) (aeval z p), ← hw]
      ring
    · rw [map_add, map_mul, map_mul, hw₀, cq, constantCoeff_aeval hz]
      simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib,
        Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [pderiv_X_of_ne hij.symm]
        · simp

theorem aeval_congr {n : ℕ} {z w : ι → PowerSeries S}
    (h : ∀ i, ∀ m < n, coeff m (z i) = coeff m (w i)) (p : MvPolynomial ι k) :
    ∀ m < n, coeff m (aeval z p) = coeff m (aeval w p) := by
  have hd : PowerSeries.X ^ n ∣ aeval z p - aeval w p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      have hi : PowerSeries.X ^ n ∣ z i - w i := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro m hm
        rw [map_sub, h i m hm, sub_self]
      rw [map_mul, map_mul, aeval_X, aeval_X, show aeval z p * z i - aeval w p * w i =
        (aeval z p - aeval w p) * z i + aeval w p * (z i - w i) by ring]
      exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hi _)
  intro m hm
  have hm' := PowerSeries.X_pow_dvd_iff.mp hd m hm
  rwa [map_sub, sub_eq_zero] at hm'

private def tuple (z : ι → PowerSeries S) (i : Option ι) : PowerSeries S :=
  i.elim PowerSeries.X z

private theorem tuple_zero {z : ι → PowerSeries S} {x : ι → S}
    (hz : ∀ j, constantCoeff (z j) = x j) (j : Option ι) :
    constantCoeff (tuple z j) = j.elim 0 x := by
  cases j with
  | none => exact PowerSeries.constantCoeff_X
  | some i => exact hz i

variable [Fintype ι]

/-- The precise effect of a new coefficient at positive order on each equation. -/
theorem coeff_corrected (P : σ → MvPolynomial (Option ι) k) {x : ι → S}
    {z : ι → PowerSeries S} (hz : ∀ i, constantCoeff (z i) = x i)
    {n : ℕ} (hn : 0 < n) (d : ι → S) (i : σ) :
    coeff n (aeval (fun l => Option.elim l PowerSeries.X
      (fun j => z j + PowerSeries.X ^ n * PowerSeries.C (d j))) (P i)) -
    coeff n (aeval (fun l => Option.elim l PowerSeries.X z) (P i)) =
      (jacobian P x).mulVec d i := by
  let w := fun j => z j + PowerSeries.X ^ n * PowerSeries.C (d j)
  let D : Option ι → PowerSeries S := fun j => j.elim 0 (fun i => PowerSeries.C (d i))
  have hw (j : Option ι) : tuple w j - tuple z j = PowerSeries.X ^ n * D j := by
    cases j <;> simp [w, tuple, D]
  obtain ⟨q, hq, cq⟩ := difference hn (tuple_zero hz) hw (P i)
  change coeff n (aeval (tuple w) (P i)) - coeff n (aeval (tuple z) (P i)) = _
  rw [← map_sub, hq, PowerSeries.coeff_X_pow_mul', ite_eq_left (le_refl _),
    Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, cq, Fintype.sum_option]
  simp [D, Matrix.mulVec, dotProduct]

/-- Lift a smooth solution at parameter zero to a formal solution with parameter `X`.
Only the variable columns need span the equation space. -/
theorem lift (P : σ → MvPolynomial (Option ι) k) (x : ι → S)
    (hx : ∀ i, aeval (fun j => Option.elim j 0 x) (P i) = 0)
    (hsurj : Function.Surjective (jacobian P x).mulVec) :
    ∃ z : ι → PowerSeries S, (∀ j, constantCoeff (z j) = x j) ∧
      ∀ i, aeval (fun j => Option.elim j PowerSeries.X z) (P i) = 0 := by
  let delta (n : ℕ) (v : ι → PowerSeries S) : ι → S :=
    Function.surjInv hsurj (fun i => -coeff n (aeval (tuple v) (P i)))
  let u : ℕ → ι → PowerSeries S :=
    Nat.rec (motive := fun _ => ι → PowerSeries S)
      (fun j => PowerSeries.C (x j))
      (fun n v j => v j + PowerSeries.X ^ (n + 1) * PowerSeries.C (delta (n + 1) v j))
  have u_zero (j : ι) : u 0 j = PowerSeries.C (x j) := rfl
  have u_succ (n : ℕ) (j : ι) : u (n + 1) j = u n j +
      PowerSeries.X ^ (n + 1) * PowerSeries.C (delta (n + 1) (u n) j) := rfl
  have stable (m n : ℕ) (hmn : m ≤ n) (j : ι) : coeff m (u n j) = coeff m (u m j) := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      rw [u_succ, map_add, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega), add_zero, ih]
  have init (n : ℕ) (j : ι) : constantCoeff (u n j) = x j := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, stable 0 n (Nat.zero_le n),
      u_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C]
  have solved (n : ℕ) (i : σ) : coeff n (aeval (tuple (u n)) (P i)) = 0 := by
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_aeval (tuple_zero (init 0)), hx]
    | succ n =>
      have h := coeff_corrected P (init n) (Nat.succ_pos n) (delta (n + 1) (u n)) i
      change coeff (n + 1) (aeval (tuple (u (n + 1))) (P i)) -
        coeff (n + 1) (aeval (tuple (u n)) (P i)) = _ at h
      rw [show (jacobian P x).mulVec (delta (n + 1) (u n)) =
        (fun l => -coeff (n + 1) (aeval (tuple (u n)) (P l))) from
          Function.surjInv_eq hsurj _, sub_eq_iff_eq_add, neg_add_cancel] at h
      exact h
  let z (j : ι) := PowerSeries.mk fun n => coeff n (u n j)
  refine ⟨z, ?_, ?_⟩
  · intro j
    change constantCoeff (PowerSeries.mk fun n => coeff n (u n j)) = _
    rw [PowerSeries.constantCoeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply, init]
  · intro i
    refine PowerSeries.ext fun n => ?_
    have hl (j : Option ι) (m : ℕ) (hm : m < n + 1) :
        coeff m (tuple z j) = coeff m (tuple (u n) j) := by
      cases j with
      | none => rfl
      | some j =>
        change coeff m (PowerSeries.mk fun l => coeff l (u l j)) = coeff m (u n j)
        rw [PowerSeries.coeff_mk, stable m n (by omega)]
    change coeff n (aeval (tuple z) (P i)) = _
    rw [aeval_congr hl (P i) n (Nat.lt_succ_self n), solved, map_zero]

variable [Fintype σ] [DecidableEq σ]

/-- A unit maximal row minor gives surjectivity, including for rectangular matrices. -/
theorem surjective_of_unit_minor (A : Matrix σ ι S) (p : σ → ι)
    (hdet : IsUnit (A.submatrix id p).det) : Function.Surjective A.mulVec := by
  classical
  have h : Function.Surjective (A.submatrix id p).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hdet)
  intro y
  obtain ⟨v, rfl⟩ := h y
  refine ⟨fun j => ∑ i ∈ Finset.univ with p i = j, v i, ?_⟩
  ext l
  change (∑ j, A l j * ∑ i ∈ Finset.univ with p i = j, v i) = ∑ i, A l (p i) * v i
  rw [← Finset.sum_fiberwise Finset.univ p (fun i => A l (p i) * v i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- Over a field a nonzero maximal minor suffices to lift the system. -/
theorem lift_of_minor {L : Type*} [Field L] [Algebra k L]
    (P : σ → MvPolynomial (Option ι) k) (x : ι → L)
    (hx : ∀ i, aeval (fun j => Option.elim j 0 x) (P i) = 0)
    (p : σ → ι) (hdet : ((jacobian P x).submatrix id p).det ≠ 0) :
    ∃ z : ι → PowerSeries L, (∀ j, constantCoeff (z j) = x j) ∧
      ∀ i, aeval (fun j => Option.elim j PowerSeries.X z) (P i) = 0 :=
  lift P x hx (surjective_of_unit_minor _ p (isUnit_iff_ne_zero.mpr hdet))

end ER.SeriesLift
