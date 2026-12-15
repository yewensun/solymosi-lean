import ER.SeparatedFlow

/-!
# A pure power from an invariant polynomial

An invariant f of degree d has a linear derivative G at order d-1.
Writing H = G', the quotient G^d/H^(d-1) is an invariant of the same
degree as f. If f admits no nonlinear decomposition over the constants,
the invariant-ring lemma makes f an affine expression in that quotient.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {D : Derivation K L L} {A f g : L[X]}

/-- Indecomposability of an invariant makes its degree minimal. -/
theorem invariant_minimal (hD : ∀ z : L, D z = 0 → z ∈ Set.range (algebraMap K L))
    (hA : A.natDegree ≤ 1) (hf : flow D A f = 0) (hd : f.natDegree ≠ 0)
    (hi : ∀ (p : K[X]) (R : L[X]), f = aeval R p → p.natDegree ≤ 1)
    (g : L[X]) (hg : flow D A g = 0) (hg0 : g.natDegree ≠ 0) :
    f.natDegree ≤ g.natDegree := by
  classical
  have hex : ∃ n : ℕ, ∃ R : L[X], flow D A R = 0 ∧ R.natDegree ≠ 0 ∧ R.natDegree = n :=
    ⟨_,f,hf,hd,rfl⟩
  obtain ⟨R,hR,hn,he⟩ := Nat.find_spec hex
  have hmin (q : L[X]) (hq : flow D A q = 0) (h : q.natDegree ≠ 0) :
      R.natDegree ≤ q.natDegree := he.trans_le (Nat.find_min' hex ⟨q,hq,h,rfl⟩)
  obtain ⟨p,hp⟩ := invariant_generated hD hA hR hn hmin hf
  have hdeg := hi _ _ hp
  apply le_trans _ (hmin g hg hg0)
  rw [hp, eq_X_add_C_of_natDegree_le_one hdeg, map_add, map_mul, aeval_X, aeval_C, aeval_C]
  change (C (algebraMap K L (p.coeff 1)) * R + C (algebraMap K L (p.coeff 0))).natDegree ≤ _
  rw [natDegree_add_C]
  exact natDegree_C_mul_le _ _

theorem derivative_flow (D : Derivation K L L) (A f : L[X]) :
    flow D A (derivative f) =
      derivative (flow D A f) + derivative A * derivative f := by
  simp only [flow, coeffD_derivative, map_sub, derivative_mul]
  ring

theorem iterate_flow (hA : A.natDegree ≤ 1) (hf : flow D A f = 0) (n : ℕ) :
    flow D A (derivative^[n] f) =
      n * derivative A * (derivative^[n] f) := by
  induction n with
  | zero => simp [hf]
  | succ n ih =>
    have hAA : derivative (derivative A) = 0 := by
      rw [eq_X_add_C_of_natDegree_le_one hA]
      simp
    rw [Function.iterate_succ_apply', derivative_flow, ih, derivative_mul,
      derivative_natCast_mul, hAA, Nat.cast_succ]
    ring

theorem power_flow {B : L[X]} (hf : flow D A f = B * f) (n : ℕ) :
    flow D A (f ^ n) = n * B * f ^ n := by
  induction n with
  | zero => simp [flow, Derivation.map_one_eq_zero]
  | succ n ih =>
    rw [pow_succ, flow_mul, ih, hf, Nat.cast_succ]
    ring

variable [CharZero L]

/-- The normalized power of the last nonconstant derivative is invariant. -/
theorem pure_power_invariant (hA : A.natDegree ≤ 1) (hf : flow D A f = 0)
    (hd : f.natDegree ≠ 0) :
    ∃ (b : L) (G : L[X]), flow D A (C b * G ^ f.natDegree) = 0 ∧
      (C b * G ^ f.natDegree).natDegree = f.natDegree := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hd
  let G := derivative^[n] f
  have hd' (m : ℕ) : (derivative^[m] f).natDegree = f.natDegree - m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', natDegree_derivative, ih]
      omega
  have hg : G.natDegree = 1 := by rw [show G = _ from rfl,hd']; omega
  have hH : derivative G = C G.leadingCoeff := by
    rw [← coeff_natDegree, hg, eq_X_add_C_of_natDegree_le_one hg.le]
    simp
  have hc : G.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (fun h => by rw [h,natDegree_zero] at hg; omega)
  let b := (G.leadingCoeff ^ n)⁻¹
  let R := C b * G ^ f.natDegree
  have he : (derivative G) ^ n * R = G ^ (n+1) := by
    unfold R b
    rw [hH, ← map_pow, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hc),
      map_one, one_mul, hn]
  have h₁ : flow D A G = n * derivative A * G := iterate_flow hA hf n
  have h₂ : flow D A (derivative G) = ((n+1 : ℕ) : L[X]) * derivative A * derivative G := by
    simpa only [Function.iterate_succ_apply'] using iterate_flow hA hf (n+1)
  refine ⟨b,G,?_,by rw [natDegree_C_mul (inv_ne_zero (pow_ne_zero _ hc)), natDegree_pow, hg,
    mul_one]⟩
  have hv := congrArg (flow D A) he
  rw [flow_mul, power_flow h₂, power_flow h₁, ← he] at hv
  have hp : (derivative G)^n ≠ 0 := pow_ne_zero _ (by rw [hH]; exact C_ne_zero.mpr hc)
  change flow D A R = 0
  apply mul_left_cancel₀ hp
  linear_combination hv

theorem invariant_power (hD : ∀ z : L, D z = 0 → z ∈ Set.range (algebraMap K L))
    (hA : A.natDegree ≤ 1) (hf : flow D A f = 0) (hd : f.natDegree ≠ 0)
    (hi : ∀ (p : K[X]) (R : L[X]), f = aeval R p → p.natDegree ≤ 1) :
    ∃ (c : K) (b : L) (G : L[X]), f - C (algebraMap K L c) = C b * G ^ f.natDegree := by
  obtain ⟨a,G,hg,hdeg⟩ := pure_power_invariant hA hf hd
  have hmin := invariant_minimal hD hA hf hd hi
  obtain ⟨p,hp⟩ := invariant_generated hD hA hg (fun h => hd (hdeg.symm.trans h))
    (fun q hq hn => hdeg.trans_le (hmin q hq hn)) hf
  have hle := hi _ _ hp
  rw [eq_X_add_C_of_natDegree_le_one hle, map_add, map_mul, aeval_C, aeval_X, aeval_C] at hp
  change f = C (algebraMap K L (p.coeff 1)) * _ + C (algebraMap K L (p.coeff 0)) at hp
  exact ⟨p.coeff 0,algebraMap K L (p.coeff 1) * a,G,by
    rw [map_mul, mul_assoc, ← sub_eq_iff_eq_add.mpr hp]⟩

end ER.Separated
