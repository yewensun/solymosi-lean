import ER.SeparatedMultiplicity

/-!
# Descent of a cyclic factor in a row

For a transcendental parameter, an irreducible factor in K[X,Y] meeting
the fiber is simple there. Hence a k-th power over the algebraically closed
extension has a k-th power factorization over K[X,Y] up to a factor in
K[X]. We remove all copies of one irreducible at a time.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {x : L} {F : Biv K} {k : ℕ}

theorem multiplicity_power (f : L[X]) (y : L) (k : ℕ) :
    rootMultiplicity y (f ^ k) = k * rootMultiplicity y f := by
  induction k with
  | zero => rw [pow_zero, ← C_1, rootMultiplicity_C, zero_mul]
  | succ k ih =>
    by_cases hf : f = 0
    · rw [hf, zero_pow k.succ_ne_zero, rootMultiplicity_zero, mul_zero]
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hf) hf),
      ih, Nat.succ_mul]

variable [CharZero K] [IsAlgClosed L]

/-- A divisibility condition on a single generic fiber suffices. -/
theorem descend_multiplicities (hx : Transcendental K x)
    (hm : ∀ y : L, k ∣ rootMultiplicity y (specializeY F x)) :
    ∃ A : K[X], ∃ Q : Biv K, F = xp A * Q ^ k := by
  generalize hd : (specializeY F x).natDegree = d
  induction d using Nat.strong_induction_on generalizing F with
  | h d ih =>
    by_cases hd0 : d = 0
    · have hr : (row (flip F)).natDegree = 0 :=
        (specializeY_degree F hx).symm.trans (hd.trans hd0)
      refine ⟨(row (flip F)).coeff 0, 1, ?_⟩
      rw [one_pow, mul_one]
      apply flip_injective
      apply row_injective
      rw [flip_xp, row_yp]
      exact eq_C_of_natDegree_eq_zero hr
    have hf : F ≠ 0 := by
      intro hz
      rw [hz, specializeY_zero, natDegree_zero] at hd
      exact hd0 hd.symm
    have hpos : 0 < (specializeY F x).natDegree := hd.symm ▸ Nat.pos_of_ne_zero hd0
    obtain ⟨y,hy⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hpos).ne'
    rw [IsRoot.def, eval_specializeY] at hy
    obtain ⟨P,hp,hdiv,hz⟩ := irreducible_vanishing hf hy
    obtain ⟨n,A,ha,he⟩ := WfDvdMonoid.max_power_factor hf hp
    have hn : 0 < n := by
      by_contra! h
      rw [he, Nat.eq_zero_of_le_zero h, pow_zero, one_mul] at hdiv
      exact ha hdiv
    have hm' := hm y
    rw [generic_multiplicity hx hp hz ha he] at hm'
    have hp' := specializeY_ne_zero hx hp.ne_zero
    have ha' : specializeY A x ≠ 0 := by
      apply specializeY_ne_zero hx
      intro h
      exact hf (by rw [he,h,mul_zero])
    have haDeg : (specializeY A x).natDegree < d := by
      have hpDeg : 0 < (specializeY P x).natDegree := by
        rw [specializeY_degree P hx]
        apply dx_pos
        rw [flip_Xderiv]
        exact fun h => y_partial_ne hx hp.ne_zero hz
          (flip_injective (h.trans (map_zero flip).symm))
      rw [← hd, he, specializeY_mul, specializeY_pow,
        natDegree_mul (pow_ne_zero n hp') ha', natDegree_pow]
      exact Nat.lt_add_of_pos_left (Nat.mul_pos hn hpDeg)
    have hA : ∀ z : L, k ∣ rootMultiplicity z (specializeY A x) := by
      intro z
      have hmz := hm z
      rw [he, specializeY_mul, specializeY_pow,
        rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp') ha'), multiplicity_power] at hmz
      exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hm' _)).mpr hmz
    obtain ⟨B,Q,hQ⟩ := ih _ haDeg hA rfl
    obtain ⟨m,hfit⟩ := hm'
    refine ⟨B,P ^ m * Q,?_⟩
    rw [he, hQ, hfit, Nat.mul_comm k m, pow_mul, mul_pow]
    ring

/-- Descent of the power decomposition after subtracting a constant. -/
theorem descend_power (hx : Transcendental K x) {c : K} {H : L[X]}
    (he : specializeY F x - C (algebraMap K L c) = H ^ k) :
    ∃ A : K[X], ∃ Q : Biv K, F = MvPolynomial.C c + xp A * Q ^ k := by
  have hm : ∀ y : L, k ∣ rootMultiplicity y (specializeY (F - MvPolynomial.C c) x) := by
    intro y
    rw [specializeY_sub, specializeY_C, he, multiplicity_power]
    exact dvd_mul_right _ _
  obtain ⟨A,Q,hQ⟩ := descend_multiplicities hx hm
  exact ⟨A,Q,by rw [← hQ, add_sub_cancel]⟩

end ER.Separated
