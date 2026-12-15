import ER.SeparatedProfile

/-!
# Common divisors of the multiplicities in two fibers

If every multiplicity in a fiber is divisible by k, the polynomial after
subtracting the fiber value is a k-th power over an algebraically closed field.
Having this property for both polynomials over the same value contradicts
irreducibility of their difference in separate variables.
-/

namespace ER.Separated

noncomputable section

open Polynomial
open scoped Classical

variable {K : Type} [Field K] {f g : K[X]} {k : ℕ}

/-- Split off a k-th root of the leading coefficient, then divide all
exponents in the factorization into linear factors by k. -/
theorem pow_of_dvd_rootMultiplicity [IsAlgClosed K] (hk : 0 < k)
    (hf : ∀ x ∈ f.roots, k ∣ rootMultiplicity x f) :
    ∃ p : K[X], f = p ^ k := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq f.leadingCoeff hk
  refine ⟨C c * ∏ x ∈ f.roots.toFinset, (X - C x) ^ (rootMultiplicity x f / k), ?_⟩
  conv_lhs => rw [(IsAlgClosed.splits f).eq_prod_roots, prod_multiset_root_eq_finset_root]
  rw [mul_pow, ← map_pow, hc, ← Finset.prod_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  rw [← pow_mul, Nat.div_mul_cancel (hf x (Multiset.mem_toFinset.mp hx))]

theorem pow_of_dvd_profile [IsAlgClosed K] {v : K} (hk : 0 < k)
    (hf : ∀ a ∈ profile f v, k ∣ a) :
    ∃ p : K[X], f - C v = p ^ k := by
  apply pow_of_dvd_rootMultiplicity hk
  intro x hx
  exact hf _ (mem_profile.mpr ⟨x, Multiset.mem_toFinset.mpr hx, rfl⟩)

private def degreeSum (P : Biv K) : ℕ := dx P + dx (flip P)

private theorem degreeSum_sub (p q : K[X]) :
    degreeSum (xp p - yp q) = p.natDegree + q.natDegree := by
  simp only [degreeSum, dx, map_sub, flip_xp, flip_yp, row_xp, row_yp]
  rw [← natDegree_neg (C p - q.map C), neg_sub]
  simp [natDegree_sub_C, natDegree_map]

private theorem degreeSum_of_unit {P : Biv K} (h : IsUnit P) :
    degreeSum P = 0 := by
  exact Nat.add_eq_zero_iff.mpr ⟨natDegree_eq_zero_of_isUnit (h.map row),
    natDegree_eq_zero_of_isUnit ((h.map flip).map row)⟩

private theorem degreeSum_mul_le (P Q : Biv K) :
    degreeSum (P * Q) ≤ degreeSum P + degreeSum Q := by
  simp only [degreeSum, dx, map_mul]
  rw [add_add_add_comm (row P).natDegree]
  exact Nat.add_le_add natDegree_mul_le natDegree_mul_le

/-- In separate variables the first factor has degree sum d, whereas the
difference of k-th powers has degree sum kd. Irreducibility would force d = 0. -/
theorem not_irreducible_sub_powers (p q : K[X]) (hk : 1 < k) :
    ¬ Irreducible (xp (p ^ k) - yp (q ^ k)) := by
  intro h
  obtain ⟨R,hR⟩ : xp p - yp q ∣ xp (p ^ k) - yp (q ^ k) := by
    rw [map_pow, map_pow]
    exact sub_dvd_pow_sub_pow _ _ _
  have hd : p.natDegree + q.natDegree = 0 := by
    rcases h.isUnit_or_isUnit hR with h₁|h₂
    · rw [← degreeSum_sub]
      exact degreeSum_of_unit h₁
    · have hle := degreeSum_mul_le (xp p - yp q) R
      rw [← hR, degreeSum_sub, degreeSum_sub, degreeSum_of_unit h₂, add_zero,
        natDegree_pow, natDegree_pow, ← Nat.mul_add] at hle
      exact Nat.eq_zero_of_not_pos
        (fun hp ↦ hle.not_gt (by simpa using Nat.mul_lt_mul_of_pos_right hk hp))
  obtain ⟨hp,hq⟩ := Nat.add_eq_zero_iff.mp hd
  rw [eq_C_of_natDegree_eq_zero hp, eq_C_of_natDegree_eq_zero hq,
    ← map_pow C, ← map_pow C, xp_C, yp_C, ← map_sub] at h
  apply h.not_isUnit
  apply IsUnit.map
  apply isUnit_iff_ne_zero.mpr
  intro he
  exact h.ne_zero (by rw [he, map_zero])

/-- The two full fiber profiles above one value have no common divisor > 1. -/
theorem no_common_power [IsAlgClosed K] (h : Irreducible (xp f - yp g))
    (v : K) (hk : 1 < k) (hf : ∀ a ∈ profile f v, k ∣ a)
    (hg : ∀ b ∈ profile g v, k ∣ b) : False := by
  obtain ⟨p,hp⟩ := pow_of_dvd_profile (Nat.zero_lt_of_lt hk) hf
  obtain ⟨q,hq⟩ := pow_of_dvd_profile (Nat.zero_lt_of_lt hk) hg
  apply not_irreducible_sub_powers p q hk
  rw [← hp, ← hq, map_sub, map_sub, xp_C, yp_C, sub_sub_sub_cancel_right]
  exact h

end

end ER.Separated
