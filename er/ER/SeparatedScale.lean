import ER.SeparatedReduction

/-!
# Scaling a polynomial with a prescribed power

Two choices of a polynomial k-th root differ by a scalar k-th root of
unity. Multiplying both the polynomial and the fiber value by the same
nonzero scalar preserves the roots with all their multiplicities.
-/

namespace ER.Separated

open Polynomial

variable {L : Type} [Field L]

theorem scale_of_powers [IsAlgClosed L] {f g : L[X]} {k : ℕ} (hk : 0 < k)
    (he : f ^ k = g ^ k) : ∃ c : L, c ^ k = 1 ∧ f = C c * g := by
  by_cases hg : g = 0
  · rw [hg, zero_pow hk.ne'] at he
    exact ⟨1, one_pow _, by rw [eq_zero_of_pow_eq_zero he, hg, mul_zero]⟩
  let j := algebraMap L[X] (FractionRing L[X])
  have hj : Function.Injective j := IsFractionRing.injective L[X] _
  have hn : j g ≠ 0 := (map_ne_zero_iff j hj).mpr hg
  have hpow : (j f / j g) ^ k = 1 := by
    rw [div_pow, ← map_pow, he, map_pow]
    exact div_self (pow_ne_zero k hn)
  have halg : IsAlgebraic L (j f / j g) := by
    apply IsAlgebraic.of_pow hk
    rw [hpow]
    exact algebraic_iff_constant.mpr ⟨1, map_one _⟩
  obtain ⟨c,hc⟩ := algebraic_iff_constant.mp halg
  refine ⟨c,?_,?_⟩
  · apply (algebraMap L (FractionRing L[X])).injective
    rw [map_pow, hc, hpow, map_one]
  · apply hj
    rw [map_mul]
    rw [IsScalarTower.algebraMap_apply L L[X] (FractionRing L[X]), algebraMap_eq] at hc
    exact (div_eq_iff hn).mp hc.symm

theorem profile_scale_eq {c : L} (hc : c ≠ 0) (f : L[X]) (v : L) :
    profile (C c * f) (c * v) = profile f v := by
  classical
  simp only [profile, fiber, map_mul, ← mul_sub, ← count_roots, roots_C_mul _ hc]

theorem profile_scale {c : L} (hc : c ≠ 0) (f : L[X]) (v : L) :
    (profile (C c * f) (c * v)).Perm (profile f v) :=
  List.Perm.of_eq (profile_scale_eq hc f v)

end ER.Separated
