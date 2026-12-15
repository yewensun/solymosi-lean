import ER.SeparatedMultiplicity
import ER.SeparatedProfile

/-!
# Divisibility when every critical value is constant

For a fixed value c and a point y over c, an irreducible factor P of
F-c through the point occurs to the same multiplicity n after specialization.
The X-partial retains at least n-1 copies of P, exactly the required local
bound for divisibility by the Y-partial. Splitting the latter gives the
global divisibility when every critical value lies in the base field.
-/

namespace ER.Separated

open Polynomial
open MvPolynomial (pderiv)

variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
  {F : Biv K} {x y : L}

/-- The full local factor of the derivative above a constant value
divides the specialized first partial, even at a multiple critical point. -/
theorem fixed_value_factor_dvd (hx : Transcendental K x) (hd : pderiv 1 F ≠ 0)
    (hv : (specializeY F x).eval y ∈ Set.range (algebraMap K L)) :
    (X - C y) ^ rootMultiplicity y (derivative (specializeY F x)) ∣
      specializeY (pderiv 0 F) x := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨c,hc⟩ := hv
  have hf : F - MvPolynomial.C c ≠ 0 := by
    intro he
    exact hd (by rw [sub_eq_zero.mp he, MvPolynomial.pderiv_C])
  have hr : (specializeY (F - MvPolynomial.C c) x).IsRoot y := by
    rw [IsRoot.def, specializeY_sub, specializeY_C, eval_sub, eval_C, hc, sub_self]
  have hz : MvPolynomial.aeval ![x,y] (F - MvPolynomial.C c) = 0 := by
    rw [← eval_specializeY]
    exact hr
  obtain ⟨P,hp,_,hP⟩ := irreducible_vanishing hf hz
  obtain ⟨n,A,ha,he⟩ := WfDvdMonoid.max_power_factor hf hp
  have hm := derivative_rootMultiplicity_of_root hr
  rw [generic_multiplicity hx hp hP ha he, specializeY_sub, specializeY_C,
    derivative_sub, derivative_C, sub_zero] at hm
  have hdiv : P ^ (n - 1) ∣ pderiv 0 (F - MvPolynomial.C c) := by
    rw [he, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow]
    apply dvd_add
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.sub_le n 1)) _
  rw [map_sub, MvPolynomial.pderiv_C, sub_zero] at hdiv
  obtain ⟨B,hB⟩ := hdiv
  have hlin : X - C y ∣ specializeY P x := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_specializeY, hP]
  rw [hm, hB, specializeY_mul, specializeY_pow]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hlin _) _

/-- When no critical value moves, the second partial divides the first
in the univariate row over the algebraically closed extension. -/
theorem no_moving_divides [IsAlgClosed L] (hx : Transcendental K x)
    (hd : pderiv 1 F ≠ 0) (hc : ∀ y : L, (derivative (specializeY F x)).IsRoot y →
      (specializeY F x).eval y ∈ Set.range (algebraMap K L)) :
    derivative (specializeY F x) ∣ specializeY (pderiv 0 F) x := by
  classical
  by_cases h : specializeY (pderiv 0 F) x = 0
  · rw [h]
    exact dvd_zero _
  have hn : derivative (specializeY F x) ≠ 0 := by
    rw [derivative_specializeY]
    exact specializeY_ne_zero hx hd
  rw [IsAlgClosed.dvd_iff_roots_le_roots hn h, Multiset.le_iff_count]
  intro y
  rw [count_roots, count_roots]
  by_cases hy : (derivative (specializeY F x)).IsRoot y
  · exact (le_rootMultiplicity_iff h).mpr (fixed_value_factor_dvd hx hd (hc y hy))
  · rw [rootMultiplicity_eq_zero hy]
    exact Nat.zero_le _

end ER.Separated
