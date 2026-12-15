import ER.SeparatedFixed
import ER.SeparatedProfile
import ER.SeparatedMultiplicity

/-!
# Rows with no fixed critical value

If the critical points above moving values are fixed, and no critical
value is fixed, all critical points are fixed. This property is unchanged
by multiplying the row by a nonzero scalar. The resulting decomposition
over the coefficient field preserves the full degree in the second
variable.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {F : Biv K} {x a : L} {H : L[X]}

/-- An affine representation with nonzero coefficient has the same
second degree as its univariate inner polynomial. -/
theorem affine_degree {U Q V : K[X]} (hu : U ≠ 0)
    (he : F = xp U * yp Q + xp V) : dx (flip F) = Q.natDegree := by
  simp only [he, dx, map_add, map_mul, flip_xp, flip_yp, row_yp, row_xp]
  rw [natDegree_add_C, natDegree_C_mul hu, natDegree_map]

variable [CharZero K] [IsAlgClosed L]

/-- Case I of the critical-value classification. Neither the chosen
nonzero scaling nor the transcendental parameter enters the coefficients
of the resulting affine representation. -/
theorem affine_of_no_fixed_value (hx : Transcendental K x) (ha : a ≠ 0)
    (he : H = C a * specializeY F x) (hd : H.natDegree ≠ 0)
    (hc : (fixedValues H (Set.range (algebraMap K L))).card = 0)
    (hm : ∀ y : L, (derivative H).IsRoot y →
      H.eval y ∉ Set.range (algebraMap K L) → y ∈ Set.range (algebraMap K L)) :
    ∃ U Q V : K[X], U ≠ 0 ∧ F = xp U * yp Q + xp V ∧ Q.natDegree = H.natDegree := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hcrit : ∀ y : L, (derivative (specializeY F x)).IsRoot y →
      y ∈ Set.range (algebraMap K L) := by
    intro y hy
    have hy' : (derivative H).IsRoot y := by
      rw [IsRoot.def, he, derivative_C_mul, eval_mul, IsRoot.def.mp hy, mul_zero]
    apply hm y hy'
    intro hv
    have hmem : H.eval y ∈ fixedValues H (Set.range (algebraMap K L)) :=
      mem_fixedValues.mpr ⟨⟨y,(mem_criticalPoints hd).mpr hy',rfl⟩,hv⟩
    rw [Finset.card_eq_zero.mp hc] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨U,Q,V,hF⟩ := affine_of_fixed_critical hx hcrit
  have hd' : H.natDegree = dx (flip F) := by
    rw [he, natDegree_C_mul ha, specializeY_degree F hx]
  have hu : U ≠ 0 := by
    intro hz
    apply hd
    rw [hd', hF, hz, map_zero, zero_mul, zero_add, flip_xp, dx, row_yp, natDegree_C]
  exact ⟨U,Q,V,hu,hF,(affine_degree hu hF).symm.trans hd'.symm⟩

end ER.Separated
