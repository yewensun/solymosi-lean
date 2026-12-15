import ER.SeparatedReduction

/-!
# One constant critical value

If the list of profiles over the constants has one entry, its value is
the only critical value that can have a prescribed positive power equal
to the same power of that value.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Field L] [Algebra K L]
  {H : L[X]} {a b k : ℕ}

/-- A single profile means a single constant critical value. Every
critical value whose k-th power is constant must equal that value. -/
theorem singleton_constant_critical {p : List ℕ} (hk : 0 < k)
    (hd : H.natDegree ≠ 0) (hp : profiles H (Set.range (algebraMap K L)) = [p]) :
    ∃ v : K, profile H (algebraMap K L v) = p ∧
      ∀ y : L, H.derivative.eval y = 0 → H.eval y ^ k ∈ Set.range (algebraMap K L) →
        H.eval y = algebraMap K L v := by
  have : CharZero L := Algebra.charZero_of_charZero K L
  obtain ⟨w,hw,hw'⟩ := mem_profiles.mp (show p ∈ profiles H (Set.range (algebraMap K L))
    from by rw [hp]; simp)
  obtain ⟨v,rfl⟩ := (mem_fixedValues.mp hw).2
  have hc := profiles_length H (Set.range (algebraMap K L))
  rw [hp, List.length_singleton] at hc
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hc.symm
  rw [hz, Finset.mem_singleton] at hw
  refine ⟨v,hw',fun y hy hpow => ?_⟩
  have hyv : H.eval y ∈ Set.range (algebraMap K L) :=
    algebraic_iff_constant.mp (IsAlgebraic.of_pow hk (algebraic_iff_constant.mpr hpow))
  have hm : H.eval y ∈ fixedValues H (Set.range (algebraMap K L)) :=
    mem_fixedValues.mpr ⟨⟨y,(mem_criticalPoints hd).mpr hy,rfl⟩,hyv⟩
  rw [hz, Finset.mem_singleton] at hm
  exact hm.trans hw.symm

/-- Specialization to a single fiber with two distinct points. -/
theorem singleton_profile (hk : 0 < k) (hd : H.natDegree ≠ 0)
    (hp : profiles H (Set.range (algebraMap K L)) = [[a,b]]) :
    ∃ v : K, profile H (algebraMap K L v) = [a,b] ∧
      ∀ y : L, H.derivative.eval y = 0 →
        H.eval y ^ k = (algebraMap K L v) ^ k → H.eval y = algebraMap K L v := by
  obtain ⟨v,hv,h⟩ := singleton_constant_critical hk hd hp
  refine ⟨v,hv,fun y hy he => h y hy ?_⟩
  exact ⟨v ^ k, by rw [map_pow, he]⟩

end ER.Separated
