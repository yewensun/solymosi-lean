import ER.SeparatedRoot

/-!
# A rational parameter with its derivation

Extend polynomial differentiation along the localization K[X] → K(X) by
base change of Kähler differentials. The Wronskian criterion for a reduced
fraction shows that in characteristic zero the constants are exactly K.
-/

namespace ER.Separated

open Polynomial
open scoped nonZeroDivisors

private theorem derivative_extension (K : Type) [Field K] :
    ∃ d : Derivation K (RatFunc K) (RatFunc K), ∀ p : K[X],
      d (algebraMap K[X] (RatFunc K) p) = algebraMap K[X] (RatFunc K) (derivative p) := by
  let := Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc K) K[X]⁰
  let f := (Algebra.linearMap K[X] (RatFunc K)).comp
    (derivative' (R := K)).liftKaehlerDifferential
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K K[X] (RatFunc K)
  refine ⟨((f.liftBaseChange (RatFunc K)).comp e.symm.toLinearMap).compDer
    (KaehlerDifferential.D K (RatFunc K)), ?_⟩
  intro p
  change f.liftBaseChange (RatFunc K)
    (e.symm (KaehlerDifferential.D K (RatFunc K) (algebraMap K[X] (RatFunc K) p))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_one_tmul]
  simp [f]

/-- A transcendental generator of a rational function field, with derivative
one and with the base field as its full field of constants. -/
theorem rational_derivation (K : Type) [Field K] [CharZero K] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (x : L) (D : Derivation K L L),
      Transcendental K x ∧ D x = 1 ∧ (∀ z : L, D z = 0 → z ∈ Set.range (algebraMap K L)) ∧
      (∀ z : L, ∃ a b : K[X], aeval x b ≠ 0 ∧ z * aeval x b = aeval x a) := by
  obtain ⟨d, hd⟩ := derivative_extension K
  have hrep (z : RatFunc K) :
      z * algebraMap K[X] (RatFunc K) z.denom = algebraMap K[X] (RatFunc K) z.num :=
    (eq_div_iff (RatFunc.algebraMap_ne_zero z.denom_ne_zero)).mp z.num_div_denom.symm
  refine ⟨RatFunc K, inferInstance, inferInstance, RatFunc.X, d, RatFunc.transcendental_X,
    ?_, ?_, ?_⟩
  · rw [← RatFunc.algebraMap_X, hd, derivative_X, map_one]
  · intro z hz
    have he := congrArg d (hrep z)
    rw [d.leibniz, hz, smul_zero, add_zero, smul_eq_mul, hd, hd] at he
    have hw : wronskian z.num z.denom = 0 := by
      apply RatFunc.algebraMap_injective K
      rw [wronskian, map_sub, map_mul, map_mul, map_zero, ← hrep z, ← he]
      ring
    obtain ⟨ha, hb⟩ := z.isCoprime_num_denom.wronskian_eq_zero_iff.mp hw
    obtain ⟨c, hc⟩ := z.eq_C_iff.mpr ⟨derivative_eq_zero.mp ha, derivative_eq_zero.mp hb⟩
    exact ⟨c, hc.symm⟩
  · intro z
    refine ⟨z.num, z.denom, ?_⟩
    simp only [RatFunc.aeval_X_left_eq_algebraMap]
    exact ⟨RatFunc.algebraMap_ne_zero z.denom_ne_zero, hrep z⟩

end ER.Separated
