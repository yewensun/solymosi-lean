import ER.SeparatedRoot

/-!
# Transporting a power decomposition from the rational function field

If u generates its field over K, a choice of transcendental x gives an
embedding sending u to x. It carries every specialized row to the row at x.
An algebraically closed target field supplies a root of the scalar factor.
-/

namespace ER.Separated

open Polynomial

variable {K L M : Type} [Field K] [Field L] [Algebra K L] [Field M] [Algebra K M]
  {F : Biv K} {x : L} {u : M}

/-- The same embedding works for every bivariate polynomial and fixes
all coefficients from K. -/
theorem generated_row_embedding (hx : Transcendental K x) (hu : Transcendental K u)
    (hgen : ∀ z : M, ∃ a b : K[X], aeval u b ≠ 0 ∧ z * aeval u b = aeval u a) :
    ∃ σ : M →+* L, (∀ P : Biv K, (specializeY P u).map σ = specializeY P x) ∧
      ∀ c : K, σ (algebraMap K M c) = algebraMap K L c := by
  let : Algebra K[X] M := (aeval (R := K) u).toRingHom.toAlgebra
  have : FaithfulSMul K[X] M :=
    (faithfulSMul_iff_algebraMap_injective K[X] M).mpr
      (transcendental_iff_injective.mp hu)
  have : IsFractionRing K[X] M := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨a,b,hb,he⟩ := hgen z
    exact ⟨a,b,(eq_div_iff hb).mpr he⟩
  have hi : Function.Injective (aeval x : K[X] →ₐ[K] L).toRingHom :=
    transcendental_iff_injective.mp hx
  let σ : M →+* L := IsFractionRing.lift hi
  have hσ : σ.comp (aeval u : K[X] →ₐ[K] M).toRingHom =
      (aeval x : K[X] →ₐ[K] L).toRingHom := by
    apply RingHom.ext
    intro p
    exact IsFractionRing.lift_algebraMap hi p
  refine ⟨σ, fun P => ?_, fun c => ?_⟩
  · rw [specializeY, Polynomial.map_map, hσ]
    rfl
  · rw [← aeval_C u c]
    change (σ.comp (aeval u : K[X] →ₐ[K] M).toRingHom) (C c) = _
    rw [hσ]
    exact aeval_C x c

/-- A power up to a scalar over K(u) becomes a pure power over an
algebraically closed field containing a transcendental element x. -/
theorem transfer_power [IsAlgClosed L] {d : ℕ} {c : K} {b : M} {G : M[X]}
    (hx : Transcendental K x) (hu : Transcendental K u)
    (hgen : ∀ z : M, ∃ a b : K[X], aeval u b ≠ 0 ∧ z * aeval u b = aeval u a)
    (hd : 0 < d) (he : specializeY F u - C (algebraMap K M c) = C b * G ^ d) :
    ∃ H : L[X], specializeY F x - C (algebraMap K L c) = H ^ d := by
  obtain ⟨σ,hσ,hc⟩ := generated_row_embedding hx hu hgen
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (σ b) hd
  refine ⟨C a * G.map σ, ?_⟩
  have h := congrArg (Polynomial.map σ) he
  rw [Polynomial.map_sub, hσ, Polynomial.map_C, hc, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow] at h
  rw [mul_pow, ← map_pow C, ha, h]

end ER.Separated
