import ER.SeparatedConjugacy
import ER.SeparatedPowers

/-!
# Applying the numerical classification to actual collision fibers

This file keeps the geometric inputs explicit. For an irreducible row
collision, matching profiles over the fixed values imply that each fixed
profile is primitive. The degree and derivative counts come directly from
the rows. The remaining inputs for the list of possibilities are the genus
identity for the normalized collision curve and its upper genus bound.
-/

namespace ER.Separated

open Polynomial

variable {K L M : Type} [Field K] [Field L] [Field M] [IsAlgClosed L]
  {f g : L[X]} {v y : L} {S : Set L}

/-- Exclusion of a cyclic power at a fixed value. -/
theorem primitive_profile (hi : Irreducible (xp f - yp g))
    (hp : (profile f v).Perm (profile g v)) :
    ∀ k : ℕ, 1 < k → ¬ ∀ a ∈ profile f v, k ∣ a := by
  intro k hk h
  exact no_common_power hi v hk h (fun b hb => h b (hp.mem_iff.mpr hb))

variable [CharZero L] {genus : ℕ}

theorem classify_collision (hi : Irreducible (xp f - yp g))
    (hp : ∀ v ∈ S, (profile f v).Perm (profile g v))
    (hf : f.natDegree ≠ 0) (hy : f.derivative.eval y = 0) (hv : f.eval y ∉ S)
    (hRH : f.natDegree * movingRam f S + ER.Ramification.defects (profiles f S) + 2 =
      2 * f.natDegree + 2 * genus) (hg : genus ≤ 1) :
    ER.Ramification.Alternatives f.natDegree (movingRam f S) (profiles f S) :=
  classify_profiles hf hy hv (fun v hm =>
    primitive_profile hi (hp v (mem_fixedValues.mp hm).2)) hRH hg

/-- In particular one may take a polynomial over an algebraic closure of
the parameter field after extracting a cyclic power. -/
theorem classify_copies [IsAlgClosed M] {H : M[X]} {σ τ : M →+* L}
    (hσ : H.map σ = f) (hτ : H.map τ = g)
    (hS : ∀ v ∈ S, ∃ w : M, σ w = v ∧ τ w = v)
    (hi : Irreducible (xp f - yp g))
    (hf : f.natDegree ≠ 0) (hy : f.derivative.eval y = 0) (hv : f.eval y ∉ S)
    (hRH : f.natDegree * movingRam f S + ER.Ramification.defects (profiles f S) + 2 =
      2 * f.natDegree + 2 * genus) (hg : genus ≤ 1) :
    ER.Ramification.Alternatives f.natDegree (movingRam f S) (profiles f S) := by
  refine classify_collision hi ?_ hf hy hv hRH hg
  intro v hm
  obtain ⟨w,hw,hw'⟩ := hS v hm
  rw [← hσ, ← hτ, ← hw]
  exact profile_copies σ τ H w (hw.trans hw'.symm)

variable [Algebra K L] {x z : L} {F : Biv K}

/-- For two ordinary rows any two transcendental parameters have the same
profiles above the constants. -/
theorem classify_rows (hx : Transcendental K x) (hz : Transcendental K z)
    (hf' : specializeY F x = f) (hg' : specializeY F z = g)
    (hS : S = Set.range (algebraMap K L)) (hi : Irreducible (xp f - yp g))
    (hf : f.natDegree ≠ 0) (hy : f.derivative.eval y = 0) (hv : f.eval y ∉ S)
    (hRH : f.natDegree * movingRam f S + ER.Ramification.defects (profiles f S) + 2 =
      2 * f.natDegree + 2 * genus) (hg : genus ≤ 1) :
    ER.Ramification.Alternatives f.natDegree (movingRam f S) (profiles f S) := by
  refine classify_collision hi ?_ hf hy hv hRH hg
  rw [hS, ← hf', ← hg']
  rintro _ ⟨v,rfl⟩
  exact profile_specializeY F v hx hz

end ER.Separated
