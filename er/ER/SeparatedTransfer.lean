import ER.SeparatedNoMove

/-!
# Transfer of row divisibility and degree of the quotient

Every transcendental evaluation embeds the same rational function field.
Over a field, divisibility of univariate polynomials is preserved and
reflected by scalar extension. Once divisibility of the two partials holds,
the quotient can have degree at most one in the remaining variable.
-/

namespace ER.Separated

open Polynomial
open MvPolynomial (pderiv)

variable {K L M : Type} [Field K] [Field L] [Algebra K L] [Field M] [Algebra K M]
  {F G : Biv K} {x : L} {u : M}

/-- A row at any transcendental parameter has the same divisibility
relations as the row over the coefficient fraction field. -/
theorem specializeY_dvd_iff (hx : Transcendental K x) :
    specializeY F x ∣ specializeY G x ↔
      (row (flip F)).map (algebraMap K[X] (FractionRing K[X])) ∣
        (row (flip G)).map (algebraMap K[X] (FractionRing K[X])) := by
  have hi : Function.Injective (aeval x : K[X] →ₐ[K] L).toRingHom :=
    transcendental_iff_injective.mp hx
  let φ : FractionRing K[X] →+* L := IsFractionRing.lift hi
  have hφ : φ.comp (algebraMap K[X] (FractionRing K[X])) =
      (aeval x : K[X] →ₐ[K] L).toRingHom := by
    apply RingHom.ext
    intro p
    exact IsFractionRing.lift_algebraMap hi p
  rw [← Polynomial.map_dvd_map' φ, Polynomial.map_map, Polynomial.map_map, hφ]
  rfl

/-- Transfer between two possibly unrelated extension fields. -/
theorem transfer_divides (hx : Transcendental K x) (hu : Transcendental K u)
    (hd : specializeY F x ∣ specializeY G x) :
    specializeY F u ∣ specializeY G u :=
  (specializeY_dvd_iff hu).mpr ((specializeY_dvd_iff hx).mp hd)

variable [CharZero K]

/-- The quotient of the X-partial by the Y-partial, if polynomial in Y,
is affine in Y. This includes the case of zero X-partial. -/
theorem affine_quotient (hu : Transcendental K u) (hd : pderiv 1 F ≠ 0)
    (h : derivative (specializeY F u) ∣ specializeY (pderiv 0 F) u) :
    ∃ A : M[X], A.natDegree ≤ 1 ∧
      specializeY (pderiv 0 F) u = A * derivative (specializeY F u) := by
  let : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  obtain ⟨A,he⟩ := h
  refine ⟨A,?_,he.trans (mul_comm _ _)⟩
  by_cases ha : A = 0
  · simp [ha]
  have hn : derivative (specializeY F u) ≠ 0 := by
    rw [derivative_specializeY]
    exact specializeY_ne_zero hu hd
  have hb : (specializeY (pderiv 0 F) u).natDegree ≤ (specializeY F u).natDegree := by
    rw [specializeY_degree _ hu, specializeY_degree _ hu, ← flip_Yderiv]
    exact dy_degree_bound _
  rw [he, natDegree_mul hn ha, natDegree_derivative] at hb
  omega

end ER.Separated
