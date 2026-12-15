import ER.SeparatedNoValues
import ER.SeparatedCollision
import ER.SeparatedAffine
import ER.SeparatedPassing

/-!
# Algebraic reduction of rows by their critical values

The no-moving-values case gives form I unconditionally for indecomposable
polynomials. In the moving-values case, if every point with moving value is
fixed, the classification below isolates the geometric input: irreducibility,
the collision genus identity and the genus bound. It yields form I when
there are no fixed critical values of the extracted row, or the two
remaining profile families from the numerical classification.
-/

namespace ER.Separated

open Polynomial
open MvPolynomial (pderiv)

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {F : Biv K} {x : L}

/-- First family of the row classification, with specified inner degree. -/
def FormI (F : Biv K) (d : ℕ) : Prop :=
  ∃ (k : ℕ) (c : K) (A U Q V : K[X]),
    0 < k ∧ (k = 1 → c = 0 ∧ A = 1) ∧ A ≠ 0 ∧ U ≠ 0 ∧ Q.natDegree = d ∧
      F = MvPolynomial.C c + xp A * (xp U * yp Q + xp V) ^ k

theorem Extraction.formI (e : Extraction F x) {U Q V : K[X]} {d : ℕ}
    (hu : U ≠ 0) (he : e.Q = xp U * yp Q + xp V) (hd : Q.natDegree = d) : FormI F d :=
  ⟨e.k,e.c,e.A,U,Q,V,e.positive,fun h => ⟨(e.normalized h).1,(e.normalized h).2.1⟩,
    e.nonzero,hu,hd,e.factor.trans (by rw [he])⟩

variable [CharZero K]

theorem Extraction.formI_linear (e : Extraction F x) (hx : Transcendental K x)
    (hl : e.H.natDegree = 1) : FormI F 1 := by
  let R := row (flip e.Q)
  have hd : R.natDegree = 1 := by
    rw [e.inner, natDegree_C_mul e.scalar_ne, specializeY_degree e.Q hx] at hl
    exact hl
  have hu : R.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (fun h => by rw [h,natDegree_zero] at hd; omega)
  apply e.formI (Q := X) (V := R.coeff 0) hu _ natDegree_X
  apply flip_injective
  apply row_injective
  simp only [map_add, map_mul, flip_xp, flip_yp, row_yp, row_xp, map_X]
  exact eq_X_add_C_of_degree_eq_one (by
    rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp hu),hd]; rfl)

/-- No geometric or genus assumption enters this implication. -/
theorem formI_of_no_moving [IsAlgClosed L] (hi : ER.IndecompOver F)
    (hx : Transcendental K x) (hd : pderiv 1 F ≠ 0)
    (hc : ∀ y : L, (derivative (specializeY F x)).IsRoot y →
      (specializeY F x).eval y ∈ Set.range (algebraMap K L)) : FormI F 1 := by
  obtain ⟨e⟩ := exists_extraction hx hd
  exact e.formI_linear hx (e.linear_of_no_moving hi hx hd hc)

variable [IsAlgClosed K] [IsAlgClosed L]

theorem Extraction.fixed_points (e : Extraction F x) (hx : Transcendental K x)
    (hd : pderiv 1 F ≠ 0) (hm : ¬ MovingFactor F) :
    ∀ y : L, e.H.derivative.IsRoot y → e.H.eval y ∉ Set.range (algebraMap K L) →
      y ∈ Set.range (algebraMap K L) := by
  intro y hy hv
  obtain ⟨hz,hw⟩ := (moving_power_iff e.positive e.outer y).mpr ⟨hy,hv⟩
  exact (no_moving_iff_fixed hd hx).mp hm y hz hw

theorem Extraction.formI_of_empty (e : Extraction F x) (hx : Transcendental K x)
    (hd : pderiv 1 F ≠ 0) (hm : ¬ MovingFactor F)
    (he : profiles e.H (Set.range (algebraMap K L)) = []) : FormI F e.H.natDegree := by
  have hc := profiles_length e.H (Set.range (algebraMap K L))
  rw [he, List.length_nil] at hc
  obtain ⟨U,Q,V,hu,hQ,hdeg⟩ := affine_of_no_fixed_value hx e.scalar_ne e.inner
    e.nonconstant hc.symm (e.fixed_points hx hd hm)
  exact e.formI hu hQ hdeg

/-- Alternatives when the row has at least one moving value. -/
def RowAlternatives (F : Biv K) (d r : ℕ) (ps : List (List ℕ)) : Prop :=
  (FormI F d ∧ ps = [] ∧ ((d = 2 ∧ r = 1) ∨ (d = 3 ∧ r = 2))) ∨
  (r = 1 ∧ ∃ a b, ps = [[a,b]] ∧ 0 < a ∧ 0 < b ∧ a ≠ b ∧
    a + b = d ∧ Nat.Coprime a b) ∨
  (r = 1 ∧ ∃ p q, ps = [p,q] ∧ ER.Ramification.QuarticOrQuintic d p q)

/-- For conjugate copies of the extracted row, this is the reduction up to
the two-root and small-degree profiles. The geometric hypotheses are
displayed individually rather than hidden in a condition on the lists. -/
theorem Extraction.reduce {M : Type} [Field M] [IsAlgClosed M] (e : Extraction F x)
    (hx : Transcendental K x) (hd : pderiv 1 F ≠ 0) (hm : ¬ MovingFactor F) {y : L}
    (hy : (derivative (specializeY F x)).IsRoot y)
    (hv : (specializeY F x).eval y ∉ Set.range (algebraMap K L))
    {H : M[X]} {σ τ : M →+* L} (hσ : H.map σ = e.H)
    (hS : ∀ v : K, ∃ w : M, σ w = algebraMap K L v ∧ τ w = algebraMap K L v)
    (hi : Irreducible (xp e.H - yp (H.map τ))) {genus : ℕ}
    (hRH : e.H.natDegree * movingRam e.H (Set.range (algebraMap K L)) +
      ER.Ramification.defects (profiles e.H (Set.range (algebraMap K L))) + 2 =
      2 * e.H.natDegree + 2 * genus) (hg : genus ≤ 1) :
    RowAlternatives F e.H.natDegree (movingRam e.H (Set.range (algebraMap K L)))
      (profiles e.H (Set.range (algebraMap K L))) := by
  have : CharZero L := Algebra.charZero_of_charZero K L
  obtain ⟨hz,hw⟩ := (moving_power_iff e.positive e.outer y).mp ⟨hy,hv⟩
  have hs : ∀ v ∈ Set.range (algebraMap K L), ∃ w : M, σ w = v ∧ τ w = v := by
    rintro _ ⟨v,rfl⟩
    exact hS v
  rcases classify_copies hσ rfl hs hi e.nonconstant hz hw hRH hg with h | h
  · exact Or.inl ⟨e.formI_of_empty hx hd hm h.1,h⟩
  · exact Or.inr h

end ER.Separated

namespace ER.Separated

open Polynomial
open MvPolynomial (pderiv)

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
  {F : Biv K} {x z : L}

/-- A conjugate extracted row actually exists at every second
transcendental parameter. Its scalar is chosen by embedding the same
algebraic function field. -/
theorem Extraction.companion (e : Extraction F x)
    (hx : Transcendental K x) (hz : Transcendental K z) :
    ∃ (H : (RowField K)[X]) (σ τ : RowField K →+* L), H.map σ = e.H ∧
      (∀ v : K, ∃ w : RowField K, σ w = algebraMap K L v ∧ τ w = algebraMap K L v) ∧
      specializeY F z - C (algebraMap K L e.c) = (H.map τ) ^ e.k := by
  obtain ⟨σ,hσ⟩ := row_embedding hx
  obtain ⟨τ,hτ⟩ := row_embedding hz
  have mapRow {u : L} {ρ : RowField K →+* L}
      (h : ρ.comp (rowCoefficients K) = (aeval u).toRingHom)
      (P : Biv K) : (genericRow P).map ρ = specializeY P u := by
    rw [genericRow, map_map, h]
    rfl
  have mapConst {u : L} {ρ : RowField K →+* L}
      (h : ρ.comp (rowCoefficients K) = (aeval u).toRingHom)
      (v : K) : ρ (rowCoefficients K (C v)) = algebraMap K L v := by
    change (ρ.comp (rowCoefficients K)) (C v) = _
    rw [h]
    exact aeval_C _ _
  have ha : e.a ∈ Set.range σ := by
    let : Algebra (RowField K) L := σ.toAlgebra
    change e.a ∈ Set.range (algebraMap (RowField K) L)
    apply algebraic_iff_constant.mp
    apply IsAlgebraic.of_pow e.positive
    rw [e.scalar]
    apply algebraic_iff_constant.mpr
    exact ⟨rowCoefficients K e.A, DFunLike.congr_fun hσ e.A⟩
  obtain ⟨a,ha⟩ := ha
  let H := C a * genericRow e.Q
  have he : H.map σ = e.H := by
    rw [e.inner, show H = _ from rfl, Polynomial.map_mul, map_C, ha, mapRow hσ]
  have gen : genericRow F - C (rowCoefficients K (C e.c)) = H ^ e.k := by
    apply Polynomial.map_injective σ σ.injective
    rw [Polynomial.map_sub, map_C, Polynomial.map_pow, he, mapRow hσ, mapConst hσ, e.outer]
  refine ⟨H,σ,τ,he,fun v => ⟨_,mapConst hσ v,mapConst hτ v⟩,?_⟩
  rw [← mapRow hτ, ← mapConst hτ, ← map_C, ← Polynomial.map_sub, gen, Polynomial.map_pow]

/-- The actual profile reduction at a second transcendental input.
The geometric assumptions on the collision are made explicit for the
particular companion chosen above. -/
theorem Extraction.row_alternatives [CharZero K] [IsAlgClosed K] (e : Extraction F x)
    (hx : Transcendental K x) (hz : Transcendental K z)
    (hd : pderiv 1 F ≠ 0) (hm : ¬ MovingFactor F) {y : L}
    (hy : (derivative (specializeY F x)).IsRoot y)
    (hv : (specializeY F x).eval y ∉ Set.range (algebraMap K L)) :
    ∃ g : L[X], specializeY F z - C (algebraMap K L e.c) = g ^ e.k ∧
      (∀ v : K, (profile e.H (algebraMap K L v)).Perm (profile g (algebraMap K L v))) ∧
      (Irreducible (xp e.H - yp g) → ∀ genus : ℕ,
        e.H.natDegree * movingRam e.H (Set.range (algebraMap K L)) +
          ER.Ramification.defects (profiles e.H (Set.range (algebraMap K L))) + 2 =
          2 * e.H.natDegree + 2 * genus → genus ≤ 1 →
        RowAlternatives F e.H.natDegree (movingRam e.H (Set.range (algebraMap K L)))
          (profiles e.H (Set.range (algebraMap K L)))) := by
  obtain ⟨H,σ,τ,hσ,hs,he⟩ := e.companion hx hz
  refine ⟨H.map τ,he,?_,fun hi _ hRH hg => e.reduce hx hd hm hy hv hσ hs hi hRH hg⟩
  intro v
  obtain ⟨w,hw,hw'⟩ := hs v
  rw [← hσ, ← hw]
  exact profile_copies σ τ H w (hw.trans hw'.symm)

end ER.Separated
