import ER.SeparatedClassification
import ER.SeparatedCount
import ER.SeparatedUniquePower

/-!
# An algebraic criterion for the two row forms

For a maximal cyclic extraction of an indecomposable polynomial, every
fixed fiber is primitive. Indeed, two distinct power fibers cannot occur
since each divides the square of the derivative. A unique power fiber
over a nonzero constant would force the scalar to be rational. In that
case the exponent was one, contradicting maximality again.

Consequently the numerical upper bound alone implies that the original
polynomial belongs to one of the two families. No genus statement or
irreducibility hypothesis on a row collision is used in this implication.
-/

namespace ER.Separated

open Polynomial
open MvPolynomial (pderiv)

variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [IsAlgClosed L]
  {F : Biv K} {x : L} {v : K} {p : L[X]} {k : ℕ}

theorem Extraction.no_power_galois [Algebra (RatFunc K) L]
    [IsScalarTower K (RatFunc K) L] [IsGalois (RatFunc K) L] (e : Extraction F x)
    (hi : ER.IndecompOver F) (hx : Transcendental K x)
    (hX : x = algebraMap (RatFunc K) L RatFunc.X)
    (hk : 1 < k) (hp : e.H - C (algebraMap K L v) = p ^ k) : False := by
  have : CharZero L := Algebra.charZero_of_charZero K L
  apply e.no_power_if_zero_or_one _ hk hp
  by_cases hv : v = 0
  · exact Or.inl hv
  right
  apply e.one_of_scalar_fixed hi hx hX
  intro σ
  let ρ := σ.toRingEquiv.toRingHom
  have ha : ρ e.a ≠ 0 := (map_ne_zero_iff ρ ρ.injective).mpr e.scalar_ne
  have hconst : ρ (algebraMap K L v) = algebraMap K L v := fixes_constant σ v
  let r := e.a / ρ e.a
  have hr : r * ρ e.a = e.a := div_mul_cancel₀ _ ha
  have hh : C r * e.H.map ρ = e.H := by
    rw [e.inner, Polynomial.map_mul,map_C,fixes_row σ hX,← mul_assoc,← map_mul,hr]
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq r (Nat.zero_lt_of_lt hk)
  have hq : e.H - C (r * algebraMap K L v) = (C b * p.map ρ)^k := by
    rw [mul_pow, ← map_pow, hb, ← Polynomial.map_pow, ← hp, Polynomial.map_sub,
      map_C, hconst, mul_sub, hh, map_mul]
  have hfix := unique_power_value e.nonconstant hk hk hp hq
  have hne : algebraMap K L v ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr hv
  have hone : r = 1 := mul_right_cancel₀ hne (hfix.symm.trans (one_mul _).symm)
  rw [hone,one_mul] at hr
  exact hr

/-- All multiplicities above any constant have greatest common divisor one. -/
theorem Extraction.primitive_fixed (e : Extraction F x) (hi : ER.IndecompOver F)
    (hx : Transcendental K x) (v : K) (k : ℕ) (hk : 1 < k) :
    ¬ ∀ n ∈ profile e.H (algebraMap K L v), k ∣ n := by
  intro h
  obtain ⟨M,_,_,_,_,_,_,_,u,t,σ,hu,hX,hc,he⟩ := e.lift_galois hx
  have h' : ∀ n ∈ profile t.H (algebraMap K M v), k ∣ n := by
    intro n hn
    apply h n
    rw [← he, ← hc v]
    exact (profile_map σ t.H _).mem_iff.mpr hn
  obtain ⟨q,hq⟩ := pow_of_dvd_profile (Nat.zero_lt_of_lt hk) h'
  exact t.no_power_galois hi hu hX hk hq

/-- The finite ramification expression for a normalized row. -/
noncomputable def Extraction.ramification (e : Extraction F x) : ℕ :=
  e.H.natDegree * movingRam e.H (Set.range (algebraMap K L)) +
    ER.Ramification.defects (profiles e.H (Set.range (algebraMap K L)))

variable [IsAlgClosed K]

/-- Algebraic row classification from the upper bound on the finite
ramification expression. -/
theorem Extraction.shape_of_upper (e : Extraction F x) (hi : ER.IndecompOver F)
    (hx : Transcendental K x) (hd : pderiv 1 F ≠ 0) (hm : ¬ MovingFactor F)
    (hu : e.ramification ≤ 2 * e.H.natDegree) : RowShape F := by
  have : CharZero L := Algebra.charZero_of_charZero K L
  by_cases hc : ∀ y : L, (derivative (specializeY F x)).IsRoot y →
      (specializeY F x).eval y ∈ Set.range (algebraMap K L)
  · exact Or.inl (formI_of_no_moving hi hx hd hc)
  push Not at hc
  obtain ⟨y,hy,hv⟩ := hc
  obtain ⟨hz,hw⟩ := (moving_power_iff e.positive e.outer y).mp ⟨hy,hv⟩
  apply e.shape_of_alternatives hi hx hd hm hy hv
  refine classify_upper e.nonconstant hz hw ?_ hu
  intro z hm
  obtain ⟨v,rfl⟩ := (mem_fixedValues.mp hm).2
  exact e.primitive_fixed hi hx v

/-- Explicit alternatives without a geometric hypothesis: either a mixed
moving critical curve exists, or the polynomial has one of the listed forms,
or the ramification expression strictly exceeds twice the row degree. -/
theorem row_trichotomy (hi : ER.IndecompOver F) (hx : Transcendental K x)
    (hd : pderiv 1 F ≠ 0) :
    MovingFactor F ∨ RowShape F ∨
      (Nonempty (Extraction F x) ∧
       ∀ e : Extraction F x, 2 * e.H.natDegree < e.ramification) := by
  by_cases hm : MovingFactor F
  · exact Or.inl hm
  right
  by_cases hs : RowShape F
  · exact Or.inl hs
  exact Or.inr ⟨exists_extraction hx hd,fun e =>
    lt_of_not_ge (fun h => hs (e.shape_of_upper hi hx hd hm h))⟩

end ER.Separated
