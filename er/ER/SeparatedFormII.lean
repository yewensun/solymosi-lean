import ER.SeparatedSecond
import ER.SeparatedTwoRoots
import ER.SeparatedScalar
import ER.SeparatedSingleton
import ER.SeparatedUnique
import ER.SeparatedRationalRoot

/-!
# The singleton fixed profile gives the second form

A distinguished higher multiplicity over the unique fixed value forces
that value to be zero when the extracted exponent exceeds one. Indeed
otherwise the higher multiplicity survives the outer power and singles
out a rational root. Its nonzero constant value makes the scalar rational
as well, contradicting indecomposability. This argument needs no separate
Galois-group computation.
-/

namespace ER.Separated

open Polynomial
open MvPolynomial (pderiv)

variable {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [IsAlgClosed L]
  {F : Biv K} {x y α : L} {v : K} {a b : ℕ}

/-- The fixed critical value of an extracted row must vanish if the outer
exponent is nontrivial and there is a distinguished multiple root. -/
theorem Extraction.zero_or_one_of_unique (e : Extraction F x)
    (hi : ER.IndecompOver F) (hx : Transcendental K x)
    (ha : 1 < a) (hm : rootMultiplicity α (e.H - C (algebraMap K L v)) = a)
    (hu : ∀ z, rootMultiplicity z (e.H - C (algebraMap K L v)) = a → z = α)
    (hs : ∀ z : L, e.H.derivative.eval z = 0 →
      e.H.eval z ^ e.k = (algebraMap K L v)^e.k → e.H.eval z = algebraMap K L v) :
    v = 0 ∨ e.k = 1 := by
  have : CharZero L := Algebra.charZero_of_charZero K L
  by_cases hv : v = 0
  · exact Or.inl hv
  have hv' : algebraMap K L v ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr hv
  have hh := unique_in_power e.positive e.outer hv' ha hm hu hs
  have ht : specializeY F x - C (algebraMap K L e.c + (algebraMap K L v)^e.k) =
      specializeY (F - MvPolynomial.C (e.c + v^e.k)) x := by
    rw [specializeY_sub,specializeY_C]
    simp only [map_add,map_pow]
  rw [ht] at hh
  have hr := unique_root_rational hx (Nat.zero_lt_of_lt ha) hh.1 hh.2
  apply e.vanish_or_one hi hx hr
  have hz := (rootMultiplicity_pos'.mp (show 0 < rootMultiplicity α
    (e.H - C (algebraMap K L v)) from hm.symm ▸ Nat.zero_lt_of_lt ha)).2
  rwa [IsRoot.def,eval_sub,eval_C,sub_eq_zero] at hz

omit [CharZero K] [IsAlgClosed L] in
theorem Extraction.translated_power (e : Extraction F x) (hv : v = 0 ∨ e.k = 1) :
    specializeY (F - MvPolynomial.C (e.c + v^e.k)) x =
      (e.H - C (algebraMap K L v)) ^ e.k := by
  rw [specializeY_sub,specializeY_C,map_add,map_pow,map_add,← sub_sub,e.outer]
  rcases hv with hv | hv
  · rw [hv,map_zero,zero_pow e.positive.ne',map_zero,sub_zero,sub_zero]
  · rw [hv,pow_one,pow_one,pow_one]

theorem Extraction.root_after_translation (e : Extraction F x)
    (hx : Transcendental K x) (hv : v = 0 ∨ e.k = 1)
    (ha : 0 < a) (hm : rootMultiplicity α (e.H - C (algebraMap K L v)) = a)
    (hu : ∀ z, rootMultiplicity z (e.H - C (algebraMap K L v)) = a → z = α) :
    ∃ A B : K[X], aeval x B ≠ 0 ∧ α * aeval x B = aeval x A := by
  apply unique_root_rational (G := F - MvPolynomial.C (e.c + v^e.k)) hx (Nat.mul_pos e.positive ha)
  · rw [e.translated_power hv,multiplicity_power,hm]
  · intro z hz
    rw [e.translated_power hv,multiplicity_power] at hz
    exact hu z (Nat.eq_of_mul_eq_mul_left e.positive hz)

variable [IsAlgClosed K]

/-- The entire two-root branch, over the original coefficient field. -/
theorem Extraction.formII (e : Extraction F x) (hi : ER.IndecompOver F)
    (hx : Transcendental K x) (hd : pderiv 1 F ≠ 0) (hm : ¬ MovingFactor F)
    (hy : (derivative (specializeY F x)).IsRoot y)
    (hv : (specializeY F x).eval y ∉ Set.range (algebraMap K L))
    (hp : profiles e.H (Set.range (algebraMap K L)) = [[a,b]])
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) (hc : Nat.Coprime a b) : FormII F := by
  obtain ⟨hz,hw⟩ := (moving_power_iff e.positive e.outer y).mp ⟨hy,hv⟩
  obtain ⟨γ,rfl⟩ := e.fixed_points hx hd hm y hz hw
  obtain ⟨v,hp',hs⟩ := singleton_profile e.positive e.nonconstant hp
  obtain ⟨α,β,_,hfact,hrel,hα,hβ,huα,huβ⟩ :=
    two_roots ha hb hab hp' e.nonconstant hz (fun h => hw ⟨v,h.symm⟩)
  have hv' : v = 0 ∨ e.k = 1 := by
    by_cases h : 1 < a
    · exact e.zero_or_one_of_unique hi hx h hα huα hs
    · exact e.zero_or_one_of_unique hi hx (by omega : 1 < b) hβ huβ hs
  have hr := e.root_after_translation hx hv' ha hα huα
  apply formII_of_full_power (c := e.c + v ^ e.k) (r := e.H.leadingCoeff ^ e.k)
    hx e.positive ha hb hab hc hr hrel _ hv
  rw [← specializeY_C,← specializeY_sub,e.translated_power hv',hfact,mul_pow,mul_pow,
    ← map_pow,← pow_mul,← pow_mul,Nat.mul_comm a e.k,Nat.mul_comm b e.k]

end ER.Separated
