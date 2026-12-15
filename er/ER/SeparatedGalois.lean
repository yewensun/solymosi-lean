import ER.SeparatedReduction
import ER.SeparatedScalar

/-!
# Galois descent of the extracted scalar

Under indecomposability, if a positive power of the extracted scalar
belongs to K(x), the extraction exponent divides that power's exponent.
Bézout reduces the question to a divisor of the extraction exponent. For
that divisor the corresponding power of the inner polynomial already
descends, giving a composition over the rational function field.
-/

namespace ER.Separated

open Polynomial
open scoped IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {F : Biv K} {x : L} {m n : ℕ}

/-- The normalization in exponent one also normalizes the scalar. -/
theorem Extraction.scalar_eq_one (e : Extraction F x) (hk : e.k = 1) : e.a = 1 := by
  have he := e.scalar
  rw [hk, pow_one, (e.normalized hk).2.1, map_one] at he
  exact he

section Rational

variable [CharZero K]

/-- A power indexed by a divisor of k can descend only for the full divisor. -/
theorem Extraction.eq_of_scalar_pow_mem (e : Extraction F x) (hi : ER.IndecompOver F)
    (hx : Transcendental K x) (hd : m ∣ e.k) (ha : e.a ^ m ∈ K⟮x⟯) : e.k = m := by
  obtain ⟨d,hd⟩ := hd
  obtain ⟨M,_,_,u,_,hu,_,_,hgen⟩ := rational_derivation K
  obtain ⟨σ,hσ,hc⟩ := generated_row_embedding hx hu hgen
  have hmap (p : K[X]) : σ (aeval u p) = aeval x p := by
    have he := hσ (xp p)
    rw [specializeY_xp_base, specializeY_xp_base, Polynomial.map_C] at he
    exact C_injective he
  obtain ⟨A,B,hab⟩ := (IntermediateField.mem_adjoin_simple_iff K _).mp ha
  let a := aeval u A / aeval u B
  have ha' : σ a = e.a ^ m := by
    rw [show a = _ from rfl, map_div₀, hmap, hmap, ← hab]
  let G := C a * (specializeY e.Q u) ^ m
  have hG : G.map σ = e.H ^ m := by
    rw [show G = _ from rfl, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      ha', hσ, e.inner, mul_pow, map_pow]
  have he : specializeY F u = aeval G (X ^ d + C e.c) := by
    rw [map_add, map_pow, aeval_X, aeval_C, Polynomial.algebraMap_apply, ← sub_eq_iff_eq_add]
    apply Polynomial.map_injective σ σ.injective
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_pow, hσ, hc, hG, e.outer,
      ← pow_mul, hd]
  have hk := indecomp_row hi hu hgen he
  rw [natDegree_add_C, natDegree_X_pow] at hk
  have hn : d ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hd
    exact e.positive.ne' hd
  rw [hd, show d = 1 by omega, mul_one]

/-- The extraction exponent divides every exponent giving a rational scalar. -/
theorem Extraction.dvd_of_scalar_pow_mem (e : Extraction F x) (hi : ER.IndecompOver F)
    (hx : Transcendental K x) (ha : e.a ^ n ∈ K⟮x⟯) : e.k ∣ n := by
  have hk : e.a ^ e.k ∈ K⟮x⟯ := by
    rw [e.scalar, IntermediateField.mem_adjoin_simple_iff]
    exact ⟨e.A,1,by rw [map_one, div_one]⟩
  apply Nat.gcd_eq_left_iff_dvd.mp
  symm
  apply e.eq_of_scalar_pow_mem hi hx (Nat.gcd_dvd_left _ _)
  rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add₀ e.scalar_ne, zpow_mul, zpow_mul,
    zpow_natCast, zpow_natCast]
  exact mul_mem (zpow_mem hk _) (zpow_mem ha _)

end Rational

section Galois

variable [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L] [IsGalois (RatFunc K) L]

/-- The fixed field of the full Galois group is the copy of K(x) in L. -/
theorem ratFunc_mem_of_fixed (hX : x = algebraMap (RatFunc K) L RatFunc.X) {z : L}
    (h : ∀ σ : L ≃ₐ[RatFunc K] L, σ z = z) : z ∈ K⟮x⟯ := by
  obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed z).mpr h)
  refine (IntermediateField.mem_adjoin_simple_iff K z).mpr ⟨r.num,r.denom,?_⟩
  rw [hX, aeval_algebraMap_apply, aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap,
    RatFunc.aeval_X_left_eq_algebraMap, ← map_div₀, r.num_div_denom, hr]

variable [CharZero K]

theorem Extraction.dvd_of_scalar_pow_fixed (e : Extraction F x) (hi : ER.IndecompOver F)
    (hx : Transcendental K x) (hX : x = algebraMap (RatFunc K) L RatFunc.X)
    (h : ∀ σ : L ≃ₐ[RatFunc K] L, σ (e.a ^ n) = e.a ^ n) : e.k ∣ n :=
  e.dvd_of_scalar_pow_mem hi hx (ratFunc_mem_of_fixed hX h)

theorem Extraction.one_of_scalar_fixed (e : Extraction F x) (hi : ER.IndecompOver F)
    (hx : Transcendental K x) (hX : x = algebraMap (RatFunc K) L RatFunc.X)
    (h : ∀ σ : L ≃ₐ[RatFunc K] L, σ e.a = e.a) : e.k = 1 :=
  e.one_of_scalar_mem hi hx (ratFunc_mem_of_fixed hX h)

theorem Extraction.one_or_two_of_square_fixed (e : Extraction F x) (hi : ER.IndecompOver F)
    (hx : Transcendental K x) (hX : x = algebraMap (RatFunc K) L RatFunc.X)
    (h : ∀ σ : L ≃ₐ[RatFunc K] L, σ (e.a ^ 2) = e.a ^ 2) : e.k = 1 ∨ e.k = 2 :=
  (Nat.dvd_prime Nat.prime_two).mp (e.dvd_of_scalar_pow_fixed hi hx hX h)

end Galois

end ER.Separated
