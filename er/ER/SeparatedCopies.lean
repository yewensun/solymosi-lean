import ER.SeparatedDisjoint
import ER.SeparatedScale
import ER.SeparatedOrbit

/-!
# Arbitrary copies of a cyclic extraction

Every choice of the k-th root of the second row gives the same fixed
profiles as the first row. The proof first handles the action of roots
of unity on one row, using the full Galois orbit of the scalar. Thus
the matched profiles do not depend on a coordinated choice of roots.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [Field L] [Algebra K L] [IsAlgClosed L] {F : Biv K} {x z : L}

omit [CharZero K] [IsAlgClosed K] [IsAlgClosed L] in
theorem Extraction.degree (e : Extraction F x) :
    e.k * e.H.natDegree = (specializeY F x).natDegree := by
  have h := congrArg natDegree e.outer
  rw [natDegree_sub_C,natDegree_pow] at h
  exact h.symm

omit [CharZero K] [IsAlgClosed K] [IsAlgClosed L] in
theorem Extraction.copy_degree (e : Extraction F x) (hx : Transcendental K x)
    (hz : Transcendental K z) {g : L[X]}
    (hg : specializeY F z - C (algebraMap K L e.c) = g ^ e.k) :
    g.natDegree = e.H.natDegree := by
  have h := congrArg natDegree hg
  rw [natDegree_sub_C,natDegree_pow,specializeY_degree F hz] at h
  apply Nat.eq_of_mul_eq_mul_left e.positive
  rw [e.degree,specializeY_degree F hx,h]

theorem Extraction.profile_scaled_galois [Algebra (RatFunc K) L]
    [IsScalarTower K (RatFunc K) L] [IsGalois (RatFunc K) L] (e : Extraction F x)
    (hi : ER.IndecompOver F) (hx : Transcendental K x)
    (hX : x = algebraMap (RatFunc K) L RatFunc.X) {ζ : L} (hζ : ζ ^ e.k = 1)
    (v : K) : (profile (C ζ * e.H) (algebraMap K L v)).Perm
      (profile e.H (algebraMap K L v)) := by
  obtain ⟨σ,hσ⟩ := e.exists_scalar_conjugate hi hx hX hζ
  let ρ := σ.toRingEquiv.toRingHom
  have he : e.H.map ρ = C ζ * e.H := by
    rw [e.inner,Polynomial.map_mul,map_C,fixes_row σ hX,
      show ρ e.a = _ from hσ,map_mul,mul_assoc]
  have hc : ρ (algebraMap K L v) = algebraMap K L v := fixes_constant σ v
  have h := profile_map ρ e.H (algebraMap K L v)
  rwa [he,hc] at h

theorem Extraction.profile_scaled (e : Extraction F x)
    (hi : ER.IndecompOver F) (hx : Transcendental K x) {ζ : K} (hζ : ζ ^ e.k = 1)
    (v : K) : (profile (C (algebraMap K L ζ) * e.H) (algebraMap K L v)).Perm
      (profile e.H (algebraMap K L v)) := by
  obtain ⟨M,_,_,_,_,_,_,_,u,t,σ,hu,hX,hc,he⟩ := e.lift_galois hx
  have hk : t.k = e.k := by
    have hd := e.degree
    rw [← he,natDegree_map,specializeY_degree F hx,← specializeY_degree F hu,
      ← t.degree] at hd
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero t.nonconstant) hd.symm
  have hζ' : algebraMap K M ζ ^ t.k = 1 := by rw [hk,← map_pow,hζ,map_one]
  have h := profile_map σ (C (algebraMap K M ζ) * t.H) (algebraMap K M v)
  rw [Polynomial.map_mul,map_C,hc,he,hc] at h
  refine h.trans ((t.profile_scaled_galois hi hu hX hζ' v).trans ?_)
  have h' := profile_map σ t.H (algebraMap K M v)
  rw [he,hc] at h'
  exact h'.symm

theorem Extraction.profile_copy (e : Extraction F x)
    (hi : ER.IndecompOver F) (hx : Transcendental K x) (hz : Transcendental K z)
    {g : L[X]} (hg : specializeY F z - C (algebraMap K L e.c) = g ^ e.k)
    (v : K) : (profile e.H (algebraMap K L v)).Perm (profile g (algebraMap K L v)) := by
  obtain ⟨H,σ,τ,hσ,hs,he⟩ := e.companion hx hz
  obtain ⟨c,hc,hg'⟩ := scale_of_powers e.positive (hg.symm.trans he)
  have hca : IsAlgebraic K c := by
    apply IsAlgebraic.of_pow e.positive
    rw [hc]
    exact algebraic_iff_constant.mpr ⟨1,map_one _⟩
  obtain ⟨ζ,rfl⟩ := algebraic_iff_constant.mp hca
  have hζ : ζ ^ e.k = 1 := (algebraMap K L).injective (by rw [map_pow,map_one,hc])
  have hn : ζ ≠ 0 := by
    intro h
    rw [h,zero_pow e.positive.ne'] at hζ
    exact zero_ne_one hζ
  have hn' := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hn
  have hv : algebraMap K L ζ * algebraMap K L (v / ζ) = algebraMap K L v := by
    rw [← map_mul,mul_div_cancel₀ _ hn]
  refine (e.profile_scaled hi hx hζ v).symm.trans ?_
  rw [hg',← hv,profile_scale_eq hn',profile_scale_eq hn']
  obtain ⟨w,hw,hw'⟩ := hs (v/ζ)
  rw [← hσ,← hw]
  exact profile_copies σ τ H w (hw.trans hw'.symm)

end ER.Separated
