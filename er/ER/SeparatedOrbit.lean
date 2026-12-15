import ER.SeparatedGalois
import ER.SeparatedPair

/-!
# All root-of-unity multiples of the scalar are conjugates

The orbit of the scalar is contained in the k-th roots of its k-th power.
For each element of the orbit its quotient by the scalar lies in the
constant field. Consequently the product of the d distinct elements of
the orbit is a nonzero constant multiple of the d-th power of the scalar.
The product is Galois invariant, so k divides d by indecomposability.
There are at most k roots, giving equality of the two sets.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
  {F : Biv K} {x : L}

theorem Extraction.scalar_pow_fixed (e : Extraction F x)
    (hX : x = algebraMap (RatFunc K) L RatFunc.X)
    (σ : L ≃ₐ[RatFunc K] L) : (σ e.a) ^ e.k = e.a ^ e.k := by
  have h := fixes_row σ hX (xp e.A)
  rw [specializeY_xp_base, Polynomial.map_C] at h
  rw [← map_pow, e.scalar]
  exact C_injective h

variable [IsAlgClosed K]

/-- The conjugation ratio of every k-th root is the same, because all
k-th roots of unity are constants. -/
theorem Extraction.conjugate_ratio (e : Extraction F x) {z : L}
    (hz : z ^ e.k = e.a ^ e.k) (σ : L ≃ₐ[RatFunc K] L) :
    z * σ e.a = σ z * e.a := by
  have hc : z / e.a ∈ Set.range (algebraMap K L) := by
    apply algebraic_iff_constant.mp
    apply IsAlgebraic.of_pow e.positive
    rw [div_pow, hz, div_self (pow_ne_zero _ e.scalar_ne)]
    exact isAlgebraic_one
  have he : σ (z / e.a) = z / e.a := by
    obtain ⟨c,hc⟩ := hc
    rw [← hc, fixes_constant]
  rw [map_div₀] at he
  have hn := (map_ne_zero_iff σ σ.injective).mpr e.scalar_ne
  exact ((div_eq_div_iff hn e.scalar_ne).mp he).symm

variable [CharZero K] [IsGalois (RatFunc K) L]

/-- The scalar orbit is the entire fiber of the k-th power map. -/
theorem Extraction.exists_conjugate_of_pow_eq (e : Extraction F x)
    (hi : ER.IndecompOver F) (hx : Transcendental K x)
    (hX : x = algebraMap (RatFunc K) L RatFunc.X)
    {w : L} (hw : w ^ e.k = e.a ^ e.k) :
    ∃ σ : L ≃ₐ[RatFunc K] L, σ e.a = w := by
  classical
  let s := (nthRoots e.k (e.a ^ e.k)).toFinset
  let t := s.filter fun z => ∃ σ : L ≃ₐ[RatFunc K] L, σ e.a = z
  have hs (z : L) : z ∈ s ↔ z ^ e.k = e.a ^ e.k :=
    Multiset.mem_toFinset.trans (mem_nthRoots e.positive)
  have ht (z : L) : z ∈ t ↔ ∃ σ : L ≃ₐ[RatFunc K] L, σ e.a = z := by
    refine ⟨fun h => (Finset.mem_filter.mp h).2, ?_⟩
    rintro ⟨σ,rfl⟩
    exact Finset.mem_filter.mpr ⟨(hs _).mpr (e.scalar_pow_fixed hX σ),σ,rfl⟩
  have htpos : 0 < t.card :=
    Finset.card_pos.mpr ⟨e.a,(ht _).mpr ⟨AlgEquiv.refl,rfl⟩⟩
  have htne : (∏ z ∈ t, z) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    obtain ⟨σ,rfl⟩ := (ht z).mp hz
    exact (map_ne_zero_iff σ σ.injective).mpr e.scalar_ne
  have hfix (σ : L ≃ₐ[RatFunc K] L) : σ (e.a ^ t.card) = e.a ^ t.card := by
    have hstable (τ : L ≃ₐ[RatFunc K] L) (z : L) (hz : z ∈ t) : τ z ∈ t := by
      obtain ⟨ρ,rfl⟩ := (ht z).mp hz
      exact (ht _).mpr ⟨ρ.trans τ,rfl⟩
    have hperm : (∏ z ∈ t, σ z) = ∏ z ∈ t, z :=
      Finset.prod_bij (fun z _ => σ z) (hstable σ)
        (fun _ _ _ _ h => σ.injective h)
        (fun z hz => ⟨σ.symm z,hstable σ.symm z hz,σ.apply_symm_apply z⟩) (fun _ _ => rfl)
    have he : (∏ z ∈ t, z * σ e.a) = ∏ z ∈ t, σ z * e.a := by
      apply Finset.prod_congr rfl
      intro z hz
      exact e.conjugate_ratio ((hs _).mp (Finset.mem_filter.mp hz).1) σ
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_const, hperm] at he
    rw [map_pow]
    exact mul_left_cancel₀ htne he
  have hlow := Nat.le_of_dvd htpos (e.dvd_of_scalar_pow_fixed hi hx hX hfix)
  have hupp : s.card ≤ e.k :=
    (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)
  have heq : t = s := Finset.eq_of_subset_of_card_le
    (Finset.filter_subset _ _) (hupp.trans hlow)
  exact (ht w).mp (heq.symm ▸ (hs w).mpr hw)

/-- Every k-th root of unity acts on the extracted scalar by conjugation. -/
theorem Extraction.exists_scalar_conjugate (e : Extraction F x)
    (hi : ER.IndecompOver F) (hx : Transcendental K x)
    (hX : x = algebraMap (RatFunc K) L RatFunc.X)
    {ζ : L} (hζ : ζ ^ e.k = 1) :
    ∃ σ : L ≃ₐ[RatFunc K] L, σ e.a = ζ * e.a :=
  e.exists_conjugate_of_pow_eq hi hx hX (by rw [mul_pow,hζ,one_mul])

end ER.Separated
