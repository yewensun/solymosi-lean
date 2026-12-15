import ER.SeparatedReduction

/-!
# Realizing an extraction over a Galois extension of K(X)

Any choice of scalar for an extracted row at a transcendental parameter
can be realized in an algebraic closure of K(X). Its chosen embedding into
the ambient field preserves the row. A larger extraction exponent in the
algebraic closure would give the same larger exponent in the ambient field.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {F : Biv K} {x : L}

/-- Pull back an extraction along an embedding of an algebraically closed
field that sends the chosen parameter to x and respects the base field. -/
theorem Extraction.lift_along {M : Type} [Field M] [Algebra K M] [IsAlgClosed M]
    (e : Extraction F x) {u : M} (σ : M →+* L)
    (hσ : σ.comp (aeval u : K[X] →ₐ[K] M).toRingHom = (aeval x).toRingHom) :
    ∃ e' : Extraction F u, e'.k = e.k ∧ e'.c = e.c ∧ e'.A = e.A ∧ e'.Q = e.Q ∧
      σ e'.a = e.a ∧ e'.H.map σ = e.H := by
  have hrow (P : Biv K) : (specializeY P u).map σ = specializeY P x := by
    rw [specializeY, Polynomial.map_map, hσ]
    rfl
  have hval (p : K[X]) : σ (aeval u p) = aeval x p := DFunLike.congr_fun hσ p
  have hc (c : K) : σ (algebraMap K M c) = algebraMap K L c := by
    rw [← aeval_C u c, hval, aeval_C]
  have ha : e.a ∈ Set.range σ := by
    let : Algebra M L := σ.toAlgebra
    change e.a ∈ Set.range (algebraMap M L)
    apply algebraic_iff_constant.mp
    apply IsAlgebraic.of_pow e.positive
    rw [e.scalar]
    exact algebraic_iff_constant.mpr ⟨aeval u e.A,hval _⟩
  obtain ⟨a,ha⟩ := ha
  let H := C a * specializeY e.Q u
  have hH : H.map σ = e.H := by
    rw [show H = _ from rfl, Polynomial.map_mul, Polynomial.map_C, ha, hrow, e.inner]
  have hn : a ≠ 0 := fun h => e.scalar_ne (by rw [← ha,h,map_zero])
  have hs : a ^ e.k = aeval u e.A := by
    apply σ.injective
    rw [map_pow, ha, hval, e.scalar]
  have ho : specializeY F u - C (algebraMap K M e.c) = H ^ e.k := by
    apply Polynomial.map_injective σ σ.injective
    rw [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_pow, hrow, hc, hH, e.outer]
  have hd : H.natDegree ≠ 0 := by
    rw [← natDegree_map σ, hH]
    exact e.nonconstant
  have hmax (m : ℕ) (b : K) (G : M[X])
      (he : specializeY F u - C (algebraMap K M b) = G ^ m) : m ≤ e.k := by
    apply e.maximal m b (G.map σ)
    have he' := congrArg (Polynomial.map σ) he
    rwa [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_pow, hrow, hc] at he'
  exact ⟨⟨e.k,e.c,e.A,e.Q,a,H,e.positive,e.normalized,e.nonzero,hn,hs,e.factor,rfl,
    ho,hd,hmax⟩,rfl,rfl,rfl,rfl,ha,hH⟩

/-- The auxiliary Galois extension can be chosen for every extraction
in any algebraically closed ambient field. -/
theorem Extraction.lift_galois [CharZero K] [IsAlgClosed L] (e : Extraction F x)
    (hx : Transcendental K x) :
    ∃ (M : Type) (_ : Field M) (_ : CharZero M) (_ : IsAlgClosed M) (_ : Algebra K M)
      (_ : Algebra (RatFunc K) M) (_ : IsScalarTower K (RatFunc K) M)
      (_ : IsGalois (RatFunc K) M) (u : M) (e' : Extraction F u) (σ : M →+* L),
      Transcendental K u ∧ u = algebraMap (RatFunc K) M RatFunc.X ∧
      (∀ v : K, σ (algebraMap K M v) = algebraMap K L v) ∧ e'.H.map σ = e.H := by
  let M := AlgebraicClosure (RatFunc K)
  let u := algebraMap (RatFunc K) M RatFunc.X
  have hi : Function.Injective (aeval x : K[X] →ₐ[K] L).toRingHom :=
    transcendental_iff_injective.mp hx
  let ι : RatFunc K →+* L := IsFractionRing.lift hi
  let : Algebra (RatFunc K) L := ι.toAlgebra
  let σ : M →ₐ[RatFunc K] L := IsAlgClosed.lift
  have hσ (p : K[X]) : σ (aeval u p) = aeval x p := by
    rw [show u = _ from rfl, aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap,
      σ.commutes]
    exact IsFractionRing.lift_algebraMap hi p
  have hu : Transcendental K u := by
    apply transcendental_iff_injective.mpr
    intro p q hpq
    apply (transcendental_iff_injective.mp hx)
    rw [← hσ, ← hσ, hpq]
  obtain ⟨e',_,_,_,_,_,he⟩ :=
    e.lift_along (u := u) σ.toRingHom (RingHom.ext hσ)
  refine ⟨M,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,u,e',σ.toRingHom,hu,rfl,fun v => ?_,he⟩
  change σ (algebraMap K M v) = _
  rw [← aeval_C u v, hσ, aeval_C]

end ER.Separated
