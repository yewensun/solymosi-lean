import ER.Dominates

/-!
Transcendence coordinates and dual derivations in characteristic zero.
Passing from a polynomial ring to the ambient function field factors through
a localization and a separable algebraic extension, both formally étale.
-/

namespace ER.FormFrame

open MvPolynomial KaehlerDifferential
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero k]
variable {ι : Type} {z : ι → K}

/-- The differentials of a transcendence basis form a basis of the
Kähler differential module, even for an infinite algebraic extension. -/
theorem exists_differential_basis (hz : IsTranscendenceBasis k z) :
    ∃ b : Module.Basis ι K Ω[K⁄k], ∀ i, b i = D k K (z i) := by
  let R := MvPolynomial ι k
  let A := Algebra.adjoin k (Set.range z)
  let F := IntermediateField.adjoin k (Set.range z)
  let e : R ≃ₐ[k] A := hz.1.aevalEquiv
  let _ : Algebra R F := ((algebraMap A F).comp e.toRingEquiv.toRingHom).toAlgebra
  let _ : Algebra R K := (aeval z : R →ₐ[k] K).toAlgebra
  have hRK : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq
    (fun x => ((aeval z : R →ₐ[k] K).commutes x).symm)
  have hRFK : IsScalarTower R F K := .of_algebraMap_eq' rfl
  have hfrac : IsFractionRing R F :=
    IsFractionRing.of_ringEquiv_left e.toRingEquiv (fun _ => rfl)
  have halg : Algebra.IsAlgebraic F K := hz.isAlgebraic_field
  have hloc : Algebra.FormallyEtale R F := .of_isLocalization (nonZeroDivisors R)
  have hsep : Algebra.FormallyEtale F K := .of_isSeparable F K
  have het : Algebra.FormallyEtale R K := .comp R F K
  let g := tensorKaehlerEquivOfFormallyEtale k R K
  refine ⟨((mvPolynomialBasis k ι).baseChange K).map g, ?_⟩
  intro i
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply]
  apply g.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  have hx : algebraMap R K (X i) = z i := aeval_X z i
  rw [← hx]
  exact (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k R K (X i)).symm

theorem derivation_ext (hz : IsTranscendenceBasis k z) {M : Type}
    [AddCommGroup M] [Module k M] [Module K M] [IsScalarTower k K M]
    {δ ε : Derivation k K M} (h : ∀ i, δ (z i) = ε (z i)) :
    δ = ε := by
  obtain ⟨b, hb⟩ := exists_differential_basis hz
  have heq : δ.liftKaehlerDifferential = ε.liftKaehlerDifferential := by
    apply b.ext
    intro i
    rw [hb, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D, h]
  exact δ.liftKaehlerDifferential_comp.symm.trans
    ((congrArg (fun f : Ω[K⁄k] →ₗ[K] M => f.compDer (D k K)) heq).trans
      ε.liftKaehlerDifferential_comp)

theorem exists_derivation (hz : IsTranscendenceBasis k z) {M : Type}
    [AddCommGroup M] [Module k M] [Module K M] [IsScalarTower k K M]
    (f : ι → M) : ∃! δ : Derivation k K M, ∀ i, δ (z i) = f i := by
  obtain ⟨b, hb⟩ := exists_differential_basis hz
  have hδ : ∀ i, ((b.constr K f).compDer (D k K)) (z i) = f i := by
    intro i
    change b.constr K f (D k K (z i)) = f i
    rw [← hb, Module.Basis.constr_basis]
  exact ⟨_, hδ, fun _ h => derivation_ext hz (fun i => (h i).trans (hδ i).symm)⟩

open UniformBombieriLang.BirationalTypes

section Finite

variable {n : ℕ} {x y : Fin n → K} {δ ε : Fin n → Derivation k K K}

noncomputable abbrev jacobian (δ : Fin n → Derivation k K K) (x : Fin n → K) :
    Matrix (Fin n) (Fin n) K := Matrix.of fun i j => δ i (x j)

theorem exists_dual (hx : IsTranscendenceBasis k x) :
    ∃ δ : Fin n → Derivation k K K, jacobian δ x = 1 := by
  have h (i : Fin n) := (exists_derivation hx
    ((1 : Matrix (Fin n) (Fin n) K) i)).exists
  choose δ hδ using h
  exact ⟨δ, Matrix.ext hδ⟩

theorem dual_unique (hx : IsTranscendenceBasis k x)
    (hδ : jacobian δ x = 1) (hε : jacobian ε x = 1) : δ = ε := by
  funext i
  exact derivation_ext hx (fun j => congrArg (fun A => A i j) (hδ.trans hε.symm))

/-- Every derivation expands in the dual frame. -/
theorem chain_rule (hx : IsTranscendenceBasis k x) (hδ : jacobian δ x = 1)
    (d : Derivation k K K) (v : K) : d v = ∑ i, d (x i) * δ i v := by
  have hcomp (i j : Fin n) : δ i (x j) = if i = j then 1 else 0 :=
    (congrArg (fun A => A i j) hδ).trans Matrix.one_apply
  have heq : d = ∑ i, d (x i) • δ i := by
    apply derivation_ext hx
    intro j
    simp [Derivation.smul_apply, hcomp]
  calc
    d v = (∑ i, d (x i) • δ i) v := Derivation.congr_fun heq v
    _ = _ := by simp [Derivation.smul_apply]

theorem jacobian_mul (hx : IsTranscendenceBasis k x) (hδ : jacobian δ x = 1)
    (ε : Fin n → Derivation k K K) (v : Fin n → K) :
    jacobian ε x * jacobian δ v = jacobian ε v := by
  ext i j
  exact (chain_rule hx hδ (ε i) (v j)).symm

theorem det_mul (hx : IsTranscendenceBasis k x) (hδ : jacobian δ x = 1)
    (ε : Fin n → Derivation k K K) (v : Fin n → K) :
    (jacobian ε x).det * (jacobian δ v).det = (jacobian ε v).det := by
  rw [← Matrix.det_mul, jacobian_mul hx hδ]

theorem det_ne_zero (hx : IsTranscendenceBasis k x) (hδ : jacobian δ x = 1)
    (hε : jacobian ε y = 1) : (jacobian ε x).det ≠ 0 := by
  have h := det_mul hx hδ ε y
  rw [hε, Matrix.det_one] at h
  exact left_ne_zero_of_mul (h ▸ one_ne_zero)

/-- An m-canonical coefficient transforms by the m-th power of the
transition determinant. The same valuation witnesses work in the new frame. -/
theorem regular_change (hx : IsTranscendenceBasis k x) (hδ : jacobian δ x = 1)
    (ε : Fin n → Derivation k K K) {m : ℕ} {g : K} (hg : Regular δ m g) :
    Regular ε m (g * (jacobian ε x).det ^ m) := by
  intro O hO hk
  obtain ⟨a, u, hu⟩ := hg O hO hk
  let v : Fin n → K := fun i => u i
  change g = (a : K) * (jacobian δ v).det ^ m at hu
  refine ⟨a, u, ?_⟩
  change _ = (a : K) * (jacobian ε v).det ^ m
  rw [← det_mul hx hδ ε v, mul_pow, hu]
  ring

theorem regular_change_iff (hx : IsTranscendenceBasis k x) (hδ : jacobian δ x = 1)
    (hy : IsTranscendenceBasis k y) (hε : jacobian ε y = 1) {m : ℕ} {g : K} :
    Regular ε m (g * (jacobian ε x).det ^ m) ↔ Regular δ m g := by
  refine ⟨fun h => ?_, regular_change hx hδ ε⟩
  have hh := regular_change hy hε δ h
  rwa [mul_assoc, ← mul_pow, det_mul hx hδ, hε, Matrix.det_one, one_pow, mul_one] at hh

/-- A list of the right length is a transcendence basis once its Jacobian
has full rank. A residual transcendental variable would admit a nonzero
derivation killing that list, contradicting the chain rule. -/
theorem basis_of_det (hx : IsTranscendenceBasis k x) (hy : (jacobian ε y).det ≠ 0) :
    IsTranscendenceBasis k y := by
  obtain ⟨δ, hδ⟩ := exists_dual hx
  have hu : IsUnit (jacobian δ y) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact right_ne_zero_of_mul ((det_mul hx hδ ε y).symm ▸ hy)
  let F := IntermediateField.adjoin k (Set.range y)
  have halg : Algebra.IsAlgebraic F K := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
    apply hs.isEmpty_iff_isAlgebraic.mp
    constructor
    intro a
    obtain ⟨d, hd, _⟩ := exists_derivation hs (fun _ => (1 : K))
    let d' := d.restrictScalars k
    have hz (j : Fin n) : d' (y j) = 0 := by
      exact d.map_algebraMap (⟨y j, IntermediateField.subset_adjoin k (Set.range y)
        (Set.mem_range_self j)⟩ : F)
    have hc : (fun i => d' (x i)) = (0 : Fin n → K) := by
      apply Matrix.vecMul_injective_of_isUnit hu
      dsimp only
      rw [Matrix.zero_vecMul]
      funext j
      exact (chain_rule hx hδ d' (y j)).symm.trans (hz j)
    have hd' : d' = 0 := derivation_ext hx (fun i => congrFun hc i)
    exact one_ne_zero ((hd a).symm.trans (Derivation.congr_fun hd' (a : K)))
  have ha : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y)) K :=
    .trans _ F _
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k y
    hx.cardinalMk_eq_trdeg.le

/-- Turn regular coefficients in any nonsingular frame into coefficients in
the frame dual to the chosen ratios. -/
theorem regular_normalize (hy : IsTranscendenceBasis k y) (hδ : jacobian δ y = 1)
    (he : (jacobian ε y).det ≠ 0) {m : ℕ} {g : K} (hg : Regular ε m g) :
    Regular δ m (g / (jacobian ε y).det ^ m) := by
  intro O hO hk
  obtain ⟨a, u, hu⟩ := hg O hO hk
  let v : Fin n → K := fun i => u i
  change g = (a : K) * (jacobian ε v).det ^ m at hu
  refine ⟨a, u, ?_⟩
  change _ = (a : K) * (jacobian δ v).det ^ m
  rw [div_eq_iff (pow_ne_zero _ he), hu, ← det_mul hy hδ ε v, mul_pow]
  ring

/-- The formal general-type criterion from a nonzero maximal minor of the
derivatives of pluricanonical ratios. -/
theorem generalType_of_det (hfg : (⊤ : IntermediateField k K).FG)
    (hx : IsTranscendenceBasis k x) (he : (jacobian ε y).det ≠ 0)
    {m : ℕ} {g : K} (hm : 0 < m) (hg : g ≠ 0)
    (hr : Regular ε m g) (hry : ∀ i, Regular ε m (g * y i)) :
    GeneralType k K := by
  have hy := basis_of_det hx he
  obtain ⟨δ, hδ⟩ := exists_dual hy
  refine ⟨hfg, n, y, δ, m, g / (jacobian ε y).det ^ m, hy, hδ, hm,
    div_ne_zero hg (pow_ne_zero _ he), regular_normalize hy hδ he hr, ?_⟩
  intro i
  rw [← mul_div_right_comm]
  exact regular_normalize hy hδ he (hry i)

end Finite

section Valuations

variable {L : Type} [Field L]

/-- Divisibility inside a restricted valuation ring can be tested upstairs. -/
private theorem comap_dvd (O : ValuationSubring L) (f : K →+* L)
    (a b : O.comap f)
    (h : (⟨f a, a.property⟩ : O) ∣ (⟨f b, b.property⟩ : O)) : a ∣ b := by
  obtain ⟨u, hu⟩ := h
  have he : f b = f a * (u : L) := congrArg Subtype.val hu
  by_cases ha : (a : K) = 0
  · have hb : (b : K) = 0 := f.injective (by rw [he, ha, map_zero, zero_mul])
    have hz : b = 0 := Subtype.ext hb
    rw [hz]
    exact dvd_zero _
  have hn : f a ≠ 0 := map_ne_zero_of_mem_nonZeroDivisors f f.injective
    (mem_nonZeroDivisors_iff_ne_zero.mpr ha)
  have hm : (b : K) / (a : K) ∈ O.comap f := by
    rw [ValuationSubring.mem_comap, map_div₀, he, mul_div_cancel_left₀ _ hn]
    exact u.property
  exact ⟨⟨_, hm⟩, Subtype.ext (mul_div_cancel₀ _ ha).symm⟩

/-- Restriction of a discrete valuation to a subfield is discrete or trivial.
Choose in every ideal an element with minimum upstairs valuation. -/
theorem comap_discrete_or_full (O : ValuationSubring L) (hO : IsDiscreteValuationRing O)
    (f : K →+* L) :
    IsDiscreteValuationRing (O.comap f) ∨ ∀ x, f x ∈ O := by
  let A := O.comap f
  by_cases hfield : IsField A
  · right
    intro x
    change x ∈ A
    rcases A.mem_or_inv_mem x with h | h
    · exact h
    by_cases hx : x = 0
    · rw [hx]; exact A.zero_mem
    have ha : (⟨x⁻¹, h⟩ : A) ≠ 0 := fun e => inv_ne_zero hx (congrArg Subtype.val e)
    obtain ⟨y, hy⟩ := hfield.mul_inv_cancel ha
    have hxy : x⁻¹ * (y : K) = 1 := congrArg Subtype.val hy
    have he : (y : K) = x :=
      mul_left_cancel₀ (inv_ne_zero hx) (hxy.trans (inv_mul_cancel₀ hx).symm)
    exact he ▸ y.property
  left
  have hpid : IsPrincipalIdealRing A := by
    constructor
    intro I
    let v (a : I) := IsDiscreteValuationRing.addVal O ⟨f a.val, a.val.property⟩
    let s := Set.range v
    obtain ⟨y, hy⟩ := wellFounded_lt.min_mem s (Set.range_nonempty v)
    refine ⟨⟨y.val, le_antisymm ?_
      ((Ideal.span_singleton_le_iff_mem I).mpr y.property)⟩⟩
    intro b hb
    apply Ideal.mem_span_singleton.mpr
    apply comap_dvd O f
    apply IsDiscreteValuationRing.addVal_le_iff_dvd.mp
    change v y ≤ v ⟨b, hb⟩
    rw [hy]
    exact le_of_not_gt (wellFounded_lt.not_lt_min s (Set.mem_range_self ⟨b, hb⟩))
  exact IsDiscreteValuationRing.mk (IsLocalRing.isField_iff_maximalIdeal_eq.not.mp hfield)

end Valuations

section Extension

variable {n : ℕ} {x : Fin n → K} {δ : Fin n → Derivation k K K}
variable {L : Type} [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
variable {ε : Fin n → Derivation k L L}

/-- Dual frames with identical coordinates under a field embedding intertwine
the derivatives of all elements of the smaller field. -/
theorem dual_algebraMap (hx : IsTranscendenceBasis k x) (hδ : jacobian δ x = 1)
    (hε : jacobian ε (algebraMap K L ∘ x) = 1) (i : Fin n) (v : K) :
    ε i (algebraMap K L v) = algebraMap K L (δ i v) := by
  have he : Derivation.compAlgebraMap K (ε i) =
      (Algebra.linearMap K L).compDer (δ i) := by
    apply derivation_ext hx
    intro j
    have hmat : jacobian ε (algebraMap K L ∘ x) =
        (algebraMap K L).mapMatrix (jacobian δ x) := by rw [hδ, hε, map_one]
    exact congrArg (fun A => A i j) hmat
  exact Derivation.congr_fun he v

/-- Regularity pulls back along a field embedding with compatible frames.
In the trivial restriction case, the coordinates themselves lie in the ring. -/
theorem regular_algebraMap (hx : IsTranscendenceBasis k x) (hδ : jacobian δ x = 1)
    (hε : jacobian ε (algebraMap K L ∘ x) = 1) {m : ℕ} {g : K}
    (hg : Regular δ m g) : Regular ε m (algebraMap K L g) := by
  intro O hO hk
  rcases comap_discrete_or_full O hO (algebraMap K L) with hA | hall
  · have hk' (c : k) : algebraMap k K c ∈ O.comap (algebraMap K L) := by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
      exact hk c
    obtain ⟨a, u, hu⟩ := hg _ hA hk'
    let v : Fin n → K := fun i => u i
    change g = (a : K) * (jacobian δ v).det ^ m at hu
    refine ⟨⟨algebraMap K L a, a.property⟩,
      fun i => ⟨algebraMap K L (u i), (u i).property⟩, ?_⟩
    change _ = algebraMap K L a * (jacobian ε (algebraMap K L ∘ v)).det ^ m
    have hmat : (algebraMap K L).mapMatrix (jacobian δ v) =
        jacobian ε (algebraMap K L ∘ v) :=
      Matrix.ext (fun i j => (dual_algebraMap hx hδ hε i (v j)).symm)
    rw [hu, map_mul, map_pow, RingHom.map_det, hmat]
  · refine ⟨⟨_, hall g⟩, fun i => ⟨_, hall (x i)⟩, ?_⟩
    change _ = algebraMap K L g * (jacobian ε (algebraMap K L ∘ x)).det ^ m
    rw [hε, Matrix.det_one, one_pow, mul_one]

/-- Allow an extension of the constants at the same time, as long as the
images of the chosen coordinates still admit the specified dual frame. -/
theorem regular_base_change {k' : Type} [Field k'] [Algebra k k'] [Algebra k' L]
    [IsScalarTower k k' L] {ε' : Fin n → Derivation k' L L}
    (hx : IsTranscendenceBasis k x) (hδ : jacobian δ x = 1)
    (hε' : jacobian ε' (algebraMap K L ∘ x) = 1) {m : ℕ} {g : K}
    (hg : Regular δ m g) : Regular ε' m (algebraMap K L g) := by
  intro O hO hk'
  have hk (c : k) : algebraMap k L c ∈ O := by
    rw [IsScalarTower.algebraMap_apply k k' L]
    exact hk' _
  exact regular_algebraMap (ε := fun i => (ε' i).restrictScalars k)
    hx hδ hε' hg O hO hk

section Constants

variable {k' : Type} [Field k'] [Algebra k k'] [Algebra k' L] [IsScalarTower k k' L]

/-- It suffices to check that one transcendence basis remains a basis after
changing constants. The transition determinant stays nonzero under the embedding. -/
theorem basis_base_change (hx : IsTranscendenceBasis k x)
    (hx' : IsTranscendenceBasis k' (algebraMap K L ∘ x))
    {r : ℕ} {z : Fin r → K} (hz : IsTranscendenceBasis k z) :
    IsTranscendenceBasis k' (algebraMap K L ∘ z) := by
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  have he : n = r := by simpa using hx.cardinalMk_eq_trdeg.trans hz.cardinalMk_eq_trdeg.symm
  subst r
  obtain ⟨d, hd⟩ := exists_dual hx
  obtain ⟨e, he⟩ := exists_dual hx'
  obtain ⟨g, hg⟩ := exists_dual hz
  have hmat : jacobian e (algebraMap K L ∘ z) =
      (algebraMap K L).mapMatrix (jacobian d z) :=
    Matrix.ext fun i j => dual_algebraMap (ε := fun i => (e i).restrictScalars k)
      hx hd he i (z j)
  apply basis_of_det (ε := e) hx'
  rw [hmat, ← RingHom.map_det, map_ne_zero_iff _ (algebraMap K L).injective]
  exact det_ne_zero hz hg hd

/-- General type survives extensions of the constants and of the function
field whenever one transcendence basis survives and the new field is FG. -/
theorem generalType_base_change (hx : IsTranscendenceBasis k x)
    (hx' : IsTranscendenceBasis k' (algebraMap K L ∘ x))
    (hfg : (⊤ : IntermediateField k' L).FG) (hK : GeneralType k K) :
    GeneralType k' L := by
  have : CharZero k' := charZero_of_injective_algebraMap (algebraMap k k').injective
  obtain ⟨_, r, z, d, m, g, hz, hd, hm, hg, hr, hzr⟩ := hK
  have hy := basis_base_change hx hx' hz
  obtain ⟨e, he⟩ := exists_dual hy
  refine ⟨hfg, r, _, e, m, algebraMap K L g, hy, he, hm,
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr hg,
    regular_base_change hz hd he hr, ?_⟩
  intro i
  rw [Function.comp_apply, ← map_mul]
  exact regular_base_change hz hd he (hzr i)

end Constants

/-- Finite extensions preserve the full arithmetic general-type predicate. -/
theorem generalType_finite [FiniteDimensional K L] (hK : GeneralType k K) :
    GeneralType k L := by
  obtain ⟨hfg, n, z, d, m, g, hz, hd, hm, hg, hr, hzr⟩ := hK
  have hft := IntermediateField.fg_top_iff.mp hfg
  have ht : (⊤ : IntermediateField k L).FG :=
    IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.comp k K L)
  have hy : IsTranscendenceBasis k (algebraMap K L ∘ z) := hz.algebraMap_comp
  obtain ⟨e, he⟩ := exists_dual hy
  refine ⟨ht, n, _, e, m, algebraMap K L g, hy, he, hm,
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr hg,
    regular_algebraMap hz hd he hr, ?_⟩
  intro i
  rw [Function.comp_apply, ← map_mul]
  exact regular_algebraMap hz hd he (hzr i)

end Extension

section Complex

variable {F E : Type} [Field F] [Field E] [Algebra ℂ F] [Algebra ℂ E]
    [Algebra F E] [IsScalarTower ℂ F E] [Algebra.IsAlgebraic F E]

/-- The geometric data used by the arithmetic theorem pass to any algebraic
extension of the function field. Finite generation upstairs is separate. -/
theorem pluricanonical_algebraic (hF : PluricanonicalData F) : PluricanonicalData E := by
  obtain ⟨n, x, δ, m, g, hx, hδ, hm, hg, hr, hxr⟩ := hF
  have hy : IsTranscendenceBasis ℂ (algebraMap F E ∘ x) := hx.algebraMap_comp
  obtain ⟨ε, hε⟩ := exists_dual hy
  refine ⟨n, _, ε, m, algebraMap F E g, hy, hε, hm,
    (map_ne_zero_iff _ (algebraMap F E).injective).mpr hg,
    regular_algebraMap hx hδ hε hr, ?_⟩
  intro i
  rw [Function.comp_apply, ← map_mul]
  exact regular_algebraMap hx hδ hε (hxr i)

end Complex

end ER.FormFrame
