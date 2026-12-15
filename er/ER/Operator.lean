import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Weighted composition and collision operators on complex L² spaces

A slot has a measurable level map and a complex multiplier. If the
pushforward measure weighted by the modulus squared is at most K² times
the level measure, its weighted composition operator has norm at most K.
The adjoint pushes back to the common level. Composing two slots gives
the collision operator. All measures and maps here are genuine mathlib
objects, and zero multipliers are allowed on sets of positive measure.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace ER.Operator

abbrev Hilbert {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℂ 2 μ

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}

theorem square_norm {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) hf]
  simpa only [ENNReal.toReal_ofNat, one_div, Nat.cast_ofNat, ENNReal.rpow_two] using
    (ENNReal.rpow_inv_natCast_pow (n := 2) (by simp) (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ))

/-- The density assumption is an inequality of measures. The level measure
can in particular be planar area on the complex line. -/
structure Slot (μ : Measure X) (ν : Measure Y) where
  level : X → Y
  weight : X → ℂ
  K : ℝ
  nonneg : 0 ≤ K
  hlevel : Measurable level
  hweight : Measurable weight
  push : (μ.withDensity (fun x => ‖weight x‖ₑ ^ 2)).map level ≤
    (ENNReal.ofReal K)^2 • ν

namespace Slot

variable (A : Slot μ ν)

def pull (g : Y → ℂ) (x : X) : ℂ := A.weight x * g (A.level x)

theorem pull_measurable (g : Hilbert ν) : Measurable (A.pull g) :=
  A.hweight.mul ((Lp.stronglyMeasurable g).measurable.comp A.hlevel)

/-- Pullback respects equality almost everywhere, including when unweighted
pushforward is singular on the zero set of the multiplier. -/
theorem pull_congr {f g : Y → ℂ} (h : f =ᵐ[ν] g) : A.pull f =ᵐ[μ] A.pull g := by
  have he : ∀ᵐ y ∂(μ.withDensity (fun x => ‖A.weight x‖ₑ ^ 2)).map A.level, f y = g y :=
    h.filter_mono ((ae_mono A.push).trans (Measure.ae_smul_measure_le _))
  have hp := ae_of_ae_map A.hlevel.aemeasurable he
  rw [ae_withDensity_iff (A.hweight.enorm.pow_const (2 : ℕ))] at hp
  filter_upwards [hp] with x hx
  unfold pull
  by_cases hw : A.weight x = 0
  · simp [hw]
  · rw [hx (pow_ne_zero _ (enorm_ne_zero.mpr hw))]

theorem pull_sq_le (g : Hilbert ν) :
    eLpNorm (A.pull g) 2 μ ^ 2 ≤ (ENNReal.ofReal A.K)^2 * eLpNorm g 2 ν ^ 2 := by
  rw [square_norm (A.pull_measurable g).aestronglyMeasurable, square_norm (Lp.aestronglyMeasurable g)]
  let F (y : Y) := ‖g y‖ₑ ^ 2
  have hF : Measurable F := (Lp.stronglyMeasurable g).measurable.enorm.pow_const _
  calc
    _ = ∫⁻ y, F y ∂(μ.withDensity (fun x => ‖A.weight x‖ₑ ^ 2)).map A.level := by
      rw [lintegral_map hF A.hlevel,
        lintegral_withDensity_eq_lintegral_mul μ (A.hweight.enorm.pow_const (2 : ℕ))
          (show Measurable (fun x => F (A.level x)) from hF.comp A.hlevel)]
      simp only [pull, enorm_mul, mul_pow, Pi.mul_apply, F]
    _ ≤ ∫⁻ y, F y ∂((ENNReal.ofReal A.K)^2 • ν) := lintegral_mono' A.push le_rfl
    _ = _ := by rw [lintegral_smul_measure]; rfl

theorem pull_mem (g : Hilbert ν) : MemLp (A.pull g) 2 μ := by
  refine lt_top_iff_ne_top.mpr ?_
  intro h
  have he := A.pull_sq_le g
  rw [h, ENNReal.top_pow (by simp)] at he
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top g)) (top_unique he)

def linear : Hilbert ν →ₗ[ℂ] Hilbert μ where
  toFun g := (A.pull_mem g).toLp (A.pull g)
  map_add' f g := by
    apply Lp.ext
    refine (A.pull_mem (f + g)).coeFn_toLp.trans ?_
    refine (A.pull_congr (Lp.coeFn_add f g)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [(A.pull_mem f).coeFn_toLp, (A.pull_mem g).coeFn_toLp] with x hf hg
    simp only [Pi.add_apply, hf, hg, pull, mul_add]
  map_smul' c g := by
    apply Lp.ext
    refine (A.pull_mem (c • g)).coeFn_toLp.trans ?_
    refine (A.pull_congr (Lp.coeFn_smul c g)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [(A.pull_mem g).coeFn_toLp] with x hg
    simp only [Pi.smul_apply, hg, pull, smul_eq_mul, RingHom.id_apply]
    ring

theorem linear_bound (g : Hilbert ν) : ‖A.linear g‖ ≤ A.K * ‖g‖ := by
  change ‖(A.pull_mem g).toLp (A.pull g)‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def]
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top g))) (A.pull_sq_le g)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal A.nonneg, ← mul_pow] at h
  exact le_of_sq_le_sq h (mul_nonneg A.nonneg ENNReal.toReal_nonneg)

/-- Weighted composition on complex L². -/
def composition : Hilbert ν →L[ℂ] Hilbert μ :=
  A.linear.mkContinuous A.K A.linear_bound

theorem composition_apply (g : Hilbert ν) :
    A.composition g =ᵐ[μ] (fun x => A.weight x * g (A.level x)) :=
  (A.pull_mem g).coeFn_toLp

theorem composition_norm : ‖A.composition‖ ≤ A.K :=
  A.linear.mkContinuous_norm_le A.nonneg A.linear_bound

/-- Pushforward to the level in the weak sense. -/
def transfer : Hilbert μ →L[ℂ] Hilbert ν := ContinuousLinearMap.adjoint A.composition

theorem transfer_norm : ‖A.transfer‖ ≤ A.K := by
  rw [transfer, ContinuousLinearMap.adjoint.norm_map]
  exact A.composition_norm

theorem transfer_pairing (f : Hilbert μ) (g : Hilbert ν) :
    inner ℂ (A.transfer f) g =
      ∫ x, inner ℂ (f x) (A.weight x * g (A.level x)) ∂μ := by
  rw [transfer, ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.composition_apply g] with x hx
  rw [hx]

variable (B : Slot ρ ν)

/-- Two slots factored through one common level space. -/
def collision : Hilbert μ →L[ℂ] Hilbert ρ := B.composition.comp A.transfer

theorem collision_norm : ‖A.collision B‖ ≤ B.K * A.K :=
  (B.composition.opNorm_comp_le A.transfer).trans
    (mul_le_mul B.composition_norm A.transfer_norm (norm_nonneg _) B.nonneg)

theorem collision_pairing (f : Hilbert μ) (g : Hilbert ρ) :
    inner ℂ (A.collision B f) g = inner ℂ (A.transfer f) (B.transfer g) := by
  exact (ContinuousLinearMap.adjoint_inner_right B.composition (A.transfer f) g).symm

theorem collision_cauchy (f : Hilbert μ) (g : Hilbert ρ) :
    ‖inner ℂ (A.collision B f) g‖ ≤ B.K * A.K * ‖f‖ * ‖g‖ := by
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact ((A.collision B).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (A.collision_norm B) (norm_nonneg _))

variable {U : Type*} [MeasurableSpace U] (σ : Measure U)

/-- Add unchanged live coordinates to both the input and level spaces.
The exact same density bound works on the product measure. -/
def extend [SFinite μ] [SFinite σ] : Slot (μ.prod σ) (ν.prod σ) where
  level := Prod.map A.level id
  weight z := A.weight z.1
  K := A.K
  nonneg := A.nonneg
  hlevel := A.hlevel.prodMap measurable_id
  hweight := A.hweight.comp measurable_fst
  push := by
    have hp := Measure.prod_mono A.push (le_refl σ)
    rw [Measure.prod_smul_left] at hp
    have hm := Measure.map_prod_map
      (μ.withDensity fun x => ‖A.weight x‖ₑ ^ 2) σ A.hlevel measurable_id
    rw [Measure.map_id, prod_withDensity_left (A.hweight.enorm.pow_const (2 : ℕ))] at hm
    exact hm.ge.trans hp

/-- The bound for a collision with any number of unchanged coordinates. -/
theorem extended_collision_norm [SFinite μ] [SFinite ρ] [SFinite σ] :
    ‖(A.extend σ).collision (B.extend σ)‖ ≤ B.K * A.K :=
  (A.extend σ).collision_norm (B.extend σ)

/-- A fresh boundary variable is inserted by tensoring with the indicator
of a finite-measure shell. Its adjoint contracts a set-aside variable. -/
def boundary (μ : Measure X) [SFinite σ] (s : Set U)
    (hs : MeasurableSet s) (hfin : σ s ≠ ∞) : Slot (μ.prod σ) μ where
  level := Prod.fst
  weight z := s.indicator (fun _ => (1 : ℂ)) z.2
  K := Real.sqrt (σ s).toReal
  nonneg := Real.sqrt_nonneg _
  hlevel := measurable_fst
  hweight := (measurable_const.indicator hs).comp measurable_snd
  push := by
    have he : (fun z : X × U => ‖s.indicator (fun _ => (1 : ℂ)) z.2‖ₑ ^ 2) =
        (fun z => s.indicator (1 : U → ℝ≥0∞) z.2) := by
      funext z
      by_cases h : z.2 ∈ s <;> simp [h]
    rw [he, ← prod_withDensity_right ((measurable_one : Measurable (1 : U → ℝ≥0∞)).indicator hs),
      Measure.map_fst_prod, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_indicator_one hs, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]

theorem boundary_norms (μ : Measure X) [SFinite σ] (s : Set U)
    (hs : MeasurableSet s) (hfin : σ s ≠ ∞) :
    ‖(boundary σ μ s hs hfin).composition‖ ≤ Real.sqrt (σ s).toReal ∧
    ‖(boundary σ μ s hs hfin).transfer‖ ≤ Real.sqrt (σ s).toReal :=
  ⟨(boundary σ μ s hs hfin).composition_norm, (boundary σ μ s hs hfin).transfer_norm⟩

end Slot

namespace Schur

/-! For crossed kernels the useful hypothesis is domination of both
marginals of a positive measure on the incidence correspondence.
No absolute continuity on the product is needed. -/

/-- An unweighted map under a marginal bound. -/
def projection (ρ : Measure Z) (μ : Measure X) (p : Z → X) (hp : Measurable p)
    (C : ℝ) (hC : 0 ≤ C) (hm : ρ.map p ≤ ENNReal.ofReal C • μ) : Slot ρ μ where
  level := p
  weight _ := 1
  K := Real.sqrt C
  nonneg := Real.sqrt_nonneg _
  hlevel := hp
  hweight := measurable_const
  push := by
    have he : (fun _ : Z => ‖(1 : ℂ)‖ₑ ^ 2) = (1 : Z → ℝ≥0∞) := by
      funext z
      simp
    rw [he, withDensity_one, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hC]
    exact hm

/-- Schur's estimate for a positive measure on a relation, in the
two-map formulation. The choice of coordinate projections gives the
row and column version on a product space, including singular kernels. -/
theorem bound (p : Z → X) (q : Z → Y) (hp : Measurable p) (hq : Measurable q)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hm : ρ.map p ≤ ENNReal.ofReal C • μ) (hn : ρ.map q ≤ ENNReal.ofReal D • ν)
    (f : Hilbert μ) (g : Hilbert ν) :
    ‖∫ z, inner ℂ (f (p z)) (g (q z)) ∂ρ‖ ≤
      Real.sqrt C * Real.sqrt D * ‖f‖ * ‖g‖ := by
  let P := projection ρ μ p hp C hC hm
  let Q := projection ρ ν q hq D hD hn
  have he : (∫ z, inner ℂ (f (p z)) (g (q z)) ∂ρ) =
      inner ℂ (P.composition f) (Q.composition g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [P.composition_apply f, Q.composition_apply g] with z hz hw
    rw [hz, hw]
    simp [P, Q, projection]
  rw [he, show Real.sqrt C * Real.sqrt D * ‖f‖ * ‖g‖ =
      (Real.sqrt C * ‖f‖) * (Real.sqrt D * ‖g‖) by ring]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (P.linear_bound f) (Q.linear_bound g) (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

end Schur

namespace Sweep

/-! The Hilbert spaces of successive cuts may differ. The following
composition makes no identification of them and permits boundary maps
to be included as individual steps. -/

variable {α : ℕ → Type*} [∀ i, MeasurableSpace (α i)]
  {m : ∀ i, Measure (α i)}
  (T : ∀ i, Hilbert (m i) →L[ℂ] Hilbert (m (i + 1)))

def run : (n : ℕ) → Hilbert (m 0) →L[ℂ] Hilbert (m n)
  | 0 => ContinuousLinearMap.id ℂ _
  | n + 1 => (T n).comp (run n)

theorem run_norm (K : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, ‖T i‖ ≤ K i) :
    ‖run T n‖ ≤ ∏ i ∈ Finset.range n, K i := by
  induction n with
  | zero =>
    rw [run, Finset.range_zero, Finset.prod_empty]
    exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    have h₁ := h n (Nat.lt_succ_self _)
    have h₂ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [run, Finset.prod_range_succ, mul_comm]
    exact ((T n).opNorm_comp_le (run T n)).trans
      (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))

theorem endpoint_bound (K : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, ‖T i‖ ≤ K i)
    (f : Hilbert (m 0)) (g : Hilbert (m n)) :
    ‖inner ℂ (run T n f) g‖ ≤ ‖f‖ * ‖g‖ * ∏ i ∈ Finset.range n, K i := by
  rw [mul_comm (‖f‖ * ‖g‖), ← mul_assoc]
  apply (norm_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact ((run T n).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (run_norm T K n h) (norm_nonneg _))

variable {β : ℕ → Type*} [∀ i, MeasurableSpace (β i)]
  {levelMeasure : ∀ i, Measure (β i)}
  (A : ∀ i, Slot (m i) (levelMeasure i))
  (B : ∀ i, Slot (m (i + 1)) (levelMeasure i))

/-- A full sweep through common level spaces, estimated using just the
two weighted pushforward bounds per step and the two endpoint norms. -/
theorem collision_bound (n : ℕ) (f : Hilbert (m 0)) (g : Hilbert (m n)) :
    ‖inner ℂ (run (m := m) (fun i => (A i).collision (B i)) n f) g‖ ≤
      ‖f‖ * ‖g‖ * ∏ i ∈ Finset.range n, ((B i).K * (A i).K) :=
  endpoint_bound (m := m) (fun i => (A i).collision (B i))
    (fun i => (B i).K * (A i).K) n (fun i _ => (A i).collision_norm (B i)) f g

end Sweep
end ER.Operator
