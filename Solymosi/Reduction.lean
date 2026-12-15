import Solymosi.ReductionCases

/-!
# Reduction of diagonal expansion to the three separated cases

The constant is chosen once for a degree bound, a field-degree bound and a
loss exponent. No coefficient or representation enters its choice.
-/

namespace Solymosi
open ER.NF Polynomial

namespace Reduction

variable {d : ℕ} {U V : Polynomial ℂ}

/-- Transposing the two inputs costs nothing on a diagonal grid. -/
private theorem swap_card (A : Finset ℂ) (H : ℂ → ℂ → ℂ) :
    ((A ×ˢ A).image (fun z => H z.1 z.2)).card =
      ((A ×ˢ A).image (fun z => H z.2 z.1)).card := by
  conv_lhs => rw [← Finset.image_swap_product A A, Finset.image_image]
  rfl

/-- Absorb the slope of the affine summand into the nonlinear summand.
Both inputs remain in the original number field. -/
private theorem linear_card (hu : U.natDegree = 1) (V : Polynomial ℂ) (A : Finset ℂ) :
    ∃ q : Polynomial ℂ, q.natDegree = V.natDegree ∧
      ((A ×ˢ A).image (fun z => z.1 + q.eval z.2)).card ≤
      ((A ×ˢ A).image (fun z => U.eval z.1 + V.eval z.2)).card := by
  have ha : U.coeff 1 ≠ 0 := by
    rw [← hu]
    exact leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hu)
  let q := C (U.coeff 1)⁻¹ * V
  refine ⟨q, natDegree_C_mul (inv_ne_zero ha), ?_⟩
  let S := (A ×ˢ A).image (fun z => U.eval z.1 + V.eval z.2)
  let g := fun z : ℂ => (U.coeff 1)⁻¹ * (z - U.coeff 0)
  have he (x : ℂ) : U.eval x = U.coeff 1 * x + U.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hu.le]
    rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
  refine (Finset.card_le_card (t := S.image g) ?_).trans Finset.card_image_le
  intro z hz
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
  unfold S
  rw [Finset.image_image]
  refine Finset.mem_image.mpr ⟨p, hp, ?_⟩
  simp only [Function.comp_apply, g, q, he, eval_mul, eval_C]
  field_simp
  ring

private theorem sum_card {A : Finset ℂ} {B : ℝ}
    (hs : ∀ u v : Polynomial ℂ, u.natDegree ≤ d → v.natDegree ≤ d →
      2 ≤ u.natDegree → 2 ≤ v.natDegree →
      B ≤ (((A ×ˢ A).image (fun z => u.eval z.1 + v.eval z.2)).card : ℝ))
    (hl : ∀ q : Polynomial ℂ, q.natDegree ≤ d → 2 ≤ q.natDegree →
      B ≤ (((A ×ˢ A).image (fun z => z.1 + q.eval z.2)).card : ℝ))
    (du : U.natDegree ≤ d) (dv : V.natDegree ≤ d)
    (hu : 0 < U.natDegree) (hv : 0 < V.natDegree)
    (hn : 2 ≤ U.natDegree ∨ 2 ≤ V.natDegree) :
    B ≤ (((A ×ˢ A).image (fun z => U.eval z.1 + V.eval z.2)).card : ℝ) := by
  by_cases hu' : U.natDegree = 1
  · obtain ⟨q, hq, hc⟩ := linear_card hu' V A
    exact (hl q (hq.le.trans dv) (by omega)).trans (Nat.cast_le.mpr hc)
  by_cases hv' : V.natDegree = 1
  · obtain ⟨q, hq, hc⟩ := linear_card hv' U A
    rw [swap_card A (fun x y => U.eval x + V.eval y)]
    simp only [add_comm (U.eval _)]
    exact (hl q (hq.le.trans du) (by omega)).trans (Nat.cast_le.mpr hc)
  exact hs U V du dv (by omega) (by omega)

private theorem prod_card {A : Finset ℂ} {B : ℝ}
    (hp : ∀ u v : Polynomial ℂ, u.natDegree ≤ d → v.natDegree ≤ d →
      0 < u.natDegree → 0 < v.natDegree → TwoRoots u →
      B ≤ (((A ×ˢ A).image (fun z => u.eval z.1 * v.eval z.2)).card : ℝ))
    (du : U.natDegree ≤ d) (dv : V.natDegree ≤ d)
    (hu : 0 < U.natDegree) (hv : 0 < V.natDegree)
    (hr : TwoRoots U ∨ TwoRoots V) :
    B ≤ (((A ×ˢ A).image (fun z => U.eval z.1 * V.eval z.2)).card : ℝ) := by
  rcases hr with hr | hr
  · exact hp U V du dv hu hv hr
  rw [swap_card A (fun x y => U.eval x * V.eval y)]
  simp only [mul_comm (U.eval _)]
  exact hp V U dv du hv hu hr

end Reduction

open Reduction

/-- The diagonal estimate follows from the number-field Elekes--Ronyai
bound and the three estimates for sums and products. -/
theorem diagonal_of_cases : ER.NumberFieldER → NonlinearSum → LinearSum → Product → Diagonal := by
  intro er sums linear products d l hd hl ε hε
  obtain ⟨c₀, h₀, er_bound⟩ := er d l hd hl ε hε
  obtain ⟨c₁, h₁, sum_bound⟩ := sums d l hd hl ε hε
  obtain ⟨c₂, h₂, lin_bound⟩ := linear d l hd hl ε hε
  obtain ⟨c₃, h₃, mul_bound⟩ := products d l hd hl ε hε
  let c := min (min c₁ c₂) c₃
  have hc : 0 < c := lt_min (lt_min h₁ h₂) h₃
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨min c₀ (c / d), lt_min h₀ (div_pos hc hd'), ?_⟩
  intro F hf hn A hA ha
  have ht : 0 ≤ (A.card : ℝ) ^ (2 - ε) := by positivity
  by_cases hs : ER.ComplexSpecial F
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) ht).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hd', mul_comm (imageSize F A A : ℝ)]
    rcases hs with ⟨P, U, V, h⟩ | ⟨P, U, V, h⟩
    · obtain ⟨hp, hu, hv⟩ := positive_degrees hn (· + ·) h
      obtain ⟨hpu, hpv⟩ := sum_degrees hf h
      have dp := (Nat.le_mul_of_pos_right _ hu).trans hpu
      have du := (Nat.le_mul_of_pos_left _ hp).trans hpu
      have dv := (Nat.le_mul_of_pos_left _ hp).trans hpv
      have hout := outer_card hp dp (fun x y => U.eval x + V.eval y) h A
      refine le_trans ?_ (show (((A ×ˢ A).image (fun z => U.eval z.1 + V.eval z.2)).card : ℝ)
          ≤ (d : ℝ) * imageSize F A A by exact_mod_cast hout)
      refine sum_card ?_ ?_ du dv hu hv (sum_nonlinear hn h)
      · intro u v du' dv' hu' hv'
        have hc₁ : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
        exact (mul_le_mul_of_nonneg_right hc₁ ht).trans
          (sum_bound u v du' dv' hu' hv' A A hA ha rfl)
      · intro q dq hq
        have hc₂ : c ≤ c₂ := (min_le_left _ _).trans (min_le_right _ _)
        exact (mul_le_mul_of_nonneg_right hc₂ ht).trans (lin_bound q dq hq A hA ha)
    · obtain ⟨hp, hu, hv⟩ := positive_degrees hn (· * ·) h
      obtain ⟨hpu, hpv⟩ := prod_degrees hf hu hv h
      have dp := (Nat.le_mul_of_pos_right _ hu).trans hpu
      have du := (Nat.le_mul_of_pos_left _ hp).trans hpu
      have dv := (Nat.le_mul_of_pos_left _ hp).trans hpv
      have hout := outer_card hp dp (fun x y => U.eval x * V.eval y) h A
      refine le_trans ?_ (show (((A ×ˢ A).image (fun z => U.eval z.1 * V.eval z.2)).card : ℝ)
          ≤ (d : ℝ) * imageSize F A A by exact_mod_cast hout)
      refine prod_card ?_ du dv hu hv (prod_two_roots hn hu hv h)
      intro u v du' dv' hu' hv' hr
      have hc₃ : c ≤ c₃ := min_le_right _ _
      exact (mul_le_mul_of_nonneg_right hc₃ ht).trans
        (mul_bound u v du' dv' hu' hv' hr A A hA ha rfl)
  · obtain ⟨K, hK, hdeg, hA₁, hA₂⟩ := hA
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) ht).trans
      (er_bound F hf hs K hK hdeg A A hA₁ hA₂ ha rfl)

end Solymosi
