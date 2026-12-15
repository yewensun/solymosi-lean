import Mathlib

/-! A lower bound for the number of reduced fractions with bounded denominator. -/
namespace Solymosi.Counter
open Finset

private def box (D : ℕ) := Icc 1 D ×ˢ Icc 1 D

private lemma card_box (D : ℕ) : (box D).card = D ^ 2 := by
  simp [box, Nat.card_Icc, pow_two]

/-- The reduced fractions in (0,1] with denominator at most D. -/
def fractions (D : ℕ) : Finset (ℕ × ℕ) :=
  (box D).filter (fun z => z.1.Coprime z.2 ∧ z.1 ≤ z.2)

lemma fraction_bounds {D a q : ℕ} (h : (a,q) ∈ fractions D) :
    0 < a ∧ a ≤ q ∧ q ≤ D ∧ a.Coprime q := by
  obtain ⟨hbox, hc, haq⟩ := mem_filter.mp h
  obtain ⟨ha, hq⟩ := mem_product.mp hbox
  exact ⟨(mem_Icc.mp ha).1, haq, (mem_Icc.mp hq).2, hc⟩

private lemma coprime_bound (D : ℕ) :
    ((box D).filter (fun z => z.1.Coprime z.2)).card ≤ 2 * (fractions D).card := by
  have hsub : (box D).filter (fun z => z.1.Coprime z.2) ⊆
      fractions D ∪ (fractions D).image Prod.swap := by
    rintro ⟨a,q⟩ hz
    obtain ⟨hb, hc⟩ := mem_filter.mp hz
    rcases le_total a q with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hb, hc, h⟩)
    · obtain ⟨ha,hq⟩ := mem_product.mp hb
      exact mem_union_right _ (mem_image.mpr ⟨(q,a),
        mem_filter.mpr ⟨mem_product.mpr ⟨hq,ha⟩, hc.symm, h⟩, rfl⟩)
  rw [two_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (add_le_add le_rfl card_image_le))

private lemma common_divisor_bound (D : ℕ) :
    ((box D).filter (fun z => ¬ z.1.Coprime z.2)).card ≤
      ∑ j ∈ Icc 2 D, (D / j) ^ 2 := by
  let multiples (j : ℕ) := (box (D / j)).image (fun z => (z.1 * j, z.2 * j))
  have hsub : (box D).filter (fun z => ¬ z.1.Coprime z.2) ⊆
      (Icc 2 D).biUnion multiples := by
    rintro ⟨a,q⟩ hz
    obtain ⟨hb, hc⟩ := mem_filter.mp hz
    obtain ⟨ha,hq⟩ := mem_product.mp hb
    obtain ⟨ha₁,haD⟩ := mem_Icc.mp ha
    obtain ⟨hq₁,hqD⟩ := mem_Icc.mp hq
    let j := a.gcd q
    have hj : 0 < j := Nat.gcd_pos_of_pos_left q ha₁
    have hjne : j ≠ 1 := mt Nat.coprime_iff_gcd_eq_one.mpr hc
    have hja : j ≤ a := Nat.gcd_le_left q ha₁
    have hjq : j ≤ q := Nat.gcd_le_right a hq₁
    refine mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨by omega, hja.trans haD⟩,
      mem_image.mpr ⟨(a/j, q/j), mem_product.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · exact mem_Icc.mpr ⟨Nat.div_pos hja hj, Nat.div_le_div_right haD⟩
    · exact mem_Icc.mpr ⟨Nat.div_pos hjq hj, Nat.div_le_div_right hqD⟩
    · exact Prod.ext (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _))
        (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _))
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun j _ => ?_))
  rw [← card_box]
  exact card_image_le

private lemma reciprocal_squares (D : ℕ) (hD : 2 ≤ D) :
    ∑ j ∈ Icc 2 D, (1 / (j : ℝ)) ^ 2 ≤ 3 / 4 - 1 / (D : ℝ) := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ D hD ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have hp : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    have ht : (1 / ((D : ℝ)+1)) ^ 2 ≤ 1 / (D : ℝ) - 1 / ((D : ℝ)+1) := by
      field_simp
      linarith
    linarith

private lemma sum_div_squares (D : ℕ) (hD : 2 ≤ D) :
    4 * ∑ j ∈ Icc 2 D, (D / j) ^ 2 ≤ 3 * D ^ 2 := by
  have h : (∑ j ∈ Icc 2 D, ((D / j : ℕ) : ℝ) ^ 2) ≤ (D : ℝ)^2 * (3/4) := by
    calc
      _ ≤ (D : ℝ)^2 * ∑ j ∈ Icc 2 D, (1 / (j : ℝ)) ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun j _ => ?_
        rw [← mul_pow, ← mul_div_assoc, mul_one]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) Nat.cast_div_le _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((reciprocal_squares D hD).trans (sub_le_self _ (by positivity))) (by positivity)
  have hh : (4 : ℝ) * (∑ j ∈ Icc 2 D, ((D / j : ℕ) : ℝ)^2) ≤ 3 * (D : ℝ)^2 := by
    linarith
  exact_mod_cast hh

theorem fractions_card (D : ℕ) (hD : 2 ≤ D) : D^2 ≤ 8 * (fractions D).card := by
  have h := card_filter_add_card_filter_not (s := box D) (fun z => z.1.Coprime z.2)
  rw [card_box] at h
  have hgood := coprime_bound D
  have hbad := (Nat.mul_le_mul_left 4 (common_divisor_bound D)).trans (sum_div_squares D hD)
  omega

end Solymosi.Counter
