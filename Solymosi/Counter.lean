import Solymosi.CounterGrid
import Solymosi.CounterPoly

/-!
# The integer counterexample to the two-set estimate

For the fixed nonexceptional polynomial X² + Y we obtain the upper bound
65 n^(7/4) for n = D⁴, and 8320 n^(7/4) at every positive size by taking
subsets. We also disprove the two-set analogue of `Solymosi.Diagonal`
with the number-field and evaluation conventions of that statement.
-/
namespace Solymosi.Counter
open Finset ER.NF

private lemma fourthPower (D : ℕ) : ((D^4 : ℕ) : ℝ) ^ (7/4 : ℝ) = (D : ℝ)^7 := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg D) 4 (7/4 : ℝ),
    show (↑(4:ℕ) : ℝ) * (7/4) = ↑(7:ℕ) by norm_num, Real.rpow_natCast]

/-- The construction works for unbounded side lengths n with one fixed constant. -/
theorem arbitrarily_large (R : ℕ) :
    ∃ n : ℕ, R < n ∧ ∃ A B : Finset ℤ, A.card = n ∧ B.card = n ∧
      (((A ×ˢ B).image (fun z => z.1^2 + z.2)).card : ℝ) ≤ 65 * (n : ℝ)^(7/4 : ℝ) := by
  let D := R+2
  have hD : 2 ≤ D := by omega
  obtain ⟨A,B,hA,hB,h⟩ := integer_grid D hD
  refine ⟨D^4, lt_of_lt_of_le (show R < D by omega) (Nat.le_pow (by decide)),
    A,B,hA,hB,?_⟩
  rw [fourthPower]
  exact_mod_cast h

private lemma chooseSize (n : ℕ) (hn : 0 < n) :
    ∃ D : ℕ, 2 ≤ D ∧ n ≤ D^4 ∧ (D-1)^4 ≤ n := by
  have h : ∃ D : ℕ, 2 ≤ D ∧ n ≤ D^4 :=
    ⟨n+2, by omega, le_trans (by omega : n ≤ n+2) (Nat.le_pow (by decide))⟩
  let D := Nat.find h
  obtain ⟨hD,hD'⟩ : 2 ≤ D ∧ n ≤ D^4 := Nat.find_spec h
  refine ⟨D,hD,hD',?_⟩
  by_cases he : D = 2
  · rw [he]; exact hn
  have hm : ¬ (2 ≤ D - 1 ∧ n ≤ (D - 1)^4) := Nat.find_min h (show D - 1 < D by omega)
  omega

/-- The side length may in fact be any positive integer. -/
theorem all_sizes (n : ℕ) (hn : 0 < n) :
    ∃ A B : Finset ℤ, A.card = n ∧ B.card = n ∧
      (((A ×ˢ B).image (fun z => z.1^2 + z.2)).card : ℝ) ≤ 8320 * (n : ℝ)^(7/4 : ℝ) := by
  obtain ⟨D,hD,hlo,hhi⟩ := chooseSize n hn
  obtain ⟨A,B,hA,hB,h⟩ := integer_grid D hD
  obtain ⟨A',hA',ha⟩ := exists_subset_card_eq (hlo.trans_eq hA.symm)
  obtain ⟨B',hB',hb⟩ := exists_subset_card_eq (hlo.trans_eq hB.symm)
  refine ⟨A',B',ha,hb,?_⟩
  have hsub := image_subset_image (f := fun z : ℤ × ℤ => z.1^2 + z.2)
    (product_subset_product hA' hB')
  have hu : 65 * D^7 ≤ 8320 * (D-1)^7 := by
    calc
      _ ≤ 65 * (2 * (D-1))^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 7)
      _ = _ := by ring
  calc
    _ ≤ 8320 * (((D-1 : ℕ)^4 : ℕ) : ℝ)^(7/4 : ℝ) := by
      rw [fourthPower]
      exact_mod_cast ((card_le_card hsub).trans h).trans hu
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hhi) (by norm_num)) (by norm_num)

/-- Integer inputs regarded as complex numbers via the standard embedding. -/
noncomputable def embed (A : Finset ℤ) : Finset ℂ := A.image (fun x : ℤ => (x : ℂ))

theorem card_embed (A : Finset ℤ) : (embed A).card = A.card :=
  card_image_of_injective _ Int.cast_injective

theorem inputs_embed (A B : Finset ℤ) : Inputs 1 (embed A) (embed B) := by
  have h : ∀ S : Finset ℤ, ∀ x ∈ embed S, x ∈ (⊥ : IntermediateField ℚ ℂ) := by
    intro S x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact IntermediateField.intCast_mem _ z
  exact ⟨⊥, inferInstance, IntermediateField.finrank_bot.le, h A, h B⟩

theorem imageSize_embed (A B : Finset ℤ) :
    imageSize poly (embed A) (embed B) = ((A ×ˢ B).image (fun z => z.1^2 + z.2)).card := by
  unfold imageSize
  rw [← card_embed ((A ×ˢ B).image (fun z => z.1^2 + z.2))]
  congr 1
  ext z
  constructor
  · intro hz
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨a^2+b, mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩, ?_⟩
    simp [table,eval_poly]
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    refine mem_image.mpr ⟨((a:ℂ),(b:ℂ)), mem_product.mpr
      ⟨mem_image.mpr ⟨a,ha,rfl⟩, mem_image.mpr ⟨b,hb,rfl⟩⟩, ?_⟩
    simp [table,eval_poly]

/-- Proposition 1.3, including nonexceptionality over ℂ. -/
theorem counterexample :
    poly.totalDegree = 2 ∧ ¬ Exceptional poly ∧
    ∀ R : ℕ, ∃ n : ℕ, R < n ∧ ∃ A B : Finset ℤ, A.card = n ∧ B.card = n ∧
      (imageSize poly (embed A) (embed B) : ℝ) ≤ 65 * (n : ℝ)^(7/4 : ℝ) := by
  refine ⟨degree, notExceptional, fun R => ?_⟩
  obtain ⟨n,hn,A,B,hA,hB,h⟩ := arbitrarily_large R
  exact ⟨n,hn,A,B,hA,hB,by rw [imageSize_embed]; exact h⟩

/-- No positive constant gives the proposed bound for this polynomial, even
after imposing an arbitrary lower threshold on n. -/
theorem violation {ε c : ℝ} (he : ε < 1/4) (hc : 0 < c) (R : ℕ) :
    ∃ n : ℕ, R < n ∧ ∃ A B : Finset ℤ, A.card = n ∧ B.card = n ∧
      (imageSize poly (embed A) (embed B) : ℝ) < c * (n : ℝ)^(2-ε) := by
  let δ := 1/4 - ε
  have hd : 0 < δ := sub_pos.mpr he
  have hp : 0 < 65 / c := by positivity
  obtain ⟨K,hK⟩ := exists_nat_gt ((65/c)^(1/δ))
  obtain ⟨n,hn,A,B,hA,hB,h⟩ := counterexample.2.2 (max R K)
  have hnK : K < n := (le_max_right _ _).trans_lt hn
  have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le K).trans_lt hnK)
  have hg := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hp (1/δ)).le
    (hK.trans (Nat.cast_lt.mpr hnK)) hd
  rw [← Real.rpow_mul hp.le, one_div_mul_cancel hd.ne', Real.rpow_one] at hg
  have h65 : 65 < c * (n : ℝ)^δ := (div_lt_iff₀' hc).mp hg
  refine ⟨n,(le_max_left _ _).trans_lt hn,A,B,hA,hB,h.trans_lt ?_⟩
  rw [show 2-ε = δ + 7/4 by dsimp [δ]; ring, Real.rpow_add hnp, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h65 (Real.rpow_pos_of_pos hnp _)

/-- Explicit negation of the two-set analogue of `Solymosi.Diagonal`. -/
theorem no_two_set_bound :
    ¬ (∀ d l : ℕ, 0 < d → 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ F : MvPolynomial (Fin 2) ℂ, F.totalDegree ≤ d → ¬ Exceptional F →
      ∀ A B : Finset ℂ, Inputs l A B → 0 < A.card → A.card = B.card →
        c * (A.card : ℝ) ^ (2 - ε) ≤ (imageSize F A B : ℝ)) := by
  intro h
  obtain ⟨c,hc,H⟩ := h 2 1 (by decide) (by decide) (1/8) (by norm_num)
  obtain ⟨n,hn,A,B,hA,hB,hbad⟩ := violation (ε := 1/8) (by norm_num) hc 0
  have hgood := H poly degree.le notExceptional (embed A) (embed B) (inputs_embed A B)
    (by rw [card_embed,hA]; exact hn) (by rw [card_embed,card_embed,hA,hB])
  rw [card_embed,hA] at hgood
  exact hbad.not_ge hgood

end Solymosi.Counter
