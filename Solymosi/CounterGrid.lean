import Solymosi.CounterFractions

/-!
# An integer grid with few values of X²+Y

Scale by L = D! and L² to clear denominators. We use 8D² translates of
the reduced fractions, giving at least D⁴ choices for X. We can then
thin the first set to obtain exactly D⁴ inputs in each coordinate.
-/
namespace Solymosi.Counter
open Finset

private def code (D i a q : ℕ) : ℕ := i * D.factorial + a * (D.factorial / q)

private lemma code_bounds {D a q : ℕ} (h : (a,q) ∈ fractions D) (i : ℕ) :
    i * D.factorial < code D i a q ∧ code D i a q ≤ (i+1) * D.factorial := by
  obtain ⟨ha,haq,hqD,_⟩ := fraction_bounds h
  have hq := ha.trans_le haq
  have hd := Nat.dvd_factorial hq hqD
  have hp := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) hd) hq
  unfold code
  rw [Nat.succ_mul]
  exact ⟨Nat.lt_add_of_pos_right (Nat.mul_pos ha hp), Nat.add_le_add_left
    ((Nat.mul_le_mul_right _ haq).trans_eq (Nat.mul_div_cancel' hd)) _⟩

private lemma code_lt {D a q b r i j : ℕ}
    (ha : (a,q) ∈ fractions D) (hb : (b,r) ∈ fractions D) (hij : i < j) :
    code D i a q < code D j b r :=
  ((code_bounds ha i).2.trans (Nat.mul_le_mul_right _ hij)).trans_lt (code_bounds hb j).1

private lemma code_inj {D a q b r i j : ℕ}
    (ha : (a,q) ∈ fractions D) (hb : (b,r) ∈ fractions D)
    (he : code D i a q = code D j b r) : (i,a,q) = (j,b,r) := by
  have hij : i = j := le_antisymm (le_of_not_gt fun h => (code_lt hb ha h).ne he.symm)
    (le_of_not_gt fun h => (code_lt ha hb h).ne he)
  subst j
  have hcommon : a * (D.factorial / q) = b * (D.factorial / r) := Nat.add_left_cancel he
  obtain ⟨ha₀,haq,hqD,haq'⟩ := fraction_bounds ha
  obtain ⟨hb₀,hbr,hrD,hbr'⟩ := fraction_bounds hb
  have hq := ha₀.trans_le haq
  have hr := hb₀.trans_le hbr
  have hqL := Nat.mul_div_cancel' (Nat.dvd_factorial hq hqD)
  have hrL := Nat.mul_div_cancel' (Nat.dvd_factorial hr hrD)
  have hcross : a * r = b * q := by
    apply Nat.mul_left_cancel (Nat.factorial_pos D)
    calc
      D.factorial * (a * r) = (q * (D.factorial / q)) * (a * r) := by rw [hqL]
      _ = a * (D.factorial / q) * (q * r) := by ring
      _ = b * (D.factorial / r) * (q * r) := by rw [hcommon]
      _ = (r * (D.factorial / r)) * (b * q) := by ring
      _ = D.factorial * (b * q) := by rw [hrL]
  have hqr : q = r := Nat.dvd_antisymm
    (haq'.symm.dvd_of_dvd_mul_left (by rw [hcross]; exact Nat.dvd_mul_left _ _))
    (hbr'.symm.dvd_of_dvd_mul_left (by rw [← hcross]; exact Nat.dvd_mul_left _ _))
  subst r
  rw [Nat.mul_right_cancel hq hcross]

private def firstSet (D : ℕ) : Finset ℤ :=
  (range (8 * D^2) ×ˢ fractions D).image (fun z => (code D z.1 z.2.1 z.2.2 : ℤ))

private def secondSet (D : ℕ) : Finset ℤ :=
  (range (D^4)).image (fun j => ((D.factorial^2 * j : ℕ) : ℤ))

private lemma firstSet_card (D : ℕ) (hD : 2 ≤ D) : D^4 ≤ (firstSet D).card := by
  unfold firstSet
  rw [card_image_iff.mpr ?_, card_product, card_range]
  · calc
      D^4 = D^2 * D^2 := by ring
      _ ≤ D^2 * (8 * (fractions D).card) := Nat.mul_le_mul_left _ (fractions_card D hD)
      _ = _ := by ring
  · rintro ⟨i,a,q⟩ hi ⟨j,b,r⟩ hj he
    exact code_inj (mem_product.mp hi).2 (mem_product.mp hj).2 (Nat.cast_injective he)

private lemma secondSet_card (D : ℕ) : (secondSet D).card = D^4 := by
  unfold secondSet
  rw [card_image_of_injective _ ?_, card_range]
  intro i j he
  exact Nat.mul_left_cancel (pow_pos (Nat.factorial_pos D) 2) (Nat.cast_injective he)

/-- Clearing the denominator q in X leaves a numerator at most 8D³. -/
private lemma numerator_bound {D i a q : ℕ} (hi : i < 8 * D^2)
    (haq : a ≤ q) (hqD : q ≤ D) : i * q + a ≤ 8 * D^3 := by
  calc
    i * q + a ≤ (i+1) * q := by rw [Nat.succ_mul]; exact Nat.add_le_add_left haq _
    _ ≤ 8 * D^2 * D := Nat.mul_le_mul hi hqD
    _ = _ := by ring

private lemma value_bound {D i a q j : ℕ} (hi : i < 8 * D^2) (h : (a,q) ∈ fractions D)
    (hj : j < D^4) : (i * q + a)^2 + q^2 * j < 65 * D^6 := by
  obtain ⟨ha,haq,hqD,_⟩ := fraction_bounds h
  have hq := ha.trans_le haq
  calc
    _ < (8 * D^3)^2 + D^2 * D^4 := add_lt_add_of_le_of_lt
      (Nat.pow_le_pow_left (numerator_bound hi haq hqD) 2)
      ((Nat.mul_lt_mul_of_pos_left hj (pow_pos hq 2)).trans_le
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hqD 2)))
    _ = _ := by ring

private lemma value_eq {D a q : ℕ} (h : (a,q) ∈ fractions D) (i j : ℕ) :
    code D i a q ^ 2 + D.factorial ^ 2 * j =
      (D.factorial / q)^2 * ((i * q + a)^2 + q^2 * j) := by
  obtain ⟨ha,haq,hqD,_⟩ := fraction_bounds h
  have hq := Nat.mul_div_cancel' (Nat.dvd_factorial (ha.trans_le haq) hqD)
  calc
    _ = (i * (q * (D.factorial / q)) + a * (D.factorial / q))^2 +
        (q * (D.factorial / q))^2 * j := by rw [hq]; rfl
    _ = _ := by ring

/-- A single list of possible values, indexed by denominator and numerator. -/
private def possible (D : ℕ) : Finset ℤ :=
  (Icc 1 D ×ˢ range (65 * D^6)).image
    (fun z => (((D.factorial / z.1)^2 * z.2 : ℕ) : ℤ))

private lemma possible_card (D : ℕ) : (possible D).card ≤ 65 * D^7 := by
  unfold possible
  refine card_image_le.trans_eq ?_
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, card_range]
  ring

private lemma value_mem {D : ℕ} {x y : ℤ} (hx : x ∈ firstSet D) (hy : y ∈ secondSet D) :
    x^2 + y ∈ possible D := by
  obtain ⟨⟨i,a,q⟩, hz, rfl⟩ := mem_image.mp hx
  obtain ⟨hi,h⟩ := mem_product.mp hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  obtain ⟨ha,haq,hqD,_⟩ := fraction_bounds h
  refine mem_image.mpr ⟨(q,(i*q+a)^2+q^2*j), mem_product.mpr
    ⟨mem_Icc.mpr ⟨ha.trans_le haq, hqD⟩,
      mem_range.mpr (value_bound (mem_range.mp hi) h (mem_range.mp hj))⟩, ?_⟩
  exact_mod_cast (value_eq h i j).symm

/-- For every D ≥ 2 the integer grid has side D⁴ and at most 65D⁷ distinct values. -/
theorem integer_grid (D : ℕ) (hD : 2 ≤ D) :
    ∃ A B : Finset ℤ, A.card = D^4 ∧ B.card = D^4 ∧
      ((A ×ˢ B).image (fun z => z.1^2 + z.2)).card ≤ 65 * D^7 := by
  obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq (firstSet_card D hD)
  refine ⟨A, secondSet D, hcard, secondSet_card D, le_trans (card_le_card ?_) (possible_card D)⟩
  intro z hz
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
  exact value_mem (hA (mem_product.mp hxy).1) (mem_product.mp hxy).2

end Solymosi.Counter
