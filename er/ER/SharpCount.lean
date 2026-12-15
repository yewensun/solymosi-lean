import ER.SharpDefs

/-!
An elementary multiplication-table estimate along a subsequence. Each distinct
product gets just one representing pair. We charge its contribution to the
deviations of the two factors, to the deviation of the product, and to the
number of common prime divisors. No asymptotic result on multiplication
tables is needed.
-/

namespace ER.Sharp
open Finset

private theorem balance (a b c d w : ℝ) (h : c+d = a+b) :
    w^2 ≤ 3 * ((a-w)^2 + (b-w)^2 + (c-w)^2) + 2*w*d := by
  rw [show d = a+b-c by linarith]
  linarith only [sq_nonneg (w-3*(w-a)), sq_nonneg (w-3*(w-b)), sq_nonneg (w-3*(c-w))]

theorem count_products {S : Finset ℕ} {K L : ℕ} (h : Sample S K L)
    (hadd : ∀ a b, score S (a*b) + shared S a b = score S a + score S b)
    (hn : ∀ x y, 0 ≤ shared S x y)
    (ho : (K : ℝ) * (∑ z ∈ (range L) ×ˢ (range L), shared S z.1 z.2) ≤ (L : ℝ)^2 * weight S)
    (hv : ∑ x ∈ range L, (score S x - weight S)^2 ≤ (L : ℝ) * weight S)
    (hv' : ∑ x ∈ range (L*L), (score S x - weight S)^2 ≤ ((L*L : ℕ) : ℝ) * weight S) :
    (K : ℝ) * (products L).card ≤ 11 * (L : ℝ)^2 := by
  let T := products L
  let U := (range L) ×ˢ (range L)
  let W := weight S
  let v := fun x => (score S x - W)^2
  have hK : 0 < (K : ℝ) := by exact_mod_cast h.pos
  have hW : (K : ℝ) ≤ W := h.large
  have hw : 0 < W := hK.trans_le hW
  have rep : ∀ x ∈ T, ∃ z ∈ U, z.1 * z.2 = x := fun _ hx => mem_image.mp hx
  choose! r hr hrx using rep
  have inj : Set.InjOn r (T : Set ℕ) := by
    intro x hx y hy he
    rw [← hrx x hx, ← hrx y hy, he]
  have sub : T.image r ⊆ U := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hr x hx
  have lift (f : ℕ × ℕ → ℝ) (hf : ∀ z, 0 ≤ f z) :
      ∑ x ∈ T, f (r x) ≤ ∑ z ∈ U, f z :=
    sum_le_sum_of_injOn r inj sub (fun _ _ => le_rfl) (fun z _ _ => hf z)
  have hpair : ∑ z ∈ U, (v z.1 + v z.2) ≤ 2 * (L : ℝ)^2 * W := by
    rw [sum_add_distrib, sum_product_right, sum_product (range L) (range L)
      (fun p => v p.2)]
    simp only [sum_const, card_range, nsmul_eq_mul]
    change (L : ℝ) * (∑ x ∈ range L, v x) + (L : ℝ) * (∑ x ∈ range L, v x) ≤ _
    have H : ∑ x ∈ range L, v x ≤ (L : ℝ) * W := hv
    linarith [mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (α:=ℝ) L)]
  have hab : ∑ x ∈ T, (v (r x).1 + v (r x).2) ≤ 2 * (L : ℝ)^2 * W :=
    (lift (fun z => v z.1 + v z.2) (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hpair
  have ht : T ⊆ range (L*L) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := (mem_image.mp hx : ∃ z ∈ U, z.1 * z.2 = x)
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    exact mem_range.mpr (Nat.mul_lt_mul_of_lt_of_lt (mem_range.mp ha) (mem_range.mp hb))
  have hc : ∑ x ∈ T, v x ≤ (L : ℝ)^2 * W := by
    refine (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [sq, ← Nat.cast_mul]
    exact hv'
  have hd : (K : ℝ) * (∑ x ∈ T, shared S (r x).1 (r x).2) ≤ (L : ℝ)^2 * W :=
    (mul_le_mul_of_nonneg_left (lift (fun z => shared S z.1 z.2) (fun _ => hn _ _)) hK.le).trans ho
  have all : (T.card : ℝ) * W^2 ≤ 3 *
      ((∑ x ∈ T, (v (r x).1 + v (r x).2)) + ∑ x ∈ T, v x) +
      2 * W * ∑ x ∈ T, shared S (r x).1 (r x).2 := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib,
      ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    have H := hadd (r x).1 (r x).2
    rw [hrx x hx] at H
    exact balance _ _ _ _ _ H
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hw.ne')
  change (K : ℝ) * T.card * W^2 ≤ _
  have q : (K : ℝ) * ((L : ℝ)^2 * W) ≤ W * ((L : ℝ)^2 * W) :=
    mul_le_mul_of_nonneg_right hW (by positivity)
  linarith only [mul_le_mul_of_nonneg_left all hK.le, mul_le_mul_of_nonneg_left hab hK.le,
    mul_le_mul_of_nonneg_left hc hK.le, mul_le_mul_of_nonneg_left hd hw.le, q]

end ER.Sharp
