import ER.NF.Network
import ER.NF.Transpose

/-! Delete the exceptional slices in both directions and keep an equal-size subgrid. -/

namespace ER.NF

/-- Every level has at most the degree many preimages in each retained row. -/
def Clean (F : Poly) (A B : Finset ℂ) : Prop :=
  ∀ x ∈ A, ∀ z : ℂ, (B.filter fun y => table F x y = z).card ≤ F.totalDegree

/-- Trim both sides to size `n - deg F`. The exceptional sets need not have
the same cardinality or be subsets of the original row and column sets. -/
theorem clean_rectangle (F : Poly) (hf : ¬ Special F) (A B : Finset ℂ)
    (hAB : A.card = B.card) :
    ∃ A' B' : Finset ℂ, A' ⊆ A ∧ B' ⊆ B ∧ A'.card = A.card - F.totalDegree ∧
      A'.card = B'.card ∧ Clean F A' B' ∧
      (∀ y ∈ B', ∀ z : ℂ, (A'.filter fun x => table F x y = z).card ≤ F.totalDegree) ∧
      imageSize F A' B' ≤ imageSize F A B := by
  obtain ⟨R, hR, hrow⟩ := table_slice_bound F hf
  obtain ⟨S, hS, hcol⟩ := table_slice_bound_transpose F hf
  have hr : A.card - F.totalDegree ≤ (A \ R).card :=
    (Nat.sub_le_sub_left hR _).trans (Finset.le_card_sdiff R A)
  have hc : A.card - F.totalDegree ≤ (B \ S).card := by
    rw [hAB]
    exact (Nat.sub_le_sub_left hS _).trans (Finset.le_card_sdiff S B)
  obtain ⟨A', ha, hca⟩ := Finset.exists_subset_card_eq hr
  obtain ⟨B', hb, hcb⟩ := Finset.exists_subset_card_eq hc
  have hA : A' ⊆ A := ha.trans Finset.sdiff_subset
  have hB : B' ⊆ B := hb.trans Finset.sdiff_subset
  refine ⟨A', B', hA, hB, hca, hca.trans hcb.symm, ?_, ?_, ?_⟩
  · intro x hx z
    exact hrow x (Finset.mem_sdiff.mp (ha hx)).2 B' z
  · intro y hy z
    exact hcol y (Finset.mem_sdiff.mp (hb hy)).2 A' z
  · exact Finset.card_le_card (Finset.image_subset_image (Finset.product_subset_product hA hB))

/-- Both orientations of the retained subgrid satisfy the slice bound. -/
theorem clean_subset_both (F : Poly) (hf : ¬ Special F) (A B : Finset ℂ)
    (hAB : A.card = B.card) (hd : 2 * F.totalDegree ≤ A.card) :
    ∃ A' B' : Finset ℂ, A' ⊆ A ∧ B' ⊆ B ∧ A'.card = B'.card ∧ A.card ≤ 2 * A'.card ∧
      Clean F A' B' ∧ Clean (swapPoly F) B' A' ∧ imageSize F A' B' ≤ imageSize F A B := by
  obtain ⟨A', B', hA, hB, ha, hab, hrow, hcol, hi⟩ := clean_rectangle F hf A B hAB
  refine ⟨A', B', hA, hB, hab, by omega, hrow, ?_, hi⟩
  simpa only [Clean, table_swap, degree_swap] using hcol

/-- When the original side length is at least twice the degree, at least
half of each side can be retained. -/
theorem clean_subset (F : Poly) (hf : ¬ Special F) (A B : Finset ℂ)
    (hAB : A.card = B.card) (hd : 2 * F.totalDegree ≤ A.card) :
    ∃ A' B' : Finset ℂ, A'.card = B'.card ∧ A.card ≤ 2 * A'.card ∧
      Clean F A' B' ∧ imageSize F A' B' ≤ imageSize F A B := by
  obtain ⟨A', B', _, _, hab, ha, hrow, _, hi⟩ := clean_subset_both F hf A B hAB hd
  exact ⟨A', B', hab, ha, hrow, hi⟩

end ER.NF
