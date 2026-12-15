import Mathlib

namespace ER.NF

/-- Keep the coordinates outside one gate and record the level of its input pair. -/
noncomputable def gateKey {S W : Type} {A B : Finset ℂ}
    (e : S ≃ W × (↥A × ↥B)) (h : ℂ → ℂ → ℂ) (s : S) : W × ℂ :=
  ((e s).1, h (e s).2.1.val (e s).2.2.val)

/-- Relative to the state space, the number of keys is bounded by the
fraction of distinct levels in the two-coordinate table. -/
theorem gateKey_card {S W : Type} [Fintype S] [Fintype W] [DecidableEq W]
    {A B : Finset ℂ} (e : S ≃ W × (↥A × ↥B)) (h : ℂ → ℂ → ℂ) :
    (Finset.univ.image (gateKey e h)).card * (A.card * B.card) ≤
      (Fintype.card S) * ((A ×ˢ B).image (fun p => h p.1 p.2)).card := by
  let levels := (A ×ˢ B).image (fun p => h p.1 p.2)
  have hsub : Finset.univ.image (gateKey e h) ⊆ (Finset.univ : Finset W) ×ˢ levels := by
    intro k hk
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨((e s).2.1.val, (e s).2.2.val),
      Finset.mem_product.mpr ⟨(e s).2.1.property, (e s).2.2.property⟩, rfl⟩
  calc
    _ ≤ ((Finset.univ : Finset W) ×ˢ levels).card * (A.card * B.card) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = _ := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_congr e,
        Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
      exact mul_right_comm _ _ _

/-- On a fixed key, at most `D` states can have the same exceptional X
coordinate when every corresponding row has level multiplicity at most `D`. -/
theorem gateKey_fiber_X_card {S W : Type} [Fintype S] [DecidableEq W]
    {A B : Finset ℂ} (e : S ≃ W × (↥A × ↥B)) (h : ℂ → ℂ → ℂ)
    (k : W × ℂ) (T : Finset ℂ) (D : ℕ)
    (hf : ∀ x ∈ A, x ∈ T → (B.filter fun y => h x y = k.2).card ≤ D) :
    (Finset.univ.filter fun s => gateKey e h s = k ∧ (e s).2.1.val ∈ T).card ≤
      D * T.card := by
  let U := Finset.univ.filter fun s => gateKey e h s = k ∧ (e s).2.1.val ∈ T
  let X := fun s => (e s).2.1.val
  let Y := fun s => (e s).2.2.val
  have hU (s : S) (hs : s ∈ U) : gateKey e h s = k ∧ X s ∈ T :=
    (Finset.mem_filter.mp hs).2
  have hmap : Set.MapsTo X (↑U : Set S) ↑(A ∩ T) :=
    fun s hs => Finset.mem_inter.mpr ⟨(e s).2.1.property, (hU s hs).2⟩
  change U.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _x ∈ A ∩ T, D := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hxA, hxT⟩ := Finset.mem_inter.mp hx
      refine le_trans (Finset.card_le_card_of_injOn Y ?_ ?_) (hf x hxA hxT)
      · intro s hs
        obtain ⟨hsU, hX⟩ := Finset.mem_filter.mp hs
        refine Finset.mem_filter.mpr ⟨(e s).2.2.property, ?_⟩
        rw [← hX]
        exact congrArg Prod.snd (hU s hsU).1
      · intro s hs t ht hY
        obtain ⟨hsU, hsX⟩ := Finset.mem_filter.mp hs
        obtain ⟨htU, htX⟩ := Finset.mem_filter.mp ht
        apply e.injective
        have hk := congrArg Prod.fst ((hU s hsU).1.trans (hU t htU).1.symm)
        exact Prod.ext hk
          (Prod.ext (Subtype.ext (hsX.trans htX.symm)) (Subtype.ext hY))
    _ ≤ _ := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (Finset.card_le_card Finset.inter_subset_right)

/-- The column version of `gateKey_fiber_X_card`. -/
theorem gateKey_fiber_Y_card {S W : Type} [Fintype S] [DecidableEq W]
    {A B : Finset ℂ} (e : S ≃ W × (↥A × ↥B)) (h : ℂ → ℂ → ℂ)
    (k : W × ℂ) (T : Finset ℂ) (D : ℕ)
    (hf : ∀ y ∈ B, y ∈ T → (A.filter fun x => h x y = k.2).card ≤ D) :
    (Finset.univ.filter fun s => gateKey e h s = k ∧ (e s).2.2.val ∈ T).card ≤
      D * T.card := by
  let e' := e.trans (Equiv.prodCongr (Equiv.refl W) (Equiv.prodComm (↥A) (↥B)))
  exact gateKey_fiber_X_card e' (fun y x => h x y) k T D hf

end ER.NF
