import ER.NF.Statement

/-!
# The integer corollary

The degree-one subfield contains all the integers. Complexification
preserves nonspeciality and the cardinality of the value set.
-/
namespace ER
open Finset

noncomputable def integerSet (A : Finset ℤ) : Finset ℂ :=
  A.image (fun x : ℤ => (x : ℂ))

theorem card_integerSet (A : Finset ℤ) : (integerSet A).card = A.card :=
  card_image_of_injective _ Int.cast_injective

theorem integerSet_mem (A : Finset ℤ) :
    ∀ x ∈ integerSet A, x ∈ (⊥ : IntermediateField ℚ ℂ) := by
  intro x hx
  obtain ⟨n, _, rfl⟩ := mem_image.mp hx
  exact intCast_mem (⊥ : IntermediateField ℚ ℂ) n

theorem imageSize_complexify (F : Poly) (A B : Finset ℤ) :
    NF.imageSize (complexify F) (integerSet A) (integerSet B) = imageSize F A B := by
  let S := (A ×ˢ B).image (fun z => table F z.1 z.2)
  have h :
      ((integerSet A ×ˢ integerSet B).image (fun z => NF.table (complexify F) z.1 z.2)) =
        S.image Complex.ofReal := by
    ext t
    constructor
    · intro ht
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp ht
      obtain ⟨hx, hy⟩ := mem_product.mp hxy
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      refine mem_image.mpr ⟨_, mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha,hb⟩, rfl⟩, ?_⟩
      simpa only [NF.table, table, Complex.ofReal_intCast] using
        (eval_complexify F (a : ℝ) (b : ℝ)).symm
    · intro ht
      obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hu
      obtain ⟨ha, hb⟩ := mem_product.mp hab
      refine mem_image.mpr ⟨((a : ℂ), (b : ℂ)), mem_product.mpr
        ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩, ?_⟩
      simpa only [NF.table, table, Complex.ofReal_intCast] using eval_complexify F (a : ℝ) (b : ℝ)
  unfold NF.imageSize
  rw [h, card_image_of_injective _ Complex.ofReal_injective]
  rfl

theorem NumberFieldER.integer (h : NumberFieldER) : IntegerER := by
  intro d ε hε
  obtain ⟨c, hc, hbound⟩ := h (d + 1) 1 (by omega) (by decide) ε hε
  refine ⟨c, hc, ?_⟩
  intro F hd hn A B ha he
  have hdeg : (complexify F).totalDegree ≤ d + 1 := by
    rw [totalDegree_complexify]
    omega
  have h' := hbound (complexify F) hdeg (nonspecial_complexify hn)
    (⊥ : IntermediateField ℚ ℂ) inferInstance (by rw [IntermediateField.finrank_bot])
    (integerSet A) (integerSet B) (integerSet_mem A) (integerSet_mem B)
    (by rwa [card_integerSet]) (by rwa [card_integerSet, card_integerSet])
  change c * ((integerSet A).card : ℝ) ^ (2 - ε) ≤
    (NF.imageSize (complexify F) (integerSet A) (integerSet B) : ℝ) at h'
  rw [card_integerSet, imageSize_complexify] at h'
  exact h'

end ER
