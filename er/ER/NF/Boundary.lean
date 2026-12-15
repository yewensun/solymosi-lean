import ER.NF.Cover

namespace ER.NF

open UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

/-- Count configurations outside the exceptional locus by grouping them by boundary.
The point coordinates need only determine a configuration once its boundary is fixed. -/
theorem count_boundary {T β : Type} [DecidableEq β]
    (u : UniformBombieriLang.Statement) {σ N : ℕ}
    {K : IntermediateField ℚ ℂ} (hK : FiniteDimensional ℚ K) (hl : Module.finrank ℚ K ≤ σ)
    (hσ : 1 ≤ σ) (hN : N ≤ σ)
    (X E : β → Set (Fin N → ℂ))
    (hX : ∀ b, CutOutInWeight σ (X b))
    (hE : ∀ b Z, Irred (X b) Z → CutOutInWeight (ack 23 (σ + 1)) Z →
      (∀ e, ¬ Dominates e Z) → Z.Subsingleton ∨ Z ⊆ E b)
    (S : Finset T) (b : T → β) (f : T → Fin N → ℂ)
    (hinj : Set.InjOn (fun t => (b t, f t)) (S : Set T))
    (hS : ∀ t ∈ S, f t ∈ X (b t) ∧ f t ∉ E (b t) ∧ ∀ i, f t i ∈ K) :
    S.card ≤ (S.image b).card * ack 23 (σ + 1) := by
  classical
  rw [Nat.mul_comm]
  refine Finset.card_le_mul_card_image (f := b) S _ ?_
  intro y _
  let Sy := S.filter (fun t => b t = y)
  have hfy : Set.InjOn f (Sy : Set T) := by
    intro t ht t' ht' heq
    obtain ⟨htS, hty⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht'S, ht'y⟩ := Finset.mem_filter.mp ht'
    exact hinj htS ht'S (Prod.ext (hty.trans ht'y.symm) heq)
  change Sy.card ≤ _
  rw [← Finset.card_image_of_injOn hfy]
  refine lang_off_exception u hK hl hσ hN (X y) (E y) (hX y) (hE y) (Sy.image f) ?_
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨htS, hty⟩ := Finset.mem_filter.mp ht
  simpa only [hty] using hS t htS

end ER.NF
