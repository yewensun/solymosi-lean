import ER.NF.Statement
import Statements.UniformBombieriLang

/-!
The arithmetic counting step over a number field of bounded degree.
The field only constrains the point coordinates. The defining equations
are allowed to have arbitrary complex coefficients.
-/

namespace ER.NF

open UniformBombieriLang
open UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

/-- Assign to every point a cover member containing it. Outside the exceptional set
such a member contains at most one point, so the assignment is injective. -/
private theorem card_le_cover {α : Type*} {B : ℕ} {E : Set α}
    {C : Set (Set α)} (hC : C.encard ≤ B)
    (hpieces : ∀ Z ∈ C, Z.Subsingleton ∨ Z ⊆ E)
    (S : Finset α) (hS : ∀ x ∈ S, x ∈ ⋃₀ C ∧ x ∉ E) :
    S.card ≤ B := by
  have hex : ∀ x : (S : Set α), ∃ Z : C, x.val ∈ Z.val := by
    intro x
    obtain ⟨Z, hZ, hx⟩ := Set.mem_sUnion.mp (hS x.val x.property).1
    exact ⟨⟨Z, hZ⟩, hx⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro x y hxy
    rcases hpieces (f x).val (f x).property with hsingle | hsub
    · apply Subtype.ext
      exact hsingle (hf x) (by rw [hxy]; exact hf y)
    · exact ((hS x.val x.property).2 (hsub (hf x))).elim
  let e : (S : Set α) ↪ C := ⟨f, hinj⟩
  have hbound := e.encard_le.trans hC
  rw [Set.encard_coe_eq_coe_finsetCard] at hbound
  exact_mod_cast hbound

/-- Points of the fiber over K outside `E` satisfy the Lang cardinality bound.
The arithmetic input is the explicit hypothesis `u`. -/
theorem lang_off_exception (u : UniformBombieriLang.Statement) {σ N : ℕ}
    {K : IntermediateField ℚ ℂ} (hK : FiniteDimensional ℚ K) (hl : Module.finrank ℚ K ≤ σ)
    (_hσ : 1 ≤ σ) (hN : N ≤ σ) (X E : Set (Fin N → ℂ))
    (hX : CutOutInWeight σ X)
    (hE : ∀ Z, Irred X Z → CutOutInWeight (ack 23 (σ + 1)) Z →
      (∀ e, ¬ Dominates e Z) → Z.Subsingleton ∨ Z ⊆ E)
    (S : Finset (Fin N → ℂ))
    (hS : ∀ x ∈ S, x ∈ X ∧ x ∉ E ∧ ∀ i, x i ∈ K) :
    S.card ≤ ack 23 (σ + 1) := by
  let F := IntermediateField.adjoin ℚ (∅ : Set ℂ)
  have hFK : F ≤ K := IntermediateField.adjoin_le_iff.mpr (Set.empty_subset _)
  let L := IntermediateField.extendScalars hFK
  have hrank : Module.rank F L ≤ σ := by
    apply (Module.rank_top_le_rank_of_isScalarTower ℚ F L).trans
    change Module.rank ℚ K ≤ _
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hl
  have hempty : AlgebraicIndepOn ℚ id (∅ : Set ℂ) :=
    algebraicIndependent_empty_type
  obtain ⟨C, hC, hcover, hpieces⟩ :=
    u.2.1 ℂ σ N hN ∅ hempty L hrank X hX
  refine card_le_cover (E := E) hC ?_ S ?_
  · intro Z hZ
    obtain ⟨hirr, hdeg, hdom⟩ := hpieces Z hZ
    exact hE Z hirr hdeg hdom
  · intro x hx
    obtain ⟨hxX, hxE, hint⟩ := hS x hx
    refine ⟨hcover ⟨hxX, ?_⟩, hxE⟩
    exact fun i => (IntermediateField.mem_extendScalars hFK).mpr (hint i)

end ER.NF
