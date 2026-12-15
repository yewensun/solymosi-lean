import ER.NF.Rows
import ER.NF.Cover
import ER.NF.Polynomial

/-!
The row-curve branch of Section 5. The geometric input is a bounded exceptional
locus and a curve containing the collisions at each remaining pair of rows.
-/

namespace ER.NF

open UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

/-- Outside the zero locus of `q`, the allowed members of a Lang cover of
the collision variety are singletons. The polynomial and the varieties
may have arbitrary complex coefficients. -/
def RowGeometry (F : Poly) (C σ : ℕ) : Prop :=
  ∃ q : MvPolynomial (Fin 2) ℂ, q ≠ 0 ∧ q.totalDegree ≤ C ∧ 2 ≤ σ ∧
    ∀ x y : ℂ, MvPolynomial.eval ![x, y] q ≠ 0 →
      ∃ X : Set (Fin 2 → ℂ), CutOutInWeight σ X ∧
        (∀ Z, Irred X Z → CutOutInWeight (ack 23 (σ + 1)) Z →
          (∀ e, ¬ Dominates e Z) → Z.Subsingleton) ∧
        (∀ a b : ℂ, table F x a = table F y b → ![a, b] ∈ X)

/-- Embed the column pairs into `ℂ²` and apply the covering theorem with
empty exception. Distinct ordered pairs give distinct complex points. -/
private theorem row_lang_bound (u : UniformBombieriLang.Statement)
    {σ : ℕ} (hσ : 2 ≤ σ) (X : Set (Fin 2 → ℂ)) (hX : CutOutInWeight σ X)
    (hZ : ∀ Z, Irred X Z → CutOutInWeight (ack 23 (σ + 1)) Z →
      (∀ e, ¬ Dominates e Z) → Z.Subsingleton)
    {F : Poly} (p : ℂ × ℂ) (B : Finset ℂ)
    {K : IntermediateField ℚ ℂ} (hK : FiniteDimensional ℚ K) (hl : Module.finrank ℚ K ≤ σ)
    (hB : ∀ b ∈ B, b ∈ K)
    (hmem : ∀ a b : ℂ, table F p.1 a = table F p.2 b → ![a, b] ∈ X) :
    rowCollisions (table F) B p ≤ ack 23 (σ + 1) := by
  classical
  let embed (z : ℂ × ℂ) := ![z.1, z.2]
  have hinj : Function.Injective embed := by
    intro z w heq
    exact Prod.ext (congrFun heq 0) (congrFun heq 1)
  unfold rowCollisions
  rw [← Finset.card_image_of_injective _ hinj]
  apply lang_off_exception u hK hl (by omega) hσ X ∅ hX
    (fun Z hi hd hn => Or.inl (hZ Z hi hd hn))
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨hmem z.1 z.2 (Finset.mem_filter.mp hz).2, Set.notMem_empty _, ?_⟩
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
  intro i
  fin_cases i
  · exact hB z.1 ha
  · exact hB z.2 hb

/-- Quadratic expansion in the row-curve case, including the loss from
deleting the constant rows of a nonspecial polynomial. -/
theorem row_quadratic (u : UniformBombieriLang.Statement) (F : Poly) (hf : ¬ Special F)
    (C σ : ℕ) (hg : RowGeometry F C σ) (A B : Finset ℂ) (hK : Inputs σ A B)
    (hAB : A.card = B.card)
    (hn : 0 < A.card) (hd : 2 * F.totalDegree ≤ A.card) :
    A.card ^ 2 ≤ (4 * (C * F.totalDegree + ack 23 (σ + 1))) *
      ((A ×ˢ B).image (fun p => table F p.1 p.2)).card := by
  obtain ⟨q, hq, hdeg, hσ, hgeom⟩ := hg
  obtain ⟨K, hfK, hl, _, hB⟩ := hK
  have hgood : ∀ p ∈ A ×ˢ A, MvPolynomial.eval ![p.1, p.2] q ≠ 0 →
      rowCollisions (table F) B p ≤ ack 23 (σ + 1) := by
    intro p _ hp
    obtain ⟨X, hX, hZ, hmem⟩ := hgeom p.1 p.2 hp
    exact row_lang_bound u hσ X hX hZ p B hfK hl hB hmem
  have h := row_image_bound_after_deletion (hAB ▸ hn) hAB.le hq (table_slice_bound F hf) hgood
  have hhalf : A.card ≤ 2 * (A.card - F.totalDegree) := by omega
  calc
    A.card ^ 2 ≤ (2 * (A.card - F.totalDegree)) ^ 2 := Nat.pow_le_pow_left hhalf _
    _ = 4 * (A.card - F.totalDegree) ^ 2 := by rw [mul_pow]; rfl
    _ ≤ _ := Nat.mul_le_mul_left 4 h
    _ ≤ _ := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
        (Nat.add_le_add_right (Nat.mul_le_mul_right F.totalDegree hdeg) _))

end ER.NF
