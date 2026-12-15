import ER.Rows
import ER.Cover
import ER.Polynomial

/-!
The row-curve branch of Section 5. The geometric input is a bounded exceptional
locus and a curve containing the collisions at each remaining pair of rows.
-/

namespace ER

open UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

/-- Outside the zero locus of `q`, the allowed members of a Lang cover of
the collision variety are singletons. The polynomial and the varieties
may have arbitrary complex coefficients. -/
def RowGeometry (F : Poly) (C σ : ℕ) : Prop :=
  ∃ q : MvPolynomial (Fin 2) ℂ, q ≠ 0 ∧ q.totalDegree ≤ C ∧ 2 ≤ σ ∧
    ∀ x y : ℤ, MvPolynomial.eval ![(x : ℂ), (y : ℂ)] q ≠ 0 →
      ∃ X : Set (Fin 2 → ℂ), CutOutInWeight σ X ∧
        (∀ Z, Irred X Z → CutOutInWeight (ack 23 (σ + 1)) Z →
          (∀ e, ¬ Dominates e Z) → Z.Subsingleton) ∧
        (∀ a b : ℤ, table F x a = table F y b → ![(a : ℂ), (b : ℂ)] ∈ X)

/-- Embed the column pairs into `ℂ²` and apply the covering theorem with
empty exception. Distinct ordered pairs give distinct complex points. -/
private theorem row_lang_bound (u : UniformBombieriLang.Statement)
    {σ : ℕ} (hσ : 2 ≤ σ) (X : Set (Fin 2 → ℂ)) (hX : CutOutInWeight σ X)
    (hZ : ∀ Z, Irred X Z → CutOutInWeight (ack 23 (σ + 1)) Z →
      (∀ e, ¬ Dominates e Z) → Z.Subsingleton)
    {F : Poly} (p : ℤ × ℤ) (B : Finset ℤ)
    (hmem : ∀ a b : ℤ, table F p.1 a = table F p.2 b → ![(a : ℂ), (b : ℂ)] ∈ X) :
    rowCollisions (table F) B p ≤ ack 23 (σ + 1) := by
  classical
  let embed (z : ℤ × ℤ) := ![(z.1 : ℂ), (z.2 : ℂ)]
  have hinj : Function.Injective embed := by
    intro z w heq
    exact Prod.ext (Int.cast_injective (α := ℂ) (congrFun heq 0))
      (Int.cast_injective (α := ℂ) (congrFun heq 1))
  unfold rowCollisions
  rw [← Finset.card_image_of_injective _ hinj]
  apply lang_off_exception u (by omega) hσ X ∅ hX
    (fun Z hi hd hn => Or.inl (hZ Z hi hd hn))
  intro x hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨hmem z.1 z.2 (Finset.mem_filter.mp hz).2, Set.notMem_empty _, ?_⟩
  intro i
  fin_cases i
  · exact ⟨z.1, rfl⟩
  · exact ⟨z.2, rfl⟩

/-- Quadratic expansion in the row-curve case, including the loss from
deleting the constant rows of a nonspecial polynomial. -/
theorem row_quadratic (u : UniformBombieriLang.Statement) (F : Poly) (hf : ¬ Special F)
    (C σ : ℕ) (hg : RowGeometry F C σ) (A B : Finset ℤ) (hAB : A.card = B.card)
    (hn : 0 < A.card) (hd : 2 * F.totalDegree ≤ A.card) :
    A.card ^ 2 ≤ (4 * (C * F.totalDegree + ack 23 (σ + 1))) *
      ((A ×ˢ B).image (fun p => table F p.1 p.2)).card := by
  obtain ⟨q, hq, hdeg, hσ, hgeom⟩ := hg
  have hgood : ∀ p ∈ A ×ˢ A, MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)] q ≠ 0 →
      rowCollisions (table F) B p ≤ ack 23 (σ + 1) := by
    intro p _ hp
    obtain ⟨X, hX, hZ, hmem⟩ := hgeom p.1 p.2 hp
    exact row_lang_bound u hσ X hX hZ p B hmem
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

end ER
