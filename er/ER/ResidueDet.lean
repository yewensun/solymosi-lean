import Mathlib

/-!
# Determinants of complementary minors and augmented Jacobians

Use orthogonality to make the product of two augmented matrices block
triangular. Squaring removes the sign of the chosen ordering of the columns.
-/

namespace ER.ResidueDet

open Matrix

variable {Γ V T E : Type*}
variable [Fintype Γ] [DecidableEq Γ] [Fintype T] [DecidableEq T] [Fintype V]

section Ring

variable [CommRing E]

/-- The rank function may have ties. Each nonzero off-diagonal entry
must point to a strictly larger rank. -/
theorem det_of_triangular (M : Matrix Γ Γ E) (rank : Γ → ℕ)
    (h : ∀ i j, i ≠ j → M i j ≠ 0 → rank i < rank j) :
    M.det = ∏ i, M i i := by
  classical
  rw [det_apply, Finset.sum_eq_single (1 : Equiv.Perm Γ)]
  · simp
  · intro σ _ hσ
    have hzero : ∏ i, M (σ i) i = 0 := by
      by_contra hn
      have hne (i : Γ) : M (σ i) i ≠ 0 :=
        fun hz => hn (Finset.prod_eq_zero (Finset.mem_univ i) hz)
      have hle (i : Γ) : rank (σ i) ≤ rank i := by
        by_cases he : σ i = i
        · exact le_of_eq (congrArg rank he)
        · exact (h _ _ he (hne _)).le
      obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
        by_contra! hc
        exact hσ (Equiv.ext hc)
      have hlt : ∑ i, rank (σ i) < ∑ i, rank i :=
        Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, h _ _ hj (hne j)⟩
      exact hlt.ne (Equiv.sum_comp σ rank)
    rw [hzero, smul_zero]
  · simp

theorem det_of_triangular_rev (M : Matrix Γ Γ E) (rank : Γ → ℕ)
    (h : ∀ i j, i ≠ j → M i j ≠ 0 → rank j < rank i) :
    M.det = ∏ i, M i i := by
  rw [← det_transpose]
  exact det_of_triangular Mᵀ rank (fun i j hij => h j i hij.symm)

/-- The Gram determinant gives the same squared determinant in every
ordering of the columns. -/
theorem det_sq_reorder (A : Matrix Γ V E) (e f : Γ ≃ V) :
    (A.submatrix id e).det ^ 2 = (A.submatrix id f).det ^ 2 := by
  have he (g : Γ ≃ V) : (A.submatrix id g).det ^ 2 = (A * Aᵀ).det := by
    calc
      _ = (A.submatrix id g * (A.submatrix id g)ᵀ).det := by
        rw [det_mul, det_transpose, sq]
      _ = _ := by rw [transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  exact (he e).trans (he f).symm

/-- Common column ordering on both stacks, so the sign cancels. -/
theorem augmented (R S : Matrix Γ V E) (D B : Matrix T V E)
    (e : (Γ ⊕ T) ≃ V) (h : D * Rᵀ = 0) :
    ((R.fromRows B).submatrix id e).det * ((S.fromRows D).submatrix id e).det =
      (R * Sᵀ).det * (D * Bᵀ).det := by
  have ho : R * Dᵀ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using
      congrArg Matrix.transpose h
  calc
    _ = (((R.fromRows B).submatrix id e) * ((S.fromRows D).submatrix id e)ᵀ).det := by
      rw [det_mul, det_transpose]
    _ = _ := by
      rw [transpose_submatrix, submatrix_mul_equiv, submatrix_id_id, transpose_fromRows,
        fromRows_mul_fromCols, ho, det_fromBlocks_zero₁₂]
      rw [← det_transpose (B * Dᵀ), transpose_mul, transpose_transpose]

/-- The first block of rows of an invertible stack has a right inverse. -/
theorem exists_dual (R : Matrix Γ V E) (C : Matrix T V E)
    (e : (Γ ⊕ T) ≃ V) (hc : IsUnit ((R.fromRows C).submatrix id e).det) :
    ∃ S : Matrix Γ V E, R * Sᵀ = 1 := by
  let M := (R.fromRows C).submatrix id e
  have hM : M.submatrix Sum.inl e.symm = R := by
    ext i j
    simp [M]
  refine ⟨(M⁻¹.submatrix e.symm Sum.inl)ᵀ, ?_⟩
  rw [transpose_transpose, ← hM, submatrix_mul_equiv, mul_nonsing_inv M hc,
    submatrix_one _ Sum.inl_injective]

/-- A common normalization works for every matrix of additional rows. -/
theorem stacked_of_isUnit (R : Matrix Γ V E) (D B C : Matrix T V E)
    (e : (Γ ⊕ T) ≃ V) (h : D * Rᵀ = 0)
    (hc : IsUnit ((R.fromRows C).submatrix id e).det) :
    ((R.fromRows B).submatrix id e).det * (D * Cᵀ).det =
    ((R.fromRows C).submatrix id e).det * (D * Bᵀ).det := by
  obtain ⟨S, hS⟩ := exists_dual R C e hc
  have he (A : Matrix T V E) :
      ((R.fromRows A).submatrix id e).det * ((S.fromRows D).submatrix id e).det =
        (D * Aᵀ).det := by
    rw [augmented R S D A e h, hS, det_one, one_mul]
  rw [← he C, ← he B, mul_left_comm]

variable [DecidableEq V]

/-- Select the rows of the identity indexed by a map into the vertex set. -/
def selector (u : Γ → V) : Matrix Γ V E := (1 : Matrix V V E).submatrix u id

omit [Fintype Γ] [DecidableEq Γ] [Fintype T] [DecidableEq T] in
theorem mul_selector_transpose (R : Matrix T V E) (u : Γ → V) :
    R * (selector u)ᵀ = R.submatrix id u := by
  rw [selector, transpose_submatrix, transpose_one]
  exact mul_submatrix_one (Equiv.refl V) u R

omit [Fintype V] in
theorem det_stack_right (R : Matrix Γ V E) (e : (Γ ⊕ T) ≃ V) :
    ((R.fromRows (selector (e ∘ Sum.inr))).submatrix id e).det =
      (R.submatrix id (e ∘ Sum.inl)).det := by
  have he : (R.fromRows (selector (e ∘ Sum.inr))).submatrix id e =
      fromBlocks (R.submatrix id (e ∘ Sum.inl)) (R.submatrix id (e ∘ Sum.inr))
        0 (1 : Matrix T T E) := by
    ext (i | i) (j | j) <;> simp [selector, Matrix.one_apply]
  rw [he, det_fromBlocks_zero₂₁, det_one, mul_one]

omit [Fintype V] in
theorem det_stack_left (D : Matrix T V E) (e : (Γ ⊕ T) ≃ V) :
    (((selector (e ∘ Sum.inl)).fromRows D).submatrix id e).det =
      (D.submatrix id (e ∘ Sum.inr)).det := by
  have he : ((selector (e ∘ Sum.inl)).fromRows D).submatrix id e =
      fromBlocks (1 : Matrix Γ Γ E) 0 (D.submatrix id (e ∘ Sum.inl))
        (D.submatrix id (e ∘ Sum.inr)) := by
    ext (i | i) (j | j) <;> simp [selector, Matrix.one_apply]
  rw [he, det_fromBlocks_zero₁₂, det_one, one_mul]

/-- The complementary minor relation needs no nonvanishing assumption. -/
theorem complementary (R : Matrix Γ V E) (D : Matrix T V E)
    (e f : (Γ ⊕ T) ≃ V) (h : D * Rᵀ = 0) :
    (R.submatrix id (e ∘ Sum.inl)).det ^ 2 * (D.submatrix id (f ∘ Sum.inr)).det ^ 2 =
    (R.submatrix id (f ∘ Sum.inl)).det ^ 2 * (D.submatrix id (e ∘ Sum.inr)).det ^ 2 := by
  have he := augmented R (selector (e ∘ Sum.inl)) D (selector (f ∘ Sum.inr)) f h
  erw [mul_selector_transpose R (e ∘ Sum.inl), mul_selector_transpose D (f ∘ Sum.inr)] at he
  rw [← mul_pow, ← he, mul_pow, det_stack_right, det_sq_reorder _ f e, det_stack_left]

end Ring

section Field

variable [Field E]

/-- Over a field one can use either invertible stack. When both are singular, both sides vanish. -/
theorem stacked_exact (R : Matrix Γ V E) (D B C : Matrix T V E)
    (e : (Γ ⊕ T) ≃ V) (h : D * Rᵀ = 0) :
    ((R.fromRows B).submatrix id e).det * (D * Cᵀ).det =
    ((R.fromRows C).submatrix id e).det * (D * Bᵀ).det := by
  by_cases hc : ((R.fromRows C).submatrix id e).det = 0
  · by_cases hb : ((R.fromRows B).submatrix id e).det = 0
    · rw [hb, hc, zero_mul, zero_mul]
    exact (stacked_of_isUnit R D C B e h (isUnit_iff_ne_zero.mpr hb)).symm
  exact stacked_of_isUnit R D B C e h (isUnit_iff_ne_zero.mpr hc)

theorem stacked (R : Matrix Γ V E) (D B C : Matrix T V E)
    (e : (Γ ⊕ T) ≃ V) (h : D * Rᵀ = 0) :
    ((R.fromRows B).submatrix id e).det ^ 2 * (D * Cᵀ).det ^ 2 =
    ((R.fromRows C).submatrix id e).det ^ 2 * (D * Bᵀ).det ^ 2 := by
  rw [← mul_pow, ← mul_pow, stacked_exact R D B C e h]

/-- Distinct orderings of the columns are allowed after squaring. -/
theorem stacked_reordered (R : Matrix Γ V E) (D B C : Matrix T V E)
    (e f : (Γ ⊕ T) ≃ V) (h : D * Rᵀ = 0) :
    ((R.fromRows B).submatrix id e).det ^ 2 * (D * Cᵀ).det ^ 2 =
    ((R.fromRows C).submatrix id f).det ^ 2 * (D * Bᵀ).det ^ 2 := by
  rw [det_sq_reorder _ f e, stacked R D B C e h]

end Field
end ER.ResidueDet
