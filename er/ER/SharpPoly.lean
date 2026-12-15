import ER.SharpDefs

/-!
# The quadratic example X(X+Y)

The vertical slice at X=1 forces the outer polynomial of either special form
to be affine. A mixed difference excludes the additive form. In the product
case a constant shift would have to make every two-by-two determinant zero.
-/

namespace ER.Sharp

open Finset MvPolynomial

theorem eval_poly (x y : ℝ) : eval ![x,y] poly = x * (x+y) := by
  simp [poly]

/-- The linear factor has degree exactly one since it is not constant. -/
theorem degree : poly.totalDegree = 2 := by
  let Q : Poly := X 0 + X 1
  have hu : Q.totalDegree ≤ 1 := (totalDegree_add _ _).trans (by simp)
  have hl : Q.totalDegree ≠ 0 := by
    intro h
    have he := totalDegree_eq_zero_iff_eq_C.mp h
    have h₀ := congrArg (eval ![(0 : ℝ), 0]) he
    have h₁ := congrArg (eval ![(1 : ℝ), 0]) he
    rw [eval_C] at h₀ h₁
    have hh := h₀.trans h₁.symm
    simp [Q] at hh
  have hn : Q ≠ 0 := by intro h; exact hl (by rw [h, totalDegree_zero])
  change ((X 0 : Poly) * Q).totalDegree = 2
  rw [totalDegree_mul_of_isDomain (X_ne_zero _) hn, totalDegree_X]
  omega

private theorem affine_outer (P W : Polynomial ℝ)
    (h : ∀ t, 1 + t = P.eval (W.eval t)) :
    ∃ a b : ℝ, ∀ t, P.eval t = a * t + b := by
  have he : P.comp W = Polynomial.X + Polynomial.C 1 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_comp, ← h, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, add_comm]
  have hd : P.natDegree * W.natDegree = 1 := by
    rw [← Polynomial.natDegree_comp, he, Polynomial.natDegree_X_add_C]
  obtain ⟨a,b,hp⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one
    (Nat.eq_one_of_mul_eq_one_right hd).le
  exact ⟨a,b,fun t => by simp [hp]⟩

/-- No outer composition of sums or products of real univariates gives poly. -/
theorem nonspecial : ¬ Special poly := by
  rintro (⟨P,U,V,h⟩ | ⟨P,U,V,h⟩)
  · have h1 (t : ℝ) :
        1+t = P.eval ((Polynomial.C (U.eval 1) + V).eval t) := by
      simpa [eval_poly] using h 1 t
    obtain ⟨a,b,hp⟩ := affine_outer P _ h1
    have he (x y : ℝ) : x * (x+y) = a * (U.eval x + V.eval y) + b := by
      rw [← eval_poly, h, hp]
    linarith [he 0 0, he 1 0, he 0 1, he 1 1]
  · have h1 (t : ℝ) :
        1+t = P.eval ((Polynomial.C (U.eval 1) * V).eval t) := by
      simpa [eval_poly] using h 1 t
    obtain ⟨a,b,hp⟩ := affine_outer P _ h1
    have he (x y : ℝ) : x * (x+y) - b = a * (U.eval x * V.eval y) := by
      rw [← eval_poly, h, hp, add_sub_cancel_right]
    have det (x z : ℝ) :
        (x * (x+0) - b) * (z * (z+1) - b) =
        (x * (x+1) - b) * (z * (z+0) - b) := by
      simp_rw [he]
      ring
    linarith [det 0 1, det 1 2]

theorem card_interval (N : ℕ) : (interval N).card = N := by
  unfold interval
  have hinj : Function.Injective (fun t : ℕ => (t : ℤ)) := by
    intro t u he
    exact Int.ofNat_injective he
  rw [card_image_of_injective _ hinj, card_range]

/-- On [0,N) each value is a product of two natural numbers below 2N.
This also covers the empty interval. -/
theorem interval_bound (N : ℕ) :
    imageSize poly (interval N) (interval N) ≤ (products (2*N)).card := by
  unfold imageSize
  refine le_trans ?_ (card_image_le (f := fun t : ℕ => (t : ℝ))
    (s := products (2*N)))
  apply card_le_card
  intro z hz
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hz
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  change x ∈ interval N at hx
  change y ∈ interval N at hy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  rw [mem_range] at hi hj
  apply mem_image.mpr
  refine ⟨i * (i+j), ?_, ?_⟩
  · exact mem_image.mpr ⟨(i,i+j), mem_product.mpr
      ⟨mem_range.mpr (by simp only; omega), mem_range.mpr (by simp only; omega)⟩, rfl⟩
  · simp [table, eval_poly]

end ER.Sharp
