import ER.FormIData
import ER.GenericOrientation

/-!
# Choosing a center for the first separated family

When the exponent exceeds one, a constant outer factor would yield a
decomposition. At any root of the outer factor both weighted orders are
positive. For exponent one we first absorb the outer factor, then subtract
the value of the constant coefficient at a root of the linear coefficient.
In either case one translation separates the two orders.
-/

namespace ER.FormILimit

open Polynomial Separated

variable {k : Type} [Field k] {F : Biv k} {γ : k} {A U V : k[X]} {e : ℕ}

private theorem factor_at (P : k[X]) (h : P ≠ 0) (α : k) :
    ∃ Q : k[X], Q.eval α ≠ 0 ∧ P = (X - C α) ^ P.rootMultiplicity α * Q := by
  obtain ⟨Q, hQ, h0⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd h α
  exact ⟨Q, by rwa [dvd_iff_isRoot, IsRoot.def] at h0, hQ⟩

/-- Cancel the common first coefficient if the two orders coincide. -/
private theorem choose_shift (hU : U ≠ 0) (hV : ∀ β : k, V + C β * U ≠ 0) (α : k) :
    ∃ β : k, (V + C β * U).rootMultiplicity α ≠ U.rootMultiplicity α := by
  by_cases he : V.rootMultiplicity α = U.rootMultiplicity α
  · obtain ⟨U₀, hu, hu'⟩ := factor_at U hU α
    obtain ⟨V₀, _, hv'⟩ := factor_at V (by simpa using hV 0) α
    let β := -V₀.eval α / U₀.eval α
    have hw : X - C α ∣ V₀ + C β * U₀ := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_add, eval_mul, eval_C, div_mul_cancel₀ _ hu]
      exact add_neg_cancel _
    refine ⟨β, ne_of_gt ?_⟩
    apply (le_rootMultiplicity_iff (hV β)).mpr
    rw [pow_succ]
    convert mul_dvd_mul (dvd_refl ((X - C α) ^ U.rootMultiplicity α)) hw using 1
    rw [he] at hv'
    conv_lhs => rw [hu', hv']
    ring
  · exact ⟨0, by simpa using he⟩

/-- An identically vanishing translated coefficient would give a product. -/
private theorem shifted_ne_zero (hs : ¬ SpecialOver F)
    (hf : F = MvPolynomial.C γ + xp A * (xp U * MvPolynomial.X 1 + xp V) ^ e)
    (β : k) : V + C β * U ≠ 0 := by
  intro hz
  have hv : V = -(C β * U) := eq_neg_of_add_eq_zero_left hz
  apply hs
  right
  refine ⟨C γ + X, A * U ^ e, (X - C β) ^ e, ?_⟩
  intro x y
  rw [hf, hv]
  simp
  rw [mul_assoc, ← mul_pow]
  ring

private theorem prepare_at (hs : ¬ SpecialOver F) (hA : A ≠ 0) (hU : U ≠ 0)
    (he : 0 < e)
    (hf : F = MvPolynomial.C γ + xp A * (xp U * MvPolynomial.X 1 + xp V) ^ e)
    (α : k) (hr : A.IsRoot α ∨ (U.IsRoot α ∧ V.IsRoot α)) :
    Nonempty (Prepared (flipOver F) e) := by
  have hn := shifted_ne_zero hs hf
  obtain ⟨β,hβ⟩ := choose_shift hU hn α
  refine ⟨⟨α,β,γ,A,U,V + C β * U,he,hA,hU,hn β,?_,?_,?_,hβ⟩⟩
  · change Separated.flip F = _
    rw [hf]
    simp only [map_add, map_mul, map_pow, flip_C, flip_xp, flip_X₁, yp_C]
    ring
  · rcases hr with ha | ⟨hu,_⟩
    · exact Nat.add_pos_left ((rootMultiplicity_pos hA).mpr ha) _
    · exact Nat.add_pos_right _ (Nat.mul_pos he ((rootMultiplicity_pos hU).mpr hu))
  · rcases hr with ha | ⟨hu,hv⟩
    · exact Nat.add_pos_left ((rootMultiplicity_pos hA).mpr ha) _
    · apply Nat.add_pos_right
      apply Nat.mul_pos he
      apply (rootMultiplicity_pos (hn β)).mpr
      rw [IsRoot.def] at hu hv ⊢
      rw [eval_add, eval_mul, hu, hv, mul_zero, add_zero]

private theorem outer_nonconstant (hi : IndecompOver F) (hA : A ≠ 0) (he : 1 < e)
    (hf : F = MvPolynomial.C γ + xp A * (xp U * MvPolynomial.X 1 + xp V) ^ e) :
    0 < A.natDegree := by
  by_contra! h
  have ha := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  have hn : A.coeff 0 ≠ 0 := fun hz => hA (ha.trans (by rw [hz, C_0]))
  apply hi
  refine ⟨xp U * MvPolynomial.X 1 + xp V, C γ + C (A.coeff 0) * X ^ e, ?_, ?_⟩
  · rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_C_mul hn, natDegree_X_pow]
    · exact he
    · rw [natDegree_C, natDegree_C_mul hn, natDegree_X_pow]
      omega
  · rw [hf, map_add, map_mul, map_pow, aeval_C, aeval_C, aeval_X]
    conv_lhs => rw [ha,xp_C]
    rfl

private theorem linear_nonconstant (hs : ¬ SpecialOver F)
    (hf : F = MvPolynomial.C γ + xp A * (xp U * MvPolynomial.X 1 + xp V) ^ 1) :
    0 < (A * U).natDegree := by
  by_contra! h
  have ha := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  apply hs
  left
  refine ⟨C γ + X, A * V, C ((A * U).coeff 0) * X, ?_⟩
  intro x y
  have hxy := congrArg (Polynomial.eval x) ha
  rw [eval_mul, eval_C] at hxy
  rw [hf]
  simp [← hxy]
  ring

/-- Prepare the flipped polynomial for the first binomial degeneration. -/
theorem prepare [IsAlgClosed k] (hs : ¬ SpecialOver F) (hi : IndecompOver F)
    (hA : A ≠ 0) (hU : U ≠ 0) (he : 0 < e)
    (hf : F = MvPolynomial.C γ + xp A * (xp U * MvPolynomial.X 1 + xp V) ^ e) :
    Nonempty (Prepared (flipOver F) e) := by
  rcases (show 1 ≤ e from he).eq_or_lt with h | h
  · subst e
    have hd := linear_nonconstant hs hf
    obtain ⟨α, hr⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hd).ne'
    let c := (A * V).eval α
    have hf' : F = MvPolynomial.C (γ+c) + xp (1 : k[X]) *
        (xp (A*U) * MvPolynomial.X 1 + xp (A*V - C c)) ^ 1 := by
      rw [hf]
      simp
      ring
    apply prepare_at hs one_ne_zero (mul_ne_zero hA hU) one_pos hf' α
    exact .inr ⟨hr, by rw [IsRoot.def, eval_sub, eval_C]; exact sub_self _⟩
  · have hd := outer_nonconstant hi hA h hf
    obtain ⟨α, hr⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hd).ne'
    exact prepare_at hs hA hU he hf α (.inl hr)

end ER.FormILimit
