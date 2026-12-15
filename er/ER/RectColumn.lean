import ER.RectAffine
import ER.ResidueDet

/-!
# Changing the chosen endpoint of vertical columns

A derivation that fixes the horizontal edges kills each algebraic
transfer factor. This gives the vertical derivative by multiplication
down the column. The full determinant then follows by triangularity.
-/

noncomputable section
namespace ER.Rect.Affine

open Program FormFrame

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private theorem transfer_mul {n : ℕ} (f : Fin (n+1) → E) (d : Fin n → E)
    (h : ∀ i, f i.succ = d i * f i.castSucc) :
    f (Fin.last n) = (∏ i, d i) * f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := ih (fun i => f i.succ) (fun i => d i.succ) (fun i => h i.succ)
    rw [Fin.prod_univ_succ]
    change f (Fin.last n).succ = _
    rw [he,h 0,mul_left_comm]
    rw [← mul_assoc]
    rfl

variable {n : ℕ} [NeZero n] [CharZero K]
variable {c : K} {A U V : Polynomial K} {e : ℕ} {z : Fin (Size n) → E}

def columnProduct (U V : Polynomial K) (z : Fin (Size n) → E) (j : Fin n) :=
  ∏ i, D U V z i j

variable (hA : A ≠ 0) (hU : U ≠ 0) (he : 0 < e)
    (hc : (program n).CutCompatible (H c A U V e) z)
    (hp : AlgebraicIndependent K ((program n).cutProjection z))

include hA hU he hc hp

omit [CharZero K] in
theorem columnProduct_ne_zero (j : Fin n) : columnProduct U V z j ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => D_ne_zero hA hU he hc hp i j)

theorem D_deriv (δ : Derivation K E E) (hδ : ∀ i j, δ (X z i j) = 0)
    (i j : Fin n) : δ (D U V z i j) = 0 := by
  have : CharZero E := Algebra.charZero_of_charZero K E
  have h := congrArg δ (D_pow hA hU he hc hp i j)
  rw [δ.leibniz_pow,δ.leibniz_div,δ.map_aeval,δ.map_aeval,hδ,hδ,
    smul_zero,smul_zero,smul_zero,smul_zero,sub_zero,smul_zero,nsmul_eq_mul,smul_eq_mul] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (Nat.cast_ne_zero.mpr he.ne'))).resolve_left (pow_ne_zero _ (D_ne_zero hA hU he hc hp i j))

theorem column_deriv (δ : Derivation K E E) (hδ : ∀ i j, δ (X z i j) = 0) (j : Fin n) :
    δ (Y z (Fin.last n) j) = columnProduct U V z j * δ (Y z 0 j) := by
  apply transfer_mul (fun i => δ (Y z i j)) (fun i => D U V z i j)
  intro i
  have hg (a : Fin (n+1)) : δ (g U V (X z i a)) = 0 := by
    simp [g,Derivation.leibniz_div,Derivation.map_aeval,hδ]
  rw [recurrence hA hU he hc hp i j,map_sub,δ.leibniz,map_add,hg,hg,
    D_deriv hA hU he hc hp δ hδ,add_zero,smul_zero,add_zero,sub_zero,smul_eq_mul]

omit hA hU he hc hp in
def selected (z : Fin (Size n) → E) (swap : Fin n → Bool) : Free n → E :=
  Sum.elim (fun p => X z p.1 p.2)
    (fun j => if swap j then Y z (Fin.last n) j else Y z 0 j)

variable {δ : Fin (dim (n-1) (n-1) (n^2)) → Derivation K E E}
    (hδ : jacobian δ ((program n).frame z) = 1)

include hδ

omit hA hU he hc hp [CharZero K] in
theorem dual_free (a b : Free n) :
    δ (frameEquiv n a) (free z b) = if a = b then 1 else 0 := by
  have h := congrArg (fun M => M (frameEquiv n a) (frameEquiv n b)) hδ
  rw [free_eq_frame]
  simpa only [jacobian,Matrix.of_apply,Matrix.one_apply,Equiv.apply_eq_iff_eq,Function.comp_apply]
    using h

private theorem dual_selected_y (swap : Fin n → Bool) (i j : Fin n) :
    δ (frameEquiv n (.inr i)) (selected z swap (.inr j)) =
      (if swap j then columnProduct U V z j else 1) * (if i = j then 1 else 0) := by
  have hkill (a : Fin n) (b : Fin (n+1)) :
      δ (frameEquiv n (.inr i)) (X z a b) = 0 := by
    simpa only [free_horizontal,Sum.inr_ne_inl,↓reduceIte] using dual_free hδ (.inr i) (.inl (a,b))
  have ht : δ (frameEquiv n (.inr i)) (Y z 0 j) = if i = j then 1 else 0 := by
    simpa only [free_vertical,Sum.inr.injEq] using dual_free hδ (.inr i) (.inr j)
  cases hs : swap j
  · simpa [selected,hs] using ht
  · simpa only [selected,Sum.elim_inr,hs,↓reduceIte,ht] using
      column_deriv hA hU he hc hp _ hkill j

/-- Swapping any chosen columns changes the determinant by the product of
the corresponding transfers. Both the input and output are indexed in
the original frame order, so no permutation sign enters. -/
theorem det_selected (swap : Fin n → Bool) :
    (jacobian δ (selected z swap ∘ (frameEquiv n).symm)).det =
      ∏ j, if swap j then columnProduct U V z j else 1 := by
  let M : Matrix (Free n) (Free n) E :=
    Matrix.of fun a b => δ (frameEquiv n a) (selected z swap b)
  have hm : (jacobian δ (selected z swap ∘ (frameEquiv n).symm)).submatrix
      (frameEquiv n) (frameEquiv n) = M := by
    ext a b
    simp only [M,jacobian,Matrix.of_apply,Matrix.submatrix_apply,Function.comp_apply,
      Equiv.symm_apply_apply]
  have hleft (a : Free n) (p : Fin n × Fin (n+1)) :
      M a (.inl p) = if a = .inl p then 1 else 0 := dual_free hδ a (.inl p)
  have hright (i j : Fin n) : M (.inr i) (.inr j) =
      (if swap j then columnProduct U V z j else 1) * (if i = j then 1 else 0) :=
    dual_selected_y hA hU he hc hp hδ swap i j
  let rank : Free n → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)
  have hu : ∀ a b, a ≠ b → M a b ≠ 0 → rank a < rank b := by
    rintro a (p | j) hab hne
    · exact (hne (by rw [hleft,ite_eq_right hab])).elim
    rcases a with p | i
    · exact zero_lt_one
    · exact (hne (by rw [hright,ite_eq_right (fun h => hab (congrArg Sum.inr h)),mul_zero])).elim
  rw [← Matrix.det_submatrix_equiv_self (frameEquiv n),hm,ResidueDet.det_of_triangular M rank hu,
    Fintype.prod_sum_type]
  simp [hleft,hright]

end ER.Rect.Affine
