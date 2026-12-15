import ER.FormFrame

/-!
# Exchanges in the Jacobian of a moving cut

Hold all but one coordinate fixed. Contraction by the corresponding row of the
adjugate is a derivation whose value at a new coordinate is the exchanged
Jacobian determinant. It kills every algebraic function of the retained
coordinates. Differentiating a gate equation with this derivation gives the
signed exchange law, including at singular frames.
-/

noncomputable section

namespace ER.SweepFrame

open FormFrame MvPolynomial

variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra F K]
variable {n : ℕ}

/-- The new column may be any element of the function field. -/
def cofactor (D : Fin n → Derivation F K K) (u : Fin n → K) (i : Fin n) :
    Derivation F K K :=
  ∑ j, (jacobian D u).adjugate i j • D j

variable (D : Fin n → Derivation F K K) (u : Fin n → K) (i : Fin n)

theorem cofactor_apply (v : K) :
    cofactor D u i v = (jacobian D (Function.update u i v)).det := by
  have h : jacobian D (Function.update u i v) =
      (jacobian D u).updateCol i (fun j => D j v) := by
    ext j l
    by_cases hl : l = i <;> simp [hl, jacobian]
  rw [h, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [cofactor, Derivation.smul_apply, Matrix.mulVec, dotProduct]

@[simp] theorem cofactor_self :
    cofactor D u i (u i) = (jacobian D u).det := by
  rw [cofactor_apply, Function.update_eq_self]

theorem cofactor_of_ne {j : Fin n} (hji : j ≠ i) : cofactor D u i (u j) = 0 := by
  rw [cofactor_apply]
  apply Matrix.det_zero_of_column_eq hji
  intro l
  simp [jacobian, hji]

/-- Elements algebraic over the retained coordinates. In particular the
unchanged coordinates and every algebraic constant belong to this class. -/
def Fixed (F : Type) [Field F] [Algebra F K] (u : Fin n → K) (i : Fin n) (v : K) : Prop :=
  IsAlgebraic (IntermediateField.adjoin F (u '' {i}ᶜ)) v

variable {u i} {v : K}

theorem Fixed.coord {j : Fin n} (hji : j ≠ i) : Fixed F u i (u j) := by
  let A := IntermediateField.adjoin F (u '' {i}ᶜ)
  let a : A := ⟨u j, IntermediateField.subset_adjoin F _ ⟨j, hji, rfl⟩⟩
  exact isAlgebraic_algebraMap a

theorem Fixed.algebraic (hv : IsAlgebraic F v) : Fixed F u i v :=
  hv.extendScalars (algebraMap F _).injective

theorem Fixed.constant (c : F) : Fixed F u i (algebraMap F K c) :=
  Fixed.algebraic (isAlgebraic_algebraMap c)

theorem Fixed.zero [CharZero F] (hv : Fixed F u i v) : cofactor D u i v = 0 := by
  let A := IntermediateField.adjoin F (u '' {i}ᶜ)
  let d := cofactor D u i
  have ha (x : K) (hx : x ∈ A) : d x = 0 := by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact cofactor_of_ne D u i hj
    | algebraMap c => exact d.map_algebraMap c
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | inv a _ ha => rw [d.leibniz_inv, ha, smul_zero]
    | mul a b _ _ ha hb => rw [d.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  have hp : (d.compAlgebraMap A).mapCoeffs (minpoly A v) = 0 := by
    ext j
    rw [Derivation.mapCoeffs_apply]
    exact ha _ (Polynomial.coeff (minpoly A v) j).property
  have h := d.apply_aeval_eq v (minpoly A v)
  rw [minpoly.aeval, map_zero, hp, map_zero, map_zero, zero_add, smul_eq_mul] at h
  have hs : (minpoly A v).Separable := (minpoly.irreducible hv.isIntegral).separable
  exact (mul_eq_zero.mp h.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval A v))

section Chain

variable [Algebra k K]

/-- A chain rule in any finite set of variables. -/
theorem deriv_aeval {ι : Type} [Fintype ι] (d : Derivation k K K)
    (x : ι → K) (H : MvPolynomial ι k) :
    d (aeval x H) = ∑ j, aeval x (pderiv j H) * d (x j) := by
  classical
  induction H using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X P j hp =>
    simp only [map_mul, aeval_X, d.leibniz, smul_eq_mul, hp, pderiv_mul,
      pderiv_X, Pi.single_apply, map_add, add_mul, Finset.sum_add_distrib]
    simp [ite_mul, mul_ite, apply_ite (aeval x), Finset.mul_sum, mul_comm, mul_left_comm, add_comm]

end Chain

/-- Signed comparison of two lists without any division. This is an
identity of forms, valid for every frame of derivations. -/
def Exchange (F : Type) [Field F] [Algebra F K] (u v : Fin n → K) (a b : K) : Prop :=
  ∀ D : Fin n → Derivation F K K, a * (jacobian D u).det = b * (jacobian D v).det

namespace Exchange

variable {u v w : Fin n → K} {a b c d : K}

theorem refl (u : Fin n → K) (a : K) : Exchange F u u a a := fun _ => rfl

theorem symm (h : Exchange F u v a b) : Exchange F v u b a := fun D => (h D).symm

theorem trans (h : Exchange F u v a b) (h' : Exchange F v w c d) :
    Exchange F u w (a * c) (b * d) := by
  intro D
  rw [mul_right_comm, h D, mul_right_comm, mul_assoc, h' D, mul_assoc]

theorem permute (u : Fin n → K) (σ : Equiv.Perm (Fin n)) :
    Exchange F u (u ∘ σ) ((Equiv.Perm.sign σ : ℤ) : K) 1 := by
  intro D
  rw [one_mul]
  exact (Matrix.det_permute' σ (jacobian D u)).symm

theorem of_update {x y : K}
    (h : Exchange F (Function.update u i x) (Function.update u i y) a b)
    (hu : u i = x) (hv : v i = y) (he : ∀ j, j ≠ i → u j = v j) :
    Exchange F u v a b := by
  rwa [Function.update_eq_iff.mpr ⟨hv.symm, he⟩, ← hu, Function.update_eq_self] at h

theorem det_eq (h : Exchange F u v a b) (hb : b ≠ 0) :
    (jacobian D v).det = a / b * (jacobian D u).det := by
  rw [← mul_div_right_comm, eq_div_iff hb, mul_comm, h D]

theorem det_ne_zero (h : Exchange F u v a b) (ha : a ≠ 0)
    (hu : (jacobian D u).det ≠ 0) : (jacobian D v).det ≠ 0 :=
  right_ne_zero_of_mul (show b * (jacobian D v).det ≠ 0 by rw [← h D]; exact mul_ne_zero ha hu)

theorem basis [CharZero F] (h : Exchange F u v a b) (ha : a ≠ 0)
    (hu : IsTranscendenceBasis F u) : IsTranscendenceBasis F v := by
  obtain ⟨d, hd⟩ := exists_dual hu
  exact basis_of_det hu (h.det_ne_zero d ha (by rw [hd, Matrix.det_one]; exact one_ne_zero))

/-- Consecutive exchanges telescope with the exact product of their signed
partials, including when the initial or terminal determinant vanishes. -/
theorem sweep {m : ℕ} (u : Fin (m + 1) → Fin n → K) (a b : Fin m → K)
    (h : ∀ t, Exchange F (u t.castSucc) (u t.succ) (a t) (b t)) :
    Exchange F (u 0) (u (Fin.last m)) (∏ t, a t) (∏ t, b t) := by
  induction m with
  | zero => simpa using (refl (F := F) (u 0) 1)
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact (h 0).trans (ih (fun t => u t.succ) (fun t => a t.succ) (fun t => b t.succ)
      (fun t => h t.succ))

end Exchange

/-- Signed maximal minors of an n by n+1 matrix are proportional to any
kernel vector in the cross-multiplied sense. No rank assumption is needed. -/
theorem deleted_minors (M : Matrix (Fin n) (Fin (n+1)) K) (r : Fin (n+1) → K)
    (hr : M.mulVec r = 0) (p q : Fin (n+1)) :
    (-1 : K) ^ p.val * r q * (M.submatrix id p.succAbove).det =
      (-1 : K) ^ q.val * r p * (M.submatrix id q.succAbove).det := by
  let A : Matrix (Fin (n+1)) (Fin (n+1)) K :=
    Matrix.of (Fin.cons (fun j => if j = p then 1 else 0) (fun j => M j))
  have hA (a : Fin (n+1)) : A.submatrix Fin.succ a.succAbove = M.submatrix id a.succAbove := by
    ext i j
    simp [A]
  have hd : A.det = (-1 : K) ^ p.val * (M.submatrix id p.succAbove).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single p]
    · simp [hA, show A 0 p = 1 by simp [A]]
    · intro j _ hj
      simp [A, hj]
    · simp
  have hv : A.mulVec r = fun i => if i = 0 then r p else 0 := by
    funext i
    cases i using Fin.cases with
    | zero => simp [A, Matrix.mulVec, dotProduct]
    | succ i =>
      simp only [Fin.succ_ne_zero, ↓reduceIte]
      have he : A i.succ = M i := by funext j; simp [A]
      exact (congrArg (fun s => dotProduct s r) he).trans (congrFun hr i)
  have hC : A.cramer (A.mulVec r) q = A.det * r q := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [Matrix.cramer_apply, hd, hv, Matrix.det_succ_column _ q, Finset.sum_eq_single 0] at hC
  · have hdel : (A.updateCol q (fun i => if i = 0 then r p else 0)).submatrix Fin.succ
        q.succAbove = M.submatrix id q.succAbove := by
      rw [← hA]
      ext i j
      simp [q.succAbove_ne j]
    simp only [Fin.succAbove_zero, hdel, Matrix.updateCol_self, ↓reduceIte,
      Fin.val_zero, zero_add] at hC
    rw [mul_right_comm, hC]
  · intro j _ hj
    simp [hj]
  · simp

section Relations

variable [Algebra k F] [Algebra k K] [IsScalarTower k F K]

/-- For the original order on the list of n+1 coordinates, deleting p or
q changes the sign by the parity of their index difference. -/
theorem exchange_delete (P : MvPolynomial (Fin (n+1)) k) (x : Fin (n+1) → K)
    (h : aeval x P = 0) (p q : Fin (n+1)) :
    Exchange F (x ∘ p.succAbove) (x ∘ q.succAbove)
      ((-1 : K) ^ p.val * aeval x (pderiv q P))
      ((-1 : K) ^ q.val * aeval x (pderiv p P)) := by
  intro d
  let M : Matrix (Fin n) (Fin (n+1)) K := Matrix.of fun i j => d i (x j)
  let r := fun j => aeval x (pderiv j P)
  have hr : M.mulVec r = 0 := by
    funext j
    have he := deriv_aeval ((d j).restrictScalars k) x P
    rw [h, map_zero] at he
    simpa only [M, r, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
      Derivation.restrictScalars_apply, mul_comm] using he.symm
  exact deleted_minors M r hr p q

variable [CharZero F]

/-- Any two entries of a tuple satisfying a polynomial equation can be
exchanged when the other entries are algebraic over the unchanged list.
In particular the tuple may have length n + 1. The level value itself
may be algebraic over the retained coordinates. -/
theorem exchange_of_relation {ι : Type} [Fintype ι] (P : MvPolynomial ι k)
    (x : ι → K) {p q : ι} (hpq : p ≠ q) (h : Fixed F u i (aeval x P))
    (hx : ∀ j, j ≠ p → j ≠ q → Fixed F u i (x j)) :
    Exchange F (Function.update u i (x p)) (Function.update u i (x q))
      (aeval x (pderiv p P)) (-aeval x (pderiv q P)) := by
  classical
  intro d
  let A := cofactor d u i
  let f := fun j => aeval x (pderiv j P) * A (x j)
  have hs : ∑ j ∈ ({p,q} : Finset ι), f j = ∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact mul_eq_zero_of_right _ ((hx _ hj.1 hj.2).zero d)
  have ha : ∑ j, f j = 0 :=
    (deriv_aeval (A.restrictScalars k) x P).symm.trans (h.zero d)
  rw [ha, Finset.sum_insert (by simpa), Finset.sum_singleton] at hs
  rw [← cofactor_apply, ← cofactor_apply, neg_mul]
  exact eq_neg_of_add_eq_zero_left hs

variable {H : MvPolynomial (Fin 2) k} {x y z w : K}

abbrev dx (H : MvPolynomial (Fin 2) k) (x y : K) := aeval ![x,y] (pderiv 0 H)
abbrev dy (H : MvPolynomial (Fin 2) k) (x y : K) := aeval ![x,y] (pderiv 1 H)

omit [CharZero F] in
/-- The four-term relation at a gate. This also applies when the two
coordinates not exchanged satisfy a cancellation instead of being fixed. -/
theorem gate_cofactor (u : Fin n → K) (i : Fin n)
    (h : aeval ![x,y] H = aeval ![z,w] H) :
    dx H x y * cofactor D u i x + dy H x y * cofactor D u i y =
      dx H z w * cofactor D u i z + dy H z w * cofactor D u i w := by
  have he := congrArg ((cofactor D u i).restrictScalars k) h
  rw [deriv_aeval, deriv_aeval, Fin.sum_univ_two, Fin.sum_univ_two] at he
  exact he

theorem exchange_xz (h : aeval ![x,y] H = aeval ![z,w] H)
    (hy : Fixed F u i y) (hw : Fixed F u i w) :
    Exchange F (Function.update u i x) (Function.update u i z) (dx H x y) (dx H z w) := by
  intro d
  have e := gate_cofactor d u i h
  rw [hy.zero d, hw.zero d, mul_zero, mul_zero, add_zero, add_zero] at e
  rwa [← cofactor_apply, ← cofactor_apply]

theorem exchange_yw (h : aeval ![x,y] H = aeval ![z,w] H)
    (hx : Fixed F u i x) (hz : Fixed F u i z) :
    Exchange F (Function.update u i y) (Function.update u i w) (dy H x y) (dy H z w) := by
  intro d
  have e := gate_cofactor d u i h
  rw [hx.zero d, hz.zero d, mul_zero, mul_zero, zero_add, zero_add] at e
  rwa [← cofactor_apply, ← cofactor_apply]

theorem exchange_xw (h : aeval ![x,y] H = aeval ![z,w] H)
    (hy : Fixed F u i y) (hz : Fixed F u i z) :
    Exchange F (Function.update u i x) (Function.update u i w) (dx H x y) (dy H z w) := by
  intro d
  have e := gate_cofactor d u i h
  rw [hy.zero d, hz.zero d, mul_zero, mul_zero, add_zero, zero_add] at e
  rwa [← cofactor_apply, ← cofactor_apply]

theorem exchange_yz (h : aeval ![x,y] H = aeval ![z,w] H)
    (hx : Fixed F u i x) (hw : Fixed F u i w) :
    Exchange F (Function.update u i y) (Function.update u i z) (dy H x y) (dx H z w) := by
  intro d
  have e := gate_cofactor d u i h
  rw [hx.zero d, hw.zero d, mul_zero, mul_zero, zero_add, add_zero] at e
  rwa [← cofactor_apply, ← cofactor_apply]

theorem exchange_xy (h : aeval ![x,y] H = aeval ![z,w] H)
    (hz : Fixed F u i z) (hw : Fixed F u i w) :
    Exchange F (Function.update u i x) (Function.update u i y) (dx H x y) (-dy H x y) := by
  intro d
  have e := gate_cofactor d u i h
  rw [hz.zero d, hw.zero d, mul_zero, mul_zero, zero_add] at e
  rw [← cofactor_apply, ← cofactor_apply, neg_mul]
  exact eq_neg_of_add_eq_zero_left e

theorem exchange_zw (h : aeval ![x,y] H = aeval ![z,w] H)
    (hx : Fixed F u i x) (hy : Fixed F u i y) :
    Exchange F (Function.update u i z) (Function.update u i w) (dx H z w) (-dy H z w) :=
  exchange_xy h.symm hx hy

end Relations

end ER.SweepFrame
