import ER.NF.Statement

/-!
# Polynomial slices over the complex numbers

Every row outside a bounded exceptional set is nonconstant. For a polynomial
of degree d this bounds the size of each fiber of that row by d, on any
finite input set regardless of the number field containing it.
-/

namespace ER.NF

/-- Restriction to a parametrized line preserves the total degree bound. -/
private theorem along_line (F : Poly) (u v : Polynomial ℂ)
    (hu : u.natDegree ≤ 1) (hv : v.natDegree ≤ 1) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ F.totalDegree ∧
      ∀ t : ℂ, q.eval t = MvPolynomial.eval ![u.eval t, v.eval t] F := by
  refine ⟨MvPolynomial.aeval ![u,v] F, ?_, ?_⟩
  · have hd : ∀ i : Fin 2, (![u,v] i).natDegree ≤ 1 := by
      intro i
      fin_cases i
      · exact hu
      · exact hv
    simpa only [mul_one] using MvPolynomial.aeval_natDegree_le F le_rfl ![u,v] hd
  · intro t
    induction F using MvPolynomial.induction_on with
    | C a => simp [Polynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => fin_cases i <;> simp [hp]

private theorem columns (F : Poly) (y : ℂ) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ F.totalDegree ∧
      ∀ x : ℂ, q.eval x = MvPolynomial.eval ![x,y] F := by
  simpa using along_line F Polynomial.X (Polynomial.C y) (by simp) (by simp)

private theorem rows (F : Poly) (x : ℂ) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ F.totalDegree ∧
      ∀ y : ℂ, q.eval y = MvPolynomial.eval ![x,y] F := by
  simpa using along_line F (Polynomial.C x) Polynomial.X (by simp) (by simp)

private theorem distinct_roots (q : Polynomial ℂ) (hq : q ≠ 0) :
    ∃ E : Finset ℂ, E.card ≤ q.natDegree ∧ ∀ x : ℂ, q.eval x = 0 → x ∈ E := by
  refine ⟨q.roots.toFinset, q.roots.toFinset_card_le.trans q.card_roots', ?_⟩
  exact fun _ hx => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hx)

/-- If some row separates two arguments, the difference of those two columns
is a nonzero polynomial. Its roots contain every constant row. -/
private theorem slice_bound (d : ℕ) (g : ℂ → ℂ → ℂ)
    (col : ∀ y : ℂ, ∃ q : Polynomial ℂ, q.natDegree ≤ d ∧ ∀ x : ℂ, q.eval x = g x y)
    (row : ∀ x : ℂ, ∃ q : Polynomial ℂ, q.natDegree ≤ d ∧ ∀ y : ℂ, q.eval y = g x y)
    (h : ¬ ∀ x y : ℂ, g x y = g x 0) :
    ∃ E : Finset ℂ, E.card ≤ d ∧ ∀ x : ℂ, x ∉ E → ∀ (B : Finset ℂ) (z : ℂ),
      (B.filter fun y : ℂ => g x y = z).card ≤ d := by
  push Not at h
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨u, hu, eu⟩ := col b
  obtain ⟨v, hv, ev⟩ := col 0
  have huv : u - v ≠ 0 := by
    intro he
    apply hab
    rw [← eu, ← ev, sub_eq_zero.mp he]
  obtain ⟨E, hE, hm⟩ := distinct_roots (u - v) huv
  refine ⟨E, hE.trans ((Polynomial.natDegree_sub_le u v).trans (max_le hu hv)), ?_⟩
  intro x hx B z
  obtain ⟨w, hw, ew⟩ := row x
  have hn : w - Polynomial.C z ≠ 0 := by
    intro he
    apply hx
    apply hm
    rw [Polynomial.eval_sub, eu, ev, ← ew, ← ew, sub_eq_zero.mp he]
    simp
  obtain ⟨S, hS, hs⟩ := distinct_roots (w - Polynomial.C z) hn
  have hd : (w - Polynomial.C z).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hw (by simp))
  refine (Finset.card_le_card ?_).trans (hS.trans hd)
  intro y hy
  apply hs
  rw [Polynomial.eval_sub, Polynomial.eval_C, ew]
  exact sub_eq_zero.mpr (Finset.mem_filter.mp hy).2

theorem table_slice_bound (F : Poly) (hf : ¬ Special F) :
    ∃ E : Finset ℂ, E.card ≤ F.totalDegree ∧ ∀ x : ℂ, x ∉ E →
      ∀ (B : Finset ℂ) (z : ℂ), (B.filter fun y => table F x y = z).card ≤ F.totalDegree := by
  refine slice_bound F.totalDegree (fun x y => MvPolynomial.eval ![x,y] F)
    (columns F) (rows F) ?_
  intro h
  obtain ⟨u, _, eu⟩ := columns F 0
  apply hf
  left
  refine ⟨Polynomial.X, u, 0, ?_⟩
  intro x y
  simpa [eu] using h x y

theorem table_slice_bound_transpose (F : Poly) (hf : ¬ Special F) :
    ∃ E : Finset ℂ, E.card ≤ F.totalDegree ∧ ∀ y : ℂ, y ∉ E →
      ∀ (A : Finset ℂ) (z : ℂ), (A.filter fun x => table F x y = z).card ≤ F.totalDegree := by
  refine slice_bound F.totalDegree (fun y x => MvPolynomial.eval ![x,y] F)
    (rows F) (columns F) ?_
  intro h
  obtain ⟨v, _, ev⟩ := rows F 0
  apply hf
  left
  refine ⟨Polynomial.X, 0, v, ?_⟩
  intro x y
  simpa [ev] using h y x

end ER.NF
