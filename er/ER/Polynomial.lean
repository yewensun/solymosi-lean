import Mathlib

namespace ER

abbrev Poly := MvPolynomial (Fin 2) ℝ

noncomputable def table (F : Poly) (x y : ℤ) : ℝ :=
  MvPolynomial.eval ![(x : ℝ), (y : ℝ)] F

def Special (F : Poly) : Prop :=
  (∃ P U V : Polynomial ℝ, ∀ x y : ℝ,
    MvPolynomial.eval ![x,y] F = P.eval (U.eval x + V.eval y)) ∨
  (∃ P U V : Polynomial ℝ, ∀ x y : ℝ,
    MvPolynomial.eval ![x,y] F = P.eval (U.eval x * V.eval y))

/-- Restriction to a parametrized line preserves the total degree bound. -/
private theorem along_line (F : Poly) (u v : Polynomial ℝ)
    (hu : u.natDegree ≤ 1) (hv : v.natDegree ≤ 1) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ F.totalDegree ∧
      ∀ t : ℝ, q.eval t = MvPolynomial.eval ![u.eval t, v.eval t] F := by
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

private theorem columns (F : Poly) (y : ℝ) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ F.totalDegree ∧
      ∀ x : ℝ, q.eval x = MvPolynomial.eval ![x,y] F := by
  simpa using along_line F Polynomial.X (Polynomial.C y) (by simp) (by simp)

private theorem rows (F : Poly) (x : ℝ) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ F.totalDegree ∧
      ∀ y : ℝ, q.eval y = MvPolynomial.eval ![x,y] F := by
  simpa using along_line F (Polynomial.C x) Polynomial.X (by simp) (by simp)

/-- Pull the roots back through the integer embedding without counting multiplicities. -/
private theorem integer_roots (q : Polynomial ℝ) (hq : q ≠ 0) :
    ∃ E : Finset ℤ, E.card ≤ q.natDegree ∧
      ∀ x : ℤ, q.eval (x : ℝ) = 0 → x ∈ E := by
  let S := q.roots.toFinset
  have hinj : Function.Injective (fun x : ℤ => (x : ℝ)) := Int.cast_injective
  refine ⟨S.preimage (fun x : ℤ => (x : ℝ)) hinj.injOn, ?_, ?_⟩
  · refine le_trans ?_ (q.roots.toFinset_card_le.trans q.card_roots')
    apply Finset.card_le_card_of_injOn (fun x : ℤ => (x : ℝ)) _ hinj.injOn
    intro x hx
    exact Finset.mem_preimage.mp hx
  · intro x hx
    apply Finset.mem_preimage.mpr
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hx)

/-- If some row separates two arguments, the difference of those two columns
is a nonzero polynomial. Its roots contain every constant row. -/
private theorem slice_bound (d : ℕ) (g : ℝ → ℝ → ℝ)
    (col : ∀ y : ℝ, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ x : ℝ, q.eval x = g x y)
    (row : ∀ x : ℝ, ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ y : ℝ, q.eval y = g x y)
    (h : ¬ ∀ x y : ℝ, g x y = g x 0) :
    ∃ E : Finset ℤ, E.card ≤ d ∧ ∀ x : ℤ, x ∉ E → ∀ (B : Finset ℤ) (z : ℝ),
      (B.filter fun y : ℤ => g (x : ℝ) (y : ℝ) = z).card ≤ d := by
  push Not at h
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨u, hu, eu⟩ := col b
  obtain ⟨v, hv, ev⟩ := col 0
  have huv : u - v ≠ 0 := by
    intro he
    apply hab
    rw [← eu, ← ev, sub_eq_zero.mp he]
  obtain ⟨E, hE, hm⟩ := integer_roots (u - v) huv
  refine ⟨E, hE.trans ((Polynomial.natDegree_sub_le u v).trans (max_le hu hv)), ?_⟩
  intro x hx B z
  obtain ⟨w, hw, ew⟩ := row (x : ℝ)
  have hn : w - Polynomial.C z ≠ 0 := by
    intro he
    apply hx
    apply hm
    rw [Polynomial.eval_sub, eu, ev, ← ew, ← ew, sub_eq_zero.mp he]
    simp
  obtain ⟨S, hS, hs⟩ := integer_roots (w - Polynomial.C z) hn
  have hd : (w - Polynomial.C z).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hw (by simp))
  refine (Finset.card_le_card ?_).trans (hS.trans hd)
  intro y hy
  apply hs
  rw [Polynomial.eval_sub, Polynomial.eval_C, ew]
  exact sub_eq_zero.mpr (Finset.mem_filter.mp hy).2

theorem table_slice_bound (F : Poly) (hf : ¬ Special F) :
    ∃ E : Finset ℤ, E.card ≤ F.totalDegree ∧ ∀ x : ℤ, x ∉ E →
      ∀ (B : Finset ℤ) (z : ℝ), (B.filter fun y => table F x y = z).card ≤ F.totalDegree := by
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
    ∃ E : Finset ℤ, E.card ≤ F.totalDegree ∧ ∀ y : ℤ, y ∉ E →
      ∀ (A : Finset ℤ) (z : ℝ), (A.filter fun x => table F x y = z).card ≤ F.totalDegree := by
  refine slice_bound F.totalDegree (fun y x => MvPolynomial.eval ![x,y] F)
    (rows F) (columns F) ?_
  intro h
  obtain ⟨v, _, ev⟩ := rows F 0
  apply hf
  left
  refine ⟨Polynomial.X, 0, v, ?_⟩
  intro x y
  simpa [ev] using h y x

end ER
