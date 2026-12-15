import Solymosi.Models

/-! Conversion between univariate data and the input to the network estimate. -/
namespace Solymosi
open ER.NF

variable {k : Type} [Field k] {d : ℕ}

section
open Polynomial
private theorem nonzero_of_degree (G : MvPolynomial (Fin 2) k) (hG : 0 < G.totalDegree) : G ≠ 0 := by
  intro h
  simp [h] at hG

/-- In Horner's rule multiplying by the inner polynomial raises the degree,
and adding the constant term cannot cancel the highest homogeneous part. -/
private theorem degree_outer (G : MvPolynomial (Fin 2) k) (hG : 0 < G.totalDegree)
    (P : Polynomial k) (hP : 0 < P.natDegree) :
    (aeval G P).totalDegree = G.totalDegree * P.natDegree := by
  have hg := nonzero_of_degree G hG
  refine Polynomial.degree_pos_induction_on
    (P := fun Q => (aeval G Q).totalDegree = G.totalDegree * Q.natDegree)
    P (natDegree_pos_iff_degree_pos.mp hP) ?_ ?_ ?_
  · intro a ha
    rw [map_mul, aeval_C, ← MvPolynomial.C_eq_algebraMap, aeval_X,
      MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.C_ne_zero.mpr ha) hg,
      MvPolynomial.totalDegree_C, natDegree_C_mul_X a ha, zero_add, mul_one]
  · intro Q hQ ih
    have hq := natDegree_pos_iff_degree_pos.mpr hQ
    have hq0 : Q ≠ 0 := by intro e; simp [e] at hq
    have hpos : 0 < (aeval G Q).totalDegree := ih.symm ▸ Nat.mul_pos hG hq
    rw [map_mul, aeval_X,
      MvPolynomial.totalDegree_mul_of_isDomain (nonzero_of_degree _ hpos) hg,
      ih, natDegree_mul_X hq0, Nat.mul_succ]
  · intro Q a hQ ih
    have hpos : 0 < (aeval G Q).totalDegree := by
      rw [ih]
      exact Nat.mul_pos hG (natDegree_pos_iff_degree_pos.mpr hQ)
    rw [map_add, aeval_C, ← MvPolynomial.C_eq_algebraMap, natDegree_add_C,
      MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by
        rw [MvPolynomial.totalDegree_C]; exact hpos), ih]
end

private theorem embedded_bound (i : Fin 2) (P : Polynomial k) (h : 0 < P.natDegree) :
    (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) k) P).totalDegree ≤ P.natDegree := by
  rw [degree_outer _ (by simp) _ h]
  simp

theorem addPoly_degree {u v : Polynomial k} (du : u.natDegree ≤ d) (dv : v.natDegree ≤ d)
    (hu : 0 < u.natDegree) (hv : 0 < v.natDegree) : (addPoly u v).totalDegree ≤ d :=
  (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((embedded_bound _ u hu).trans du) ((embedded_bound _ v hv).trans dv))

theorem mulPoly_degree {u v : Polynomial k} (du : u.natDegree ≤ d) (dv : v.natDegree ≤ d)
    (hu : 0 < u.natDegree) (hv : 0 < v.natDegree) : (mulPoly u v).totalDegree ≤ d + d :=
  (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add ((embedded_bound _ u hu).trans du) ((embedded_bound _ v hv).trans dv))

theorem eval_addPoly (u v : Polynomial k) (x y : k) :
    MvPolynomial.eval ![x,y] (addPoly u v) = u.eval x + v.eval y := by
  simp only [addPoly, ← MvPolynomial.aeval_eq_eval, map_add, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

theorem eval_mulPoly (u v : Polynomial k) (x y : k) :
    MvPolynomial.eval ![x,y] (mulPoly u v) = u.eval x * v.eval y := by
  simp only [mulPoly, ← MvPolynomial.aeval_eq_eval, map_mul, ← Polynomial.aeval_algHom_apply,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

theorem mulPoly_vertical [Infinite k] {u v : Polynomial k}
    (hu : 0 < u.natDegree) (hv : 0 < v.natDegree) :
    (mulPoly u v).degreeOf 1 ≠ 0 := by
  obtain ⟨x,hx⟩ : ∃ x : k, u.eval x ≠ 0 := by
    by_contra! hn
    have he : u = 0 := Polynomial.funext fun x => by simp [hn]
    simp [he] at hu
  intro hz
  have hi : 1 ∉ (mulPoly u v).vars :=
    fun hm => (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hm) hz
  have hc : v = Polynomial.C (v.eval 0) := by
    apply Polynomial.funext
    intro y
    rw [Polynomial.eval_C]
    apply mul_left_cancel₀ hx
    rw [← eval_mulPoly, ← eval_mulPoly]
    apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
    intro j hj _
    fin_cases j
    · simp
    · exact (hi hj).elim
  exact (Nat.ne_of_gt hv) ((congrArg Polynomial.natDegree hc).trans (Polynomial.natDegree_C _))

end Solymosi
