import ER.NF.Polynomial

/-!
# Reduction to a complex polynomial with no nonlinear outer factor

The loss in image size is controlled by the degree of the composite outer
polynomial. The input sets and their field of definition are unchanged.
-/

namespace ER.NF

open Polynomial

private theorem eval_outer (G : Poly) (P : Polynomial ℂ) (v : Fin 2 → ℂ) :
    MvPolynomial.eval v (aeval G P) = P.eval (MvPolynomial.eval v G) := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | monomial n a _ => simp

private theorem special_outer (G : Poly) (P : Polynomial ℂ) (hG : Special G) :
    Special (aeval G P) := by
  rcases hG with ⟨Q, U, V, h⟩ | ⟨Q, U, V, h⟩
  · exact Or.inl ⟨P.comp Q, U, V, fun x y => by rw [eval_outer, h, eval_comp]⟩
  · exact Or.inr ⟨P.comp Q, U, V, fun x y => by rw [eval_outer, h, eval_comp]⟩

private theorem degree_pos (G : Poly) (hG : ¬ Special G) : 0 < G.totalDegree := by
  by_contra! h
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  apply hG
  left
  refine ⟨C (G.coeff 0), 0, 0, ?_⟩
  intro x y
  rw [eval_C]
  conv_lhs => rw [he, MvPolynomial.eval_C]

private theorem nonzero_of_degree (G : Poly) (hG : 0 < G.totalDegree) : G ≠ 0 := by
  intro h
  simp [h] at hG

/-- In Horner's rule multiplying by the inner polynomial raises the degree,
and adding the constant term cannot cancel the highest homogeneous part. -/
private theorem degree_outer (G : Poly) (hG : 0 < G.totalDegree)
    (P : Polynomial ℂ) (hP : 0 < P.natDegree) :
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

private theorem peel_composition (F : Poly) (hf : ¬ Special F) :
    ∃ (G : Poly) (P : Polynomial ℂ), ¬ Special G ∧ Indecomp G ∧
      0 < P.natDegree ∧ F = aeval G P := by
  by_cases h : Indecomp F
  · exact ⟨F, X, hf, h, by simp, (aeval_X F).symm⟩
  unfold Indecomp ComplexIndecomp at h
  obtain ⟨G, P, hp, he⟩ := not_not.mp h
  have hg : ¬ Special G := fun hG => hf (he.symm ▸ special_outer G P hG)
  have hpos := degree_pos G hg
  have hlt : G.totalDegree < F.totalDegree := by
    rw [he, degree_outer G hpos P (by omega)]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp hpos
  obtain ⟨H, Q, hh, hi, hq, heq⟩ := peel_composition G hg
  refine ⟨H, P.comp Q, hh, hi, ?_, ?_⟩
  · rw [natDegree_comp]
    exact Nat.mul_pos (by omega) hq
  · rw [aeval_comp, ← heq, ← he]
termination_by F.totalDegree

private theorem peel_exact (F : Poly) (hf : ¬ Special F) :
    ∃ (G : Poly) (P : Polynomial ℂ), ¬ Special G ∧ Indecomp G ∧
      G.totalDegree ≤ F.totalDegree ∧ 0 < P.natDegree ∧
      P.natDegree ≤ F.totalDegree ∧ F = aeval G P := by
  obtain ⟨G, P, hg, hi, hp, he⟩ := peel_composition F hf
  have hd : F.totalDegree = G.totalDegree * P.natDegree := by
    rw [he, degree_outer G (degree_pos G hg) P hp]
  refine ⟨G, P, hg, hi, ?_, hp, ?_, he⟩
  · rw [hd]
    exact Nat.le_mul_of_pos_right _ hp
  · rw [hd]
    exact Nat.le_mul_of_pos_left _ (degree_pos G hg)

private theorem poly_image (S : Finset ℂ) (P : Polynomial ℂ) (hp : 0 < P.natDegree) :
    S.card ≤ P.natDegree * (S.image (fun z => P.eval z)).card := by
  apply Finset.card_le_mul_card_image
  intro z _
  have h : P - C z ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, natDegree_C] at hp
    exact (lt_irrefl _ hp)
  have hr : (P - C z).roots.card ≤ P.natDegree :=
    card_roots_sub_C' (natDegree_pos_iff_degree_pos.mp hp)
  refine (Finset.card_le_card ?_).trans ((P - C z).roots.toFinset_card_le.trans hr)
  intro x hx
  rw [Multiset.mem_toFinset, mem_roots h, IsRoot.def, eval_sub, eval_C]
  exact sub_eq_zero.mpr (Finset.mem_filter.mp hx).2

private theorem outer_image (G : Poly) (P : Polynomial ℂ) (hp : 0 < P.natDegree)
    (A B : Finset ℂ) :
    ((A ×ˢ B).image (fun p => table G p.1 p.2)).card ≤
      P.natDegree * ((A ×ˢ B).image (fun p => table (aeval G P) p.1 p.2)).card := by
  have h := poly_image ((A ×ˢ B).image (fun p => table G p.1 p.2)) P hp
  rw [Finset.image_image] at h
  simpa only [Function.comp_def, table, eval_outer] using h

/-- All outer compositions together cost at most the original degree in image size. -/
theorem peel (F : Poly) (hf : ¬ Special F) :
    ∃ G : Poly, ¬ Special G ∧ Indecomp G ∧ G.totalDegree ≤ F.totalDegree ∧
      ∀ A B : Finset ℂ, ((A ×ˢ B).image (fun p => table G p.1 p.2)).card ≤
        F.totalDegree * ((A ×ˢ B).image (fun p => table F p.1 p.2)).card := by
  obtain ⟨G, P, hg, hi, hd, hp, hbound, he⟩ := peel_exact F hf
  refine ⟨G, hg, hi, hd, ?_⟩
  intro A B
  refine (outer_image G P hp A B).trans ?_
  rw [← he]
  exact Nat.mul_le_mul_right _ hbound

end ER.NF
