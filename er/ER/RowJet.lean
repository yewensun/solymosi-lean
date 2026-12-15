import ER.SeparatedDegree

/-!
# Truncated local quotients on a row collision

In the quotient at (a,b), write x and y for the two centered coordinates.
The exact multiplicity e of a in P-c gives x^e U(x) = y V(y), where U is a
unit since x is nilpotent. Descending on the powers of y then shows that
the eN monomials x^i y^j with i < e and j < N span. No separability or
characteristic hypothesis is required.
-/

namespace ER.RowJet

open Polynomial ER.Separated

variable {K : Type} [Field K] {P Q : K[X]} {a b c : K} {e M N : ℕ}

/-- The equation of the collision and the two truncation relations. -/
noncomputable def jetIdeal (P Q : K[X]) (a b : K) (M N : ℕ) : Ideal (Biv K) :=
  Ideal.span {xp P - yp Q, (MvPolynomial.X 0 - MvPolynomial.C a)^M,
    (MvPolynomial.X 1 - MvPolynomial.C b)^N}

section Span

variable {R : Type*} [CommRing R] [Algebra K R]
  (f : Biv K →ₐ[K] R) {x y : R}

/-- The centered monomials span in every quotient satisfying these two
relations, even if the quotient has further relations. -/
theorem span_centered (hs : Function.Surjective f)
    (hx : f (MvPolynomial.X 0) = x + algebraMap K R a)
    (hy : f (MvPolynomial.X 1) = y + algebraMap K R b)
    (hd : y ∣ x ^ e) (hn : y ^ N = 0) :
    Submodule.span K (Set.range (fun ij : Fin e × Fin N =>
      x ^ ij.1.val * y ^ ij.2.val)) = ⊤ := by
  let S := Submodule.span K (Set.range (fun ij : Fin e × Fin N =>
    x ^ ij.1.val * y ^ ij.2.val))
  obtain ⟨z,hz⟩ := hd
  have step (j : ℕ) (hj : j < N) (ih : ∀ r : R, r * y^(j+1) ∈ S) :
      ∀ r : R, r * y^j ∈ S := by
    have mon (i : ℕ) : x^i * y^j ∈ S := by
      by_cases hi : i < e
      · exact Submodule.subset_span ⟨(⟨i,hi⟩,⟨j,hj⟩),rfl⟩
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi)
      rw [pow_add, hz]
      convert ih (z*x^k) using 1
      ring
    have aux (p : Biv K) : ∀ i : ℕ, f p * x^i * y^j ∈ S := by
      induction p using MvPolynomial.induction_on with
      | C d =>
        intro i
        rw [MvPolynomial.C_eq_algebraMap, f.commutes, mul_assoc, ← Algebra.smul_def]
        exact S.smul_mem d (mon i)
      | add p q hp hq =>
        intro i
        rw [map_add, add_mul, add_mul]
        exact S.add_mem (hp i) (hq i)
      | mul_X p n hp =>
        intro i
        rw [map_mul]
        fin_cases n
        · change f p * f (MvPolynomial.X 0) * x^i * y^j ∈ S
          rw [hx]
          convert S.add_mem (hp (i+1)) (S.smul_mem a (hp i)) using 1
          rw [Algebra.smul_def]
          ring
        · change f p * f (MvPolynomial.X 1) * x^i * y^j ∈ S
          rw [hy]
          convert S.add_mem (ih (f p*x^i)) (S.smul_mem b (hp i)) using 1
          rw [Algebra.smul_def]
          ring
    intro r
    obtain ⟨p,rfl⟩ := hs r
    simpa only [pow_zero,mul_one] using aux p 0
  have hzero : ∀ r : R, r * y^0 ∈ S :=
    Nat.decreasingInduction' (P := fun j => ∀ r : R, r * y^j ∈ S)
      (fun j hj _ => step j hj) (Nat.zero_le N) (by simp [hn])
  exact Submodule.eq_top_iff'.mpr fun r => by simpa only [pow_zero,mul_one] using hzero r

/-- The factor left after removing the full multiplicity is invertible
in every nilpotent truncation of the first coordinate. -/
theorem y_dvd_x_pow (hp : P - C c ≠ 0) (hb : Q.eval b = c)
    (he : (P - C c).rootMultiplicity a = e)
    (hf : f (xp P) = f (yp Q))
    (hx : f (MvPolynomial.X 0 - MvPolynomial.C a)^M = 0) :
    f (MvPolynomial.X 1 - MvPolynomial.C b) ∣ f (MvPolynomial.X 0 - MvPolynomial.C a)^e := by
  obtain ⟨U,hU,hcop⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hp a
  rw [he] at hU
  have hunit : IsUnit (f (xp U)) := by
    have hc : IsCoprime ((X - C a)^M) U :=
      ((irreducible_X_sub_C a).coprime_iff_not_dvd.mpr hcop).pow_left
    have hu : IsCoprime (f (xp ((X - C a)^M))) (f (xp U)) :=
      hc.map (f.comp xp).toRingHom
    rw [map_pow,map_sub,xp_X,xp_C,map_pow,hx] at hu
    exact hu.symm.isUnit_of_dvd (dvd_zero _)
  have hd : (X - C b) ∣ Q - C c := dvd_iff_isRoot.mpr (by
    rw [IsRoot.def, eval_sub, eval_C, hb, sub_self])
  have hh := map_dvd f (map_dvd yp hd)
  simp only [map_sub, yp_X, yp_C, ← hf] at hh
  apply hunit.dvd_mul_right.mp
  have heq := congrArg (fun p => f (xp p)) hU
  simp only [map_sub, map_pow, map_mul, xp_C, xp_X] at heq
  simp only [map_sub, ← heq]
  exact hh

end Span

/-- The bound holds for any ideal containing the collision equation and
the two coordinate truncations. -/
theorem quotient_bound {I : Ideal (Biv K)}
    (hp : P - C c ≠ 0) (hb : Q.eval b = c)
    (he : (P - C c).rootMultiplicity a = e)
    (hf : xp P - yp Q ∈ I)
    (hx : (MvPolynomial.X 0 - MvPolynomial.C a)^M ∈ I)
    (hy : (MvPolynomial.X 1 - MvPolynomial.C b)^N ∈ I) :
    Module.Finite K (Biv K ⧸ I) ∧ Module.finrank K (Biv K ⧸ I) ≤ e*N := by
  let f := Ideal.Quotient.mkₐ K I
  let x := f (MvPolynomial.X 0 - MvPolynomial.C a)
  let y := f (MvPolynomial.X 1 - MvPolynomial.C b)
  have hxn : x^M = 0 := by
    unfold x
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hyn : y^N = 0 := by
    unfold y
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have hd : y ∣ x^e := y_dvd_x_pow f hp hb he (Ideal.Quotient.eq.mpr hf) hxn
  have hx' : f (MvPolynomial.X 0) = x + algebraMap K (Biv K ⧸ I) a := by
    unfold x
    rw [map_sub, MvPolynomial.C_eq_algebraMap, f.commutes, sub_add_cancel]
  have hy' : f (MvPolynomial.X 1) = y + algebraMap K (Biv K ⧸ I) b := by
    unfold y
    rw [map_sub, MvPolynomial.C_eq_algebraMap, f.commutes, sub_add_cancel]
  have hs := span_centered f (Ideal.Quotient.mkₐ_surjective K I) hx' hy' hd hyn
  refine ⟨⟨Submodule.fg_def.mpr ⟨_, Set.finite_range _, hs⟩⟩, ?_⟩
  simpa using finrank_le_of_span_eq_top hs

/-- At a point of the collision the length of the jet quotient is at
most the first root multiplicity times the second truncation order. -/
theorem finrank_le (ha : P.eval a = c) (hb : Q.eval b = c)
    (he : (P - C c).rootMultiplicity a = e) (hepos : 0 < e) (M N : ℕ) :
    Module.Finite K (Biv K ⧸ jetIdeal P Q a b M N) ∧
      Module.finrank K (Biv K ⧸ jetIdeal P Q a b M N) ≤ e*N := by
  subst c
  have hp : P - C (P.eval a) ≠ 0 := by
    intro h
    rw [h, rootMultiplicity_zero] at he
    exact hepos.ne he
  refine quotient_bound (M := M) hp hb he ?_ ?_ ?_
  all_goals apply Ideal.subset_span; simp

end ER.RowJet
