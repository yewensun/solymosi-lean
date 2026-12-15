import ER.RowJet
import ER.SeparatedDeficit

/-!
# Interpolation on a row collision

Use all monomials in a rectangle whose first side is strictly below the
degree of the row equation in X. The other side grows with the tensor
power. The local quotient length bound counts the linear conditions.
-/

namespace ER.RowJet

open Polynomial Finset ER.Separated

variable {K : Type} [Field K] {P Q : K[X]} {d n m : ℕ}

private noncomputable def exponent (t : Fin d × Fin n) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![t.1.val, t.2.val]

private theorem exponent_injective : Function.Injective (exponent (d := d) (n := n)) := by
  intro x y h
  have hh := Finsupp.equivFunOnFinite.symm.injective h
  exact Prod.ext (Fin.ext (congrFun hh 0)) (Fin.ext (congrFun hh 1))

private noncomputable def rectangle (K : Type) [Field K] (d n : ℕ) :
    (Fin d × Fin n → K) →ₗ[K] Biv K :=
  ∑ i, (MvPolynomial.monomial (exponent i)).comp (LinearMap.proj i)

private theorem rectangle_apply (c : Fin d × Fin n → K) :
    rectangle K d n c = ∑ i, MvPolynomial.monomial (exponent i) (c i) := by
  simp only [rectangle, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

private theorem rectangle_coeff (c : Fin d × Fin n → K) (i : Fin d × Fin n) :
    (rectangle K d n c).coeff (exponent i) = c i := by
  simp only [rectangle_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    exponent_injective.eq_iff, Finset.sum_ite_eq', mem_univ, ↓reduceIte]

private theorem rectangle_mem {c : Fin d × Fin n → K} {s : Fin 2 →₀ ℕ}
    (hs : s ∈ (rectangle K d n c).support) : s 0 < d ∧ s 1 < n := by
  obtain ⟨t,rfl⟩ : ∃ t : Fin d × Fin n, exponent t = s := by
    by_contra! he
    apply MvPolynomial.mem_support_iff.mp hs
    rw [rectangle_apply, MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [MvPolynomial.coeff_monomial, ite_eq_right (he i)]
  exact ⟨t.1.isLt,t.2.isLt⟩

private theorem rectangle_degrees (hd : 0 < d) (c : Fin d × Fin n → K) :
    (rectangle K d n c).degreeOf 0 < d ∧ (rectangle K d n c).totalDegree + 1 ≤ n + d := by
  constructor
  · rw [MvPolynomial.degreeOf_eq_sup]
    apply lt_of_le_of_lt _ (show d-1 < d by omega)
    exact Finset.sup_le fun s hs => Nat.le_sub_one_of_lt (rectangle_mem hs).1
  · suffices (rectangle K d n c).totalDegree ≤ n+d-1 by omega
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro s hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    obtain ⟨h₀,h₁⟩ := rectangle_mem hs
    omega

/-- Simultaneous homogeneous interpolation in any finite family of
finite-dimensional quotients, with no independence assumptions on the jets. -/
theorem interpolate_ideals {ι : Type} [Fintype ι]
    (J : ι → Ideal (Biv K)) (B : ι → ℕ)
    (hJ : ∀ i, Module.Finite K (Biv K ⧸ J i) ∧ Module.finrank K (Biv K ⧸ J i) ≤ B i)
    (hd : 0 < d) (hlt : ∑ i, B i < d*n) :
    ∃ R : Biv K, R ≠ 0 ∧ R.degreeOf 0 < d ∧ R.totalDegree + 1 ≤ n+d ∧ ∀ i, R ∈ J i := by
  classical
  let Ψ : Biv K →ₗ[K] ((i : ι) → Biv K ⧸ J i) :=
    LinearMap.pi fun i => (Ideal.Quotient.mkₐ K (J i)).toLinearMap
  have : ∀ i, Module.Finite K (Biv K ⧸ J i) := fun i => (hJ i).1
  have hni : ¬ Function.Injective (Ψ.comp (rectangle K d n)) := by
    intro hi
    have hdim := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Module.finrank_pi_fintype] at hdim
    exact Nat.not_le_of_lt hlt (hdim.trans (sum_le_sum fun i _ => (hJ i).2))
  obtain ⟨c,c',he,hne⟩ := Function.not_injective_iff.mp hni
  obtain ⟨h₀,h₁⟩ := rectangle_degrees hd (c - c')
  refine ⟨rectangle K d n (c - c'), ?_, h₀, h₁, ?_⟩
  · intro hz
    apply sub_ne_zero.mpr hne
    funext i
    rw [← rectangle_coeff (c - c') i, hz, AddMonoidAlgebra.coeff_zero]
    rfl
  · have hz : Ψ (rectangle K d n (c - c')) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]
      exact he
    intro i
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hz i)

/-- A multiple of d! larger than d² absorbs the loss from the boundary
of the rectangle. -/
private theorem count_rect {s : ℕ} (h : s + 2*d < d*(d-1))
    (hm : d*d < m) : m*s < d*(m*(d-3)-d) := by
  have hd : 3 ≤ d := by
    by_contra! hsmall
    interval_cases d <;> norm_num at h
  have h' : s + 1 ≤ d*(d-3) := by
    rw [show d-1 = (d-3)+2 by omega, Nat.mul_add, Nat.mul_comm d 2] at h
    omega
  have hmul := Nat.mul_le_mul_left m h'
  rw [Nat.mul_add, Nat.mul_one, mul_left_comm m d] at hmul
  rw [Nat.mul_sub d, Nat.lt_sub_iff_add_lt]
  omega

private abbrev Pair (P Q : K[X]) := Σ a : ↥(criticalPoints P), ↥(fiber Q (P.eval a.val))

private noncomputable def localCost (P Q : K[X]) (a b : K) : ℕ :=
  deficit ((P - C (P.eval a)).rootMultiplicity a) ((Q - C (P.eval a)).rootMultiplicity b)

private theorem sum_localCost (P Q : K[X]) (m : ℕ) :
    (∑ t : Pair P Q, m * localCost P Q t.1.val t.2.val) = m * collisionSum P Q deficit := by
  rw [Fintype.sum_sigma]
  conv_rhs => rw [collisionSum, Finset.mul_sum, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rw [Finset.mul_sum, ← Finset.sum_coe_sort]
  rfl

/-- Simultaneous interpolation with a prescribed sufficiently large power. -/
theorem interpolate_at (hp : P.natDegree ≠ 0) (hd : P.natDegree = d) (hq : Q.natDegree = d)
    (h : collisionSum P Q deficit + 2*d < d*(d-1)) (hm : d*d < m) :
    ∃ R : Biv K, R ≠ 0 ∧ R.degreeOf 0 < d ∧ R.totalDegree + 1 ≤ m*(d-3) ∧
      ∀ a ∈ criticalPoints P, ∀ b ∈ fiber Q (P.eval a),
        let e := (P - C (P.eval a)).rootMultiplicity a
        let f := (Q - C (P.eval a)).rootMultiplicity b
        R ∈ jetIdeal P Q a b (m * deficit e f) (m * deficit e f / e) := by
  have hd' : 0 < d := Nat.pos_of_ne_zero (hd ▸ hp)
  have hq' : Q.natDegree ≠ 0 := hq.trans_ne hd'.ne'
  let B : Pair P Q → ℕ := fun t => m * localCost P Q t.1.val t.2.val
  let J : Pair P Q → Ideal (Biv K) := fun t =>
    jetIdeal P Q t.1.val t.2.val (B t)
      (B t / (P - C (P.eval t.1.val)).rootMultiplicity t.1.val)
  have hb (t : Pair P Q) :
      Module.Finite K (Biv K ⧸ J t) ∧ Module.finrank K (Biv K ⧸ J t) ≤ B t := by
    let a := t.1.val
    let e := (P - C (P.eval a)).rootMultiplicity a
    have he : 0 < e := (rootMultiplicity_pos (sub_C_nonzero hp (P.eval a))).mpr
      (by rw [IsRoot.def, eval_sub, eval_C, sub_self])
    have hf := finrank_le (P := P) (a := a) rfl ((mem_fiber hq').mp t.2.property)
      (e := e) rfl he (B t) (B t / e)
    exact ⟨hf.1, hf.2.trans (Nat.mul_div_le _ _)⟩
  have hlt : ∑ t, B t < d*(m*(d-3)-d) := by
    unfold B
    rw [sum_localCost]
    exact count_rect h hm
  obtain ⟨R,hR,h₀,h₁,hmem⟩ := interpolate_ideals J B hb hd' hlt
  have hn : d ≤ m*(d-3) := by
    by_contra! hsmall
    rw [Nat.sub_eq_zero_of_le hsmall.le, mul_zero] at hlt
    exact Nat.not_lt_zero _ hlt
  rw [Nat.sub_add_cancel hn] at h₁
  exact ⟨R,hR,h₀,h₁,fun a ha b hb => hmem ⟨⟨a,ha⟩,⟨b,hb⟩⟩⟩

/-- The power can simultaneously be made divisible by all positive
ramification indices at most d. -/
theorem interpolate (hp : P.natDegree ≠ 0) (hd : P.natDegree = d) (hq : Q.natDegree = d)
    (h : collisionSum P Q deficit + 2*d < d*(d-1)) :
    ∃ (m : ℕ) (R : Biv K), 0 < m ∧ R ≠ 0 ∧ R.degreeOf 0 < d ∧
      R.totalDegree + 1 ≤ m*(d-3) ∧ d.factorial ∣ m ∧
      ∀ a ∈ criticalPoints P, ∀ b ∈ fiber Q (P.eval a),
        let e := (P - C (P.eval a)).rootMultiplicity a
        let f := (Q - C (P.eval a)).rootMultiplicity b
        R ∈ jetIdeal P Q a b (m * deficit e f) (m * deficit e f / e) := by
  let m := d.factorial * (d*d+1)
  have hm : d*d < m := (Nat.lt_succ_self _).trans_le
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  obtain ⟨R,hR,h₀,h₁,hmem⟩ := interpolate_at hp hd hq h hm
  exact ⟨m,R,Nat.zero_lt_of_lt hm,hR,h₀,h₁,dvd_mul_right _ _,hmem⟩

end ER.RowJet
