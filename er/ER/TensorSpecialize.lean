import Mathlib

/-!
# Testing geometric integrality over one algebraically closed field

A putative pair of nonzero zero divisors descends to a finitely generated
coefficient subalgebra. Two coordinates in a vector space basis witness
nonvanishing. A closed point avoiding their product preserves both
witnesses when we specialize to the algebraically closed field.
-/

namespace ER.TensorSpecialize

open scoped TensorProduct

variable {k E K A B : Type*} [Field k] [Field E] [Algebra k E]
  [Field K] [Algebra k K] [IsAlgClosed K]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- A prescribed nonzero coefficient survives at some closed point. -/
theorem exists_specialization (k K : Type*) [Field k] [Field K] [Algebra k K]
    [IsAlgClosed K] {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {c : A} (hc : c ≠ 0) :
    ∃ f : A →ₐ[k] K, f c ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have he : ∃ m : Ideal A, m.IsMaximal ∧ c ∉ m := by
    by_contra! h
    have hm : c ∈ (⊥ : Ideal A).jacobson :=
      Ideal.mem_sInf.mpr fun m hm => h m hm.2
    rw [← Ideal.radical_eq_jacobson, Ideal.isPrime_bot.radical, Ideal.mem_bot] at hm
    exact hc hm
  obtain ⟨m, hm, hcm⟩ := he
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let f : (A ⧸ m) →ₐ[k] K := IsAlgClosed.lift
  refine ⟨f.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  rw [AlgHom.comp_apply, ne_eq, map_eq_zero_iff f f.injective, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  exact hcm

/-- Coordinates in the chosen basis of E commute with change of coefficients. -/
theorem repr_map {ι : Type*} (b : Module.Basis ι k E) (f : A →ₐ[k] B)
    (x : A ⊗[k] E) (i : ι) :
    (b.baseChange B).repr ((Algebra.TensorProduct.map f (AlgHom.id k E)) x) i =
      f ((b.baseChange A).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul a e => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

theorem map_injective (E : Type*) [Field E] [Algebra k E]
    {f : A →ₐ[k] B} (hf : Function.Injective f) :
    Function.Injective (Algebra.TensorProduct.map f (AlgHom.id k E)) := by
  intro x y h
  let b := Module.Free.chooseBasis k E
  apply (b.baseChange A).ext_elem
  intro i
  apply hf
  rw [← repr_map, ← repr_map, h]

theorem finiteType_noZeroDivisors [IsDomain A] [Algebra.FiniteType k A]
    (h : IsDomain (K ⊗[k] E)) : NoZeroDivisors (A ⊗[k] E) := by
  classical
  let b := Module.Free.chooseBasis k E
  have coord {x : A ⊗[k] E} (hx : x ≠ 0) : ∃ i, (b.baseChange A).repr x i ≠ 0 := by
    by_contra! hn
    apply hx
    apply (b.baseChange A).ext_elem
    intro i
    simp [hn]
  constructor
  intro x y hxy
  by_contra! hn
  obtain ⟨i, hi⟩ := coord hn.1
  obtain ⟨j, hj⟩ := coord hn.2
  obtain ⟨f, hf⟩ := exists_specialization k K (mul_ne_zero hi hj)
  let F := Algebra.TensorProduct.map f (AlgHom.id k E)
  have hprod : F x * F y = 0 := by rw [← map_mul, hxy, map_zero]
  apply hf
  rw [map_mul, ← repr_map b f x i, ← repr_map b f y j]
  rcases mul_eq_zero.mp hprod with hx | hy
  · rw [show Algebra.TensorProduct.map f (AlgHom.id k E) x = 0 from hx]
    simp
  · rw [show Algebra.TensorProduct.map f (AlgHom.id k E) y = 0 from hy]
    simp

variable {L : Type*} [Field L] [Algebra k L]

/-- Two tensors can be written over the same finite type subalgebra. -/
theorem descend_pair (x y : L ⊗[k] E) :
    ∃ A : Subalgebra k L, Algebra.FiniteType k A ∧
      ∃ x' y' : A ⊗[k] E,
        Algebra.TensorProduct.map A.val (AlgHom.id k E) x' = x ∧
        Algebra.TensorProduct.map A.val (AlgHom.id k E) y' = y := by
  obtain ⟨m, a, u, hx⟩ := TensorProduct.exists_sum_tmul_eq x
  obtain ⟨n, b, v, hy⟩ := TensorProduct.exists_sum_tmul_eq y
  let s := Set.range a ∪ Set.range b
  let A := Algebra.adjoin k s
  have ha (i : Fin m) : a i ∈ A := Algebra.subset_adjoin (Or.inl (Set.mem_range_self i))
  have hb (i : Fin n) : b i ∈ A := Algebra.subset_adjoin (Or.inr (Set.mem_range_self i))
  refine ⟨A, (Subalgebra.fg_iff_finiteType A).mp (Subalgebra.fg_def.mpr
    ⟨s, (Set.finite_range _).union (Set.finite_range _), rfl⟩),
    ∑ i, (⟨a i, ha i⟩ : A) ⊗ₜ[k] u i, ∑ i, (⟨b i, hb i⟩ : A) ⊗ₜ[k] v i, ?_, ?_⟩
  · rw [hx, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  · rw [hy, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.TensorProduct.map_tmul]
    rfl

theorem isDomain_left (L : Type*) [Field L] [Algebra k L] (h : IsDomain (K ⊗[k] E)) :
    IsDomain (L ⊗[k] E) := by
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩, ?_⟩
  · intro x y hxy
    obtain ⟨A, hA, x', y', rfl, rfl⟩ := descend_pair x y
    have : NoZeroDivisors (A ⊗[k] E) := finiteType_noZeroDivisors h
    have he : x' * y' = 0 := by
      apply map_injective E (f := A.val) Subtype.val_injective
      rw [map_mul, hxy, map_zero]
    rcases mul_eq_zero.mp he with hx | hy
    · exact Or.inl (by rw [hx, map_zero])
    · exact Or.inr (by rw [hy, map_zero])
  · exact Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain k L E
      (algebraMap k L).injective (algebraMap k E).injective

/-- Testing against any one algebraically closed extension suffices. -/
theorem isDomain_of_isAlgClosed (L : Type*) [Field L] [Algebra k L]
    (h : IsDomain (E ⊗[k] K)) : IsDomain (E ⊗[k] L) := by
  have hK : IsDomain (K ⊗[k] E) :=
    Function.Injective.isDomain (Algebra.TensorProduct.comm k K E)
      (Algebra.TensorProduct.comm k K E).injective
  have := isDomain_left L hK
  exact Function.Injective.isDomain (Algebra.TensorProduct.comm k E L)
    (Algebra.TensorProduct.comm k E L).injective

theorem isDomain (L : Type*) [Field L] [Algebra k L]
    (h : IsDomain (E ⊗[k] AlgebraicClosure k)) : IsDomain (E ⊗[k] L) :=
  isDomain_of_isAlgClosed L h

end ER.TensorSpecialize
