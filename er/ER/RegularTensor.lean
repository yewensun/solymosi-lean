import Mathlib

/-!
# Algebraic base change of a relatively algebraically closed field extension

A monic factor of a polynomial from k has coefficients integral over k.
Relative algebraic closedness therefore makes the minimal polynomial of
an algebraic element unchanged over E. In characteristic zero, every tensor
is a polynomial over E in one element coming from the second factor, since
only finitely many coefficients from that factor occur.
-/

namespace ER.RegularTensor

open Polynomial
open scoped TensorProduct IntermediateField

variable {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L]

/-- A monic divisor over E of a monic polynomial over k descends to k. -/
theorem monic_factor (h : ∀ a : E, IsAlgebraic k a → a ∈ Set.range (algebraMap k E))
    {p : k[X]} {q : E[X]} (hp : p.Monic) (hq : q.Monic)
    (hd : q ∣ p.map (algebraMap k E)) :
    ∃ f : k[X], f.map (algebraMap k E) = q := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  exact fun i => h _ (isIntegral_coeff_of_dvd p q hp hq hd i).isAlgebraic

/-- Minimal polynomials of algebraic elements stay unchanged after extending
the coefficients from k to E. -/
theorem minpoly_map (h : ∀ a : E, IsAlgebraic k a → a ∈ Set.range (algebraMap k E))
    {Ω : Type*} [Field Ω] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω]
    {a : Ω} (ha : IsIntegral k a) :
    (minpoly k a).map (algebraMap k E) = minpoly E a := by
  have hp := minpoly.monic ha
  have hq : (minpoly E a).Monic := minpoly.monic ha.tower_top
  have hd : minpoly E a ∣ (minpoly k a).map (algebraMap k E) :=
    minpoly.dvd E a (by rw [aeval_map_algebraMap, minpoly.aeval])
  obtain ⟨f, hf⟩ := monic_factor h hp hq hd
  have he : aeval a f = 0 := by rw [← aeval_map_algebraMap E, hf, minpoly.aeval]
  have ht := Polynomial.map_dvd (algebraMap k E) (minpoly.dvd k a he)
  rw [hf] at ht
  exact eq_of_monic_of_dvd_of_natDegree_le hq (hp.map _) hd (natDegree_le_of_dvd ht hq.ne_zero)

variable [CharZero k] [Algebra.IsAlgebraic k L]

/-- Finitely many algebraic elements belong to a common simple algebra. -/
theorem exists_generator (k : Type*) [Field k] [CharZero k] [Algebra k L]
    [Algebra.IsAlgebraic k L] {ι : Type*} [Finite ι] (b : ι → L) :
    ∃ a : L, ∀ i, ∃ p : k[X], aeval a p = b i := by
  let F := IntermediateField.adjoin k (Set.range b)
  have : Finite (Set.range b) := (Set.finite_range b).to_subtype
  have : FiniteDimensional k F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral)
  obtain ⟨a, ha⟩ := Field.exists_primitive_element k F
  refine ⟨a, fun i => ?_⟩
  let v : F := ⟨b i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩
  have hv : v ∈ k⟮a⟯.toSubalgebra := by
    change v ∈ k⟮a⟯
    rw [ha]
    exact IntermediateField.mem_top
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic a), Algebra.adjoin_singleton_eq_range_aeval] at hv
  obtain ⟨p, hp⟩ := hv
  exact ⟨p, (aeval_algHom_apply F.val a p).trans (congrArg F.val hp)⟩

/-- Every individual tensor admits a univariate presentation. -/
theorem exists_aeval (t : E ⊗[k] L) :
    ∃ (a : L) (p : E[X]), aeval (Algebra.TensorProduct.includeRight (R := k) a) p = t := by
  obtain ⟨n, c, b, ht⟩ := TensorProduct.exists_sum_tmul_eq t
  obtain ⟨a, ha⟩ := exists_generator k b
  let ι : L →ₐ[k] E ⊗[k] L := Algebra.TensorProduct.includeRight
  refine ⟨a, ?_⟩
  rw [← AlgHom.mem_range, ht]
  apply Subalgebra.sum_mem
  intro i _
  obtain ⟨p, hp⟩ := ha i
  refine ⟨C (c i) * p.map (algebraMap k E), ?_⟩
  change aeval (ι a) _ = _
  rw [map_mul, aeval_C, aeval_map_algebraMap, aeval_algHom_apply, hp]
  simp [ι, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- Every E-algebra map of the tensor product into a field extension is
injective. A relation after mapping is divisible by the same minimal
polynomial as before mapping. -/
theorem injective (h : ∀ a : E, IsAlgebraic k a → a ∈ Set.range (algebraMap k E))
    {Ω : Type*} [Field Ω] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω]
    (φ : (E ⊗[k] L) →ₐ[E] Ω) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  let ι : L →ₐ[k] E ⊗[k] L := Algebra.TensorProduct.includeRight
  let f : L →ₐ[k] Ω := (φ.restrictScalars k).comp ι
  obtain ⟨a, p, rfl⟩ := exists_aeval t
  have hi : IsIntegral k (f a) := (Algebra.IsAlgebraic.isAlgebraic (R := k) a).isIntegral.map f
  have hd : minpoly E (f a) ∣ p :=
    minpoly.dvd E _ ((aeval_algHom_apply φ (ι a) p).trans ht)
  rw [← minpoly_map h hi, minpoly.algHom_eq f f.injective] at hd
  obtain ⟨q, hq⟩ := hd
  change aeval (ι a) p = 0
  rw [hq, map_mul, aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero, zero_mul]

/-- Algebraic extensions of k preserve the domain property of E. -/
theorem isDomain (L : Type*) [Field L] [Algebra k L] [Algebra.IsAlgebraic k L]
    (h : ∀ a : E, IsAlgebraic k a → a ∈ Set.range (algebraMap k E)) :
    IsDomain (E ⊗[k] L) := by
  let f : L →ₐ[k] AlgebraicClosure E := IsAlgClosed.lift
  let φ : (E ⊗[k] L) →ₐ[E] AlgebraicClosure E :=
    Algebra.TensorProduct.lift (Algebra.ofId E _) f (fun _ _ => Commute.all _ _)
  exact Function.Injective.isDomain φ (injective h φ)

end ER.RegularTensor
