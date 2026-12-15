import ER.PlaneLine
import ER.PlanePull

/-!
# Lüroth for an algebraic extension generated on a rational plane

A specialization to a line need not act on the full rational function
field. We choose a line that avoids the denominator of the extra generator
and keeps the base polynomial transcendental. All of k(u) then restricts,
as does k(u)[v]. Algebraicity makes this last ring a field. The resulting
embedding into k(T) reduces the problem to the one-variable theorem.
-/

namespace ER

open IntermediateField MvPolynomial

namespace PlaneLuroth

variable {k E L σ : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L]
variable {x : σ → E} {y : σ → L} {a b : E} {a' b' : L}

/-- A common fraction representing the given element and its restriction.
The denominator must stay nonzero on the target. -/
private def Restricts (k : Type) [Field k] [Algebra k E] [Algebra k L]
    (x : σ → E) (y : σ → L) (a : E) (a' : L) : Prop :=
  ∃ A B : MvPolynomial σ k, a * aeval x B = aeval x A ∧
    a' * aeval y B = aeval y A ∧ aeval y B ≠ 0

private theorem Restricts.unique (hx : AlgebraicIndependent k x)
    (ha : Restricts k x y a a') (hb : Restricts k x y a b') : a' = b' := by
  obtain ⟨A,B,hA,hA',hB⟩ := ha
  obtain ⟨C,D,hC,hC',hD⟩ := hb
  have he : A * D = C * B := by
    apply algebraicIndependent_iff_injective_aeval.mp hx
    rw [map_mul, map_mul, ← hA, ← hC]
    ring
  apply mul_right_cancel₀ (mul_ne_zero hB hD)
  calc
    _ = aeval y (A * D) := by rw [map_mul, ← hA', mul_assoc]
    _ = aeval y (C * B) := by rw [he]
    _ = _ := by rw [map_mul, ← hC']; ring

private theorem restricts_const (x : σ → E) (y : σ → L) (c : k) :
    Restricts k x y (algebraMap k E c) (algebraMap k L c) :=
  ⟨C c, 1, by simp, by simp, by simp⟩

private theorem Restricts.add
    (ha : Restricts k x y a a') (hb : Restricts k x y b b') :
    Restricts k x y (a+b) (a'+b') := by
  obtain ⟨A,B,hA,hA',hB⟩ := ha
  obtain ⟨C,D,hC,hC',hD⟩ := hb
  refine ⟨A*D+C*B,B*D,?_,?_,?_⟩
  · simp only [map_mul, map_add, ← hA, ← hC]
    ring
  · simp only [map_mul, map_add, ← hA', ← hC']
    ring
  · rw [map_mul]; exact mul_ne_zero hB hD

private theorem Restricts.mul
    (ha : Restricts k x y a a') (hb : Restricts k x y b b') :
    Restricts k x y (a*b) (a'*b') := by
  obtain ⟨A,B,hA,hA',hB⟩ := ha
  obtain ⟨C,D,hC,hC',hD⟩ := hb
  refine ⟨A*C,B*D,?_,?_,?_⟩
  · simp only [map_mul, ← hA, ← hC]
    ring
  · simp only [map_mul, ← hA', ← hC']
    ring
  · rw [map_mul]; exact mul_ne_zero hB hD

variable {H : MvPolynomial σ k} {v : E}

/-- All rational functions in the base generator restrict on the same line. -/
private theorem restricts_base (hu : Transcendental k (aeval x H))
    (hy : Transcendental k (aeval y H)) (ha : a ∈ adjoin k {aeval x H}) :
    ∃ a', Restricts k x y a a' := by
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff k a).mp ha
  by_cases hq : q = 0
  · subst q
    refine ⟨0,?_⟩
    simpa using restricts_const x y (0 : k)
  have hxq := (map_ne_zero_iff _ (transcendental_iff_injective.mp hu)).mpr hq
  have hyq := (map_ne_zero_iff _ (transcendental_iff_injective.mp hy)).mpr hq
  refine ⟨Polynomial.aeval (aeval y H) p / Polynomial.aeval (aeval y H) q,
    Polynomial.aeval H p, Polynomial.aeval H q, ?_, ?_, ?_⟩
  · rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
      div_mul_cancel₀ _ hxq]
  · rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
      div_mul_cancel₀ _ hyq]
  · rw [← Polynomial.aeval_algHom_apply]
    exact hyq

/-- No additional denominators are needed to pass from the base field to
an algebraic simple extension. -/
private theorem restricts_pair (hu : Transcendental k (aeval x H))
    (hy : Transcendental k (aeval y H)) (hv : IsAlgebraic (adjoin k {aeval x H}) v)
    (hr : ∃ v', Restricts k x y v v') (ha : a ∈ adjoin k {aeval x H,v}) :
    ∃ a', Restricts k x y a a' := by
  rw [← Set.singleton_union, ← adjoin_adjoin_left] at ha
  change a ∈ (adjoin (adjoin k {aeval x H}) {v}).toSubalgebra at ha
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hv] at ha
  induction ha using Algebra.adjoin_induction with
  | mem t ht =>
      rw [Set.mem_singleton_iff] at ht
      exact ht.symm ▸ hr
  | algebraMap c => exact restricts_base hu hy c.property
  | add _ _ _ _ ha hb =>
      obtain ⟨a',ha⟩ := ha
      obtain ⟨b',hb⟩ := hb
      exact ⟨_,ha.add hb⟩
  | mul _ _ _ _ ha hb =>
      obtain ⟨a',ha⟩ := ha
      obtain ⟨b',hb⟩ := hb
      exact ⟨_,ha.mul hb⟩

private noncomputable def restrictHom (F : IntermediateField k E)
    (hx : AlgebraicIndependent k x) (hr : ∀ a : F, ∃ a', Restricts k x y a a') :
    F →ₐ[k] L where
  toFun a := (hr a).choose
  map_one' := (hr 1).choose_spec.unique hx (by simpa using restricts_const x y (1 : k))
  map_zero' := (hr 0).choose_spec.unique hx (by simpa using restricts_const x y (0 : k))
  map_add' a b := (hr (a+b)).choose_spec.unique hx ((hr a).choose_spec.add (hr b).choose_spec)
  map_mul' a b := (hr (a*b)).choose_spec.unique hx ((hr a).choose_spec.mul (hr b).choose_spec)
  commutes' c := (hr (algebraMap k F c)).choose_spec.unique hx (restricts_const x y c)

/-- Specialization on the two-generator field is an embedding whenever
the new base value is transcendental and the second generator restricts. -/
theorem specialize_pair (hx : AlgebraicIndependent k x)
    (hu : Transcendental k (aeval x H)) (hy : Transcendental k (aeval y H))
    (hv : IsAlgebraic (adjoin k {aeval x H}) v)
    {A B : MvPolynomial σ k} (hrep : v * aeval x B = aeval x A)
    (hB : aeval y B ≠ 0) :
    Nonempty ((adjoin k {aeval x H,v}) →ₐ[k] L) := by
  have hr : ∃ v', Restricts k x y v v' :=
    ⟨aeval y A / aeval y B, A, B, hrep, div_mul_cancel₀ _ hB, hB⟩
  exact ⟨restrictHom _ hx (fun a => restricts_pair hu hy hv hr a.property)⟩

end PlaneLuroth

/-- A simple algebraic extension of a transcendental polynomial generator
inside a rational plane is itself rational. -/
theorem plane_luroth {k E : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field E] [Algebra k E] {x : Fin 2 → E}
    (hx : AlgebraicIndependent k x) (hgen : adjoin k (Set.range x) = ⊤)
    {H : MvPolynomial (Fin 2) k} (hu : Transcendental k (aeval x H))
    {v : E} (hv : IsAlgebraic (adjoin k {aeval x H}) v) :
    ∃ t : E, adjoin k {aeval x H,v} = adjoin k {t} := by
  obtain ⟨A,B,hr⟩ : ∃ A B : MvPolynomial (Fin 2) k, B ≠ 0 ∧ v * aeval x B = aeval x A := by
    have hm : v ∈ adjoin k (Set.range x) := by rw [hgen]; exact mem_top
    obtain ⟨A,B,he⟩ := (mem_adjoin_range_iff k x v).mp hm
    by_cases hb : B = 0
    · exact ⟨0,1,one_ne_zero,by simp [he,hb]⟩
    have hn := (map_ne_zero_iff _ (algebraicIndependent_iff_injective_aeval.mp hx)).mpr hb
    exact ⟨A,B,hb,(eq_div_iff hn).mp he⟩
  obtain ⟨y,hB,hy⟩ := plane_line hu hr.1
  obtain ⟨f⟩ := PlaneLuroth.specialize_pair hx hu hy hv hr.2 hB
  exact plane_pull _ f

end ER
