import ER.SeparatedReduction

/-!
# Scalar action on two fixed critical values

Over the algebraic closure of K(X), conjugating the scalar in an extracted
row permutes its fixed critical values by a common scaling. A nontrivial
action on a pair of distinct values has to swap them. In particular
the two values sum to zero, and a swap is impossible if only one of
the two fibers contains two critical points.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
  {F : Biv K} {x a b v w : L}

theorem fixes_constant (σ : L ≃ₐ[RatFunc K] L) (v : K) :
    σ (algebraMap K L v) = algebraMap K L v := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) L, σ.commutes]

theorem fixes_row (σ : L ≃ₐ[RatFunc K] L)
    (hX : x = algebraMap (RatFunc K) L RatFunc.X) (F : Biv K) :
    (specializeY F x).map σ.toRingEquiv.toRingHom = specializeY F x := by
  let ρ := σ.toRingEquiv.toRingHom
  have h : ρ.comp (aeval x : K[X] →ₐ[K] L).toRingHom = (aeval x).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      change σ (aeval x (C c)) = aeval x (C c)
      rw [aeval_C,fixes_constant]
    · change σ (aeval x X) = aeval x X
      rw [aeval_X,hX,σ.commutes]
  rw [specializeY,Polynomial.map_map,h]

theorem Extraction.conjugate_point (e : Extraction F x)
    (σ : L ≃ₐ[RatFunc K] L) (hX : x = algebraMap (RatFunc K) L RatFunc.X)
    (hda : e.H.derivative.eval a = 0) (ha : e.H.eval a = v)
    (hv : v ∈ Set.range (algebraMap K L)) :
    e.H.derivative.eval (σ a) = 0 ∧ σ e.a * e.H.eval (σ a) = e.a * v ∧
      e.H.eval (σ a) ^ e.k = v ^ e.k := by
  obtain ⟨z,rfl⟩ := hv
  let ρ := σ.toRingEquiv.toRingHom
  have hne : ρ e.a ≠ 0 := (map_ne_zero_iff ρ ρ.injective).mpr e.scalar_ne
  have hm : C (ρ e.a) * e.H = C e.a * e.H.map ρ := by
    rw [e.inner,Polynomial.map_mul,map_C,fixes_row σ hX]
    ring
  have hv' : ρ (algebraMap K L z) = algebraMap K L z := fixes_constant σ z
  have he : ρ e.a * e.H.eval (ρ a) = e.a * algebraMap K L z := by
    have he := congrArg (eval (ρ a)) hm
    rwa [eval_mul,eval_mul,eval_C,eval_C,eval_map_apply,ha,hv'] at he
  refine ⟨?_,he,?_⟩
  · have hh := congrArg derivative hm
    rw [derivative_C_mul,derivative_C_mul,derivative_map] at hh
    have hl := congrArg (eval (ρ a)) hh
    rw [eval_mul,eval_mul,eval_C,eval_C,eval_map_apply,hda,map_zero,mul_zero] at hl
    exact (mul_eq_zero.mp hl).resolve_left hne
  · have hv := congrArg (eval (ρ a)) (fixes_row σ hX F)
    change eval (ρ a) (Polynomial.map ρ _) = _ at hv
    rw [eval_map_apply] at hv
    have h := congrArg (eval a) e.outer
    rw [eval_sub,eval_C,eval_pow,ha] at h
    have h' := congrArg ρ h
    have hc : ρ (algebraMap K L e.c) = algebraMap K L e.c := fixes_constant σ e.c
    rw [map_sub,hv,hc,map_pow,hv'] at h'
    have h'' := congrArg (eval (ρ a)) e.outer
    rw [eval_sub,eval_C,eval_pow] at h''
    exact h''.symm.trans h'

omit [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L] in
theorem pair_scale {r s u t : L} (hr : r ≠ 0)
    (hne : v ≠ w) (hu : u = v ∨ u = w) (ht : t = v ∨ t = w)
    (he : s * u = r * v) (he' : s * t = r * w) :
    s = r ∨ (s = -r ∧ v+w = 0 ∧ u = w ∧ t = v) := by
  have hsub : v - w ≠ 0 := sub_ne_zero.mpr hne
  have hneq : u ≠ t := fun h => hne (mul_left_cancel₀ hr (he.symm.trans (by rw [h,he'])))
  rcases hu with rfl|rfl <;> rcases ht with h|h
  · exact (hneq h.symm).elim
  · left
    rw [h] at he'
    apply mul_right_cancel₀ hsub
    linear_combination he - he'
  · right
    rw [h] at he'
    have hsr : s = -r := by
      apply mul_right_cancel₀ hsub
      linear_combination he' - he
    refine ⟨hsr,?_,rfl,h⟩
    rw [hsr] at he
    apply mul_left_cancel₀ hr
    linear_combination -he
  · exact (hneq h.symm).elim

end ER.Separated

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [CharZero L] [Algebra K L]
  [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
  {F : Biv K} {x a b : L} {v w : K}

theorem Extraction.conjugate_pair (e : Extraction F x)
    (σ : L ≃ₐ[RatFunc K] L) (hX : x = algebraMap (RatFunc K) L RatFunc.X)
    (hne : v ≠ w)
    (hs : ∀ z ∈ fixedValues e.H (Set.range (algebraMap K L)),
      z = algebraMap K L v ∨ z = algebraMap K L w)
    (hda : e.H.derivative.eval a = 0) (ha : e.H.eval a = algebraMap K L v)
    (hdb : e.H.derivative.eval b = 0) (hb : e.H.eval b = algebraMap K L w) :
    σ e.a = e.a ∨ (σ e.a = -e.a ∧ v+w = 0 ∧
      e.H.eval (σ a) = algebraMap K L w ∧ e.H.eval (σ b) = algebraMap K L v) := by
  obtain ⟨h₁,h₂,h₃⟩ := e.conjugate_point σ hX hda ha ⟨v,rfl⟩
  obtain ⟨h₄,h₅,h₆⟩ := e.conjugate_point σ hX hdb hb ⟨w,rfl⟩
  have aux {z : L} {u : K} (hd : e.H.derivative.eval z = 0)
      (h : e.H.eval z ^ e.k = (algebraMap K L u)^e.k) :
      e.H.eval z ∈ fixedValues e.H (Set.range (algebraMap K L)) := by
    refine mem_fixedValues.mpr ⟨⟨z,(mem_criticalPoints e.nonconstant).mpr hd,rfl⟩,?_⟩
    apply algebraic_iff_constant.mp
    apply IsAlgebraic.of_pow e.positive
    rw [h, ← map_pow]
    exact isAlgebraic_algebraMap _
  have hw := (algebraMap K L).injective.ne hne
  rcases pair_scale e.scalar_ne hw (hs _ (aux h₁ h₃)) (hs _ (aux h₄ h₆)) h₂ h₅ with
    h | ⟨h,hvw,h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h,(algebraMap K L).injective (by rw [map_add,hvw,map_zero]),h'⟩

end ER.Separated
