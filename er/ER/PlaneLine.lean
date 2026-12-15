import Mathlib

/-!
# Restriction to an affine line

A line through a point off the denominator locus and a point with a
different polynomial value preserves a nonconstant parameter.
-/

namespace ER

open MvPolynomial

theorem plane_line {k E : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field E]
    [Algebra k E] {x : Fin 2 → E} {H B : MvPolynomial (Fin 2) k}
    (hu : Transcendental k (aeval x H)) (hb : B ≠ 0) :
    ∃ y : Fin 2 → RatFunc k, aeval y B ≠ 0 ∧ Transcendental k (aeval y H) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 2 → k, eval a B ≠ 0 := by
    by_contra! h
    exact hb (MvPolynomial.funext fun a => by rw [h, map_zero])
  obtain ⟨b, hdiff⟩ : ∃ b : Fin 2 → k, eval b H ≠ eval a H := by
    by_contra! h
    have he : H = C (eval a H) := MvPolynomial.funext fun b => by rw [eval_C, h b]
    apply hu
    rw [he, aeval_C]
    exact isAlgebraic_algebraMap _
  let L : Fin 2 → Polynomial k :=
    fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i - a i)
  have ha' (P : MvPolynomial (Fin 2) k) :
      Polynomial.aeval (0 : k) (aeval L P) = eval a P := by
    rw [comp_aeval_apply, aeval_eq_eval]
    simp [L]
  have hb' (P : MvPolynomial (Fin 2) k) :
      Polynomial.aeval (1 : k) (aeval L P) = eval b P := by
    rw [comp_aeval_apply, aeval_eq_eval]
    simp [L]
  let y : Fin 2 → RatFunc k := fun i => Polynomial.aeval RatFunc.X (L i)
  have he (P : MvPolynomial (Fin 2) k) :
      aeval y P = algebraMap (Polynomial k) (RatFunc k) (aeval L P) := by
    rw [← RatFunc.aeval_X_left_eq_algebraMap, comp_aeval_apply]
  refine ⟨y, ?_, RatFunc.transcendental_of_ne_C _ ?_⟩
  · intro h
    rw [he] at h
    have hz := (RatFunc.algebraMap_injective k) (h.trans (map_zero _).symm)
    exact ha (by rw [← ha', hz, map_zero])
  · rintro ⟨c,h⟩
    rw [he, ← RatFunc.algebraMap_C] at h
    have hc := (RatFunc.algebraMap_injective k) h
    apply hdiff
    rw [← hb', ← ha', hc, Polynomial.aeval_C, Polynomial.aeval_C]

end ER
