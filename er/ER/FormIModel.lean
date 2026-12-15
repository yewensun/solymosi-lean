import ER.FormIPrepare
import ER.FormILimit
import ER.BinomialPolynomial

/-!
# Specialization of Form I to the single-binomial model

Starting with a nonspecial indecomposable row in the transformed
coordinates, prepare its center and exhibit an algebraic family with
the required special fiber. No indecomposability of that fiber is used.
-/

namespace ER.FormILimit

open ER.Separated

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable {F : Biv k} {γ : k} {A U V : Polynomial k} {e : ℕ}

theorem exists_model (hs : ¬ SpecialOver F) (hi : IndecompOver F)
    (hA : A ≠ 0) (hU : U ≠ 0) (he : 0 < e)
    (hf : F = MvPolynomial.C γ + xp A * (xp U * MvPolynomial.X 1 + xp V) ^ e) :
    ∃ (P : MvPolynomial (Fin 2) (Polynomial k)) (B s : ℤ) (c : k),
      Nonempty (AffineFamily (flipOver F) P) ∧
      OneRoot.Model (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) P) e B s c ∧
      ¬ SpecialOver (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) P) := by
  obtain ⟨h⟩ := prepare hs hi hA hU he hf
  obtain ⟨P,a,b,d,c,hp,h0,hc,he',hB,hD,hd⟩ := h.degenerate
  refine ⟨P,((a + e*b : ℕ) : ℤ),(d : ℤ) - b,c,hp,?_⟩
  rw [h0]
  exact ⟨initial_model he' hB hD hd hc,initial_nonspecial he' hB hD hd hc⟩

end ER.FormILimit
