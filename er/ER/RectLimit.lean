import ER.RectGeneric
import ER.RectSpecialization

/-!
# Transfer from a nonspecial limiting polynomial

The internal minor and independent boundary needed for specialization
can both be obtained on the limiting grid itself.
-/

namespace ER.Rect

open Program UniformBombieriLang.BirationalTypes

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ} [NeZero n]

theorem boundary_of_nonspecial_limit (restrict : RestrictGT) (desc : DescendGT)
    (spec : SpecialGT) (hn : 2 ≤ n)
    {W : MvPolynomial (Fin 2) k} {P : MvPolynomial (Fin 2) (Polynomial k)}
    (F : AffineFamily W P) (hH : IndecompOver W) (hd : W.degreeOf 1 ≠ 0)
    (hs : ¬ SpecialOver (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) P))
    (hlim : (program n).BoundaryGT (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) P)) :
    (program n).BoundaryGT W := by
  obtain ⟨E,fE,aE,w,he,hb,hp,gen,f,hdet⟩ := generic_grid hs hn
  exact boundary_of_affine_limit restrict desc spec F hH hd w he hb hp gen hlim f hdet

end ER.Rect
