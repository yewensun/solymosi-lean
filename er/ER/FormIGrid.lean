import ER.RectSpecialization
import ER.RectGeneric
import ER.RectBinomial
import ER.FormIModel
import ER.SlotPullback
import ER.GeometryBranches

/-!
# Square grids for the first family

The internal minor on the special fiber is retained at a point with
independent pins and independent free projection. After specialization
in the flipped coordinates, we restore the polynomial substitution on
the original second coordinate.
-/
namespace ER
open Separated MvPolynomial

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
variable {F : Biv k}

theorem AffineFamily.grid (restrict : RestrictGT) (desc : DescendGT) (spec : SpecialGT)
    {P : MvPolynomial (Fin 2) (Polynomial k)} (h : AffineFamily (flipOver F) P)
    (hn : ¬ SpecialOver F) (hi : IndecompOver F)
    (hs : ¬ SpecialOver (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) P))
    {n : ℕ} [NeZero n] (hn' : 2 ≤ n)
    (hbdy : (Rect.program n).BoundaryGT (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) P)) :
    FixedGrid F (2*n) (n^2) := by
  obtain ⟨S,_,_,w,he,hb,hp,gen,f,hd⟩ := Rect.generic_grid hs hn'
  refine ⟨n-1,n-1,Rect.width_eq n,Rect.program n,true,?_⟩
  exact Rect.boundary_of_affine_limit restrict desc spec h hi.flip
    (not_special_degreeOf_ne_zero (not_special_oriented hn true) 1)
    w he hb hp gen hbdy f hd

theorem Separated.FormI.grid (strict : StrictAbsoluteGT)
    (restrict : RestrictGT) (desc : DescendGT) (spec : SpecialGT)
    {d : ℕ} (h : FormI F d) (hd : d ≠ 0)
    (hn : ¬ SpecialOver F) (hi : IndecompOver F)
    (n : ℕ) (hn' : 3 ≤ n) : FixedGrid F (2*n) (n^2) := by
  obtain ⟨e,γ,A,U,Q,V,he,_,hA,hU,hQ,hF⟩ := h
  let G := C γ + xp A * (xp U * X 1 + xp V) ^ e
  have eq : F = aeval ![xp Polynomial.X,yp Q] G :=
    hF.trans (slot_subst_formI γ A U Q V e)
  have ns : ¬ SpecialOver G := fun hs => hn (eq.symm ▸ hs.slot_subst Polynomial.X Q)
  have ind : IndecompOver G := hi.of_slot_subst eq
  obtain ⟨P,B,s,c,⟨fam⟩,model,special⟩ :=
    FormILimit.exists_model ns ind hA hU he (γ := γ) (V := V) rfl
  let : NeZero n := ⟨by omega⟩
  have hg := fam.grid restrict desc spec ns ind special (n := n)
    (by omega) (model.boundaryGT strict n)
  exact hg.pullback restrict (by simp) (hQ ▸ hd : Q.natDegree ≠ 0) eq

theorem Separated.FormI.geometry (strict : StrictAbsoluteGT)
    (restrict : RestrictGT) (desc : DescendGT) (spec : SpecialGT)
    {d : ℕ} (h : FormI F d) (hd : d ≠ 0) (hn : ¬ SpecialOver F) (hi : IndecompOver F) :
    FixedGeometry F :=
  .inr (.inr (.inl (h.grid strict restrict desc spec hd hn hi)))

end ER
