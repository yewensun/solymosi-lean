import ER.BoundaryGT
import ER.MovingRowGT

/-!
# The geometric alternatives for one polynomial over an algebraically closed field
No uniformity, choices of ultrafilters, degree bounds or arithmetic conclusions
occur in the field-theoretic alternatives below.
-/
namespace ER
open Program MvPolynomial

variable {k : Type} [Field k] {H : MvPolynomial (Fin 2) k}

noncomputable def orientedOver (t : Bool) (H : MvPolynomial (Fin 2) k) :=
  if t then flipOver H else H

def FixedGrid (H : MvPolynomial (Fin 2) k) (p m : ℕ) : Prop :=
  ∃ (a b : ℕ) (_ : width a b = p) (g : Program a b m) (t : Bool),
    g.BoundaryGT (orientedOver t H)

def FixedGeometry (H : MvPolynomial (Fin 2) k) : Prop :=
  (∃ t : Bool, RowGT (orientedOver t H)) ∨
  (∃ t : Bool, PlaneLevelGT (orientedOver t H)) ∨
  (∀ n : ℕ, 3 ≤ n → FixedGrid H (2*n) (n^2)) ∨
  (∀ n : ℕ, 3 ≤ n → FixedGrid H (altP n) (altM n))

theorem orientedOver_model {d : ℕ} {G : ℕ → Poly}
    (hg : GenericFamily d G) (t : Bool) :
    orientedOver t (geometricModel hg false) = geometricModel hg t := by
  cases t <;> rfl

theorem FixedGrid.moving {d p m : ℕ} {F : ℕ → Poly}
    (lim : LimitGT) (restrict : RestrictGT) (hg : GenericFamily d F)
    (hd : ∀ i, (complexify (F i)).totalDegree ≤ d)
    (h : FixedGrid (geometricModel hg false) p m) : MovingGrid d F p m := by
  obtain ⟨a,b,hw,g,t,hg'⟩ := h
  rw [orientedOver_model] at hg'
  exact movingGrid_of_pinned lim hg hd hw g t (pinned_of_boundary restrict g hg')

theorem movingInput_of_fixed (lim : LimitGT) (restrict : RestrictGT) (tower : TowerGT)
    (fixed : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      (H : MvPolynomial (Fin 2) K), ¬ SpecialOver H → IndecompOver H → FixedGeometry H) :
    MovingInput := by
  intro d F hg hf
  have hd := fun n => (hf n).1
  obtain ⟨-,hn,hi⟩ := geometricModel_generic hg false hf
  rcases fixed _ _ hn hi with ⟨t,row⟩ | ⟨t,level⟩ | rect | alt
  · rw [orientedOver_model] at row
    exact .inl (movingRows_of_rowGT lim hg hf t row)
  · rw [orientedOver_model] at level
    have hH := not_special_degreeOf_ne_zero (geometricModel_generic hg t hf).2.1 1
    right; left
    intro n hn
    let g : Program (n-1) (n-1) (n^2) := ⟨fun _ => 0, fun _ => 0⟩
    exact movingGrid_of_pinned lim hg hd (show width (n-1) (n-1) = 2*n by unfold width; omega)
      g t (g.pinned_of_level restrict tower (level.generic restrict) hH)
  · exact .inr (.inl (fun n hn => (rect n hn).moving lim restrict hg hd))
  · exact .inr (.inr (fun n hn => (alt n hn).moving lim restrict hg hd))

end ER
