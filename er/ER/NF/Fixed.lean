import ER.FixedGeometry
import ER.NF.MovingRowGT
import ER.NF.MovingGridGT
import ER.NF.Uniform

/-!
# A uniform reduction over number fields

The geometric classification is independent of the degree of the field of
the input sets. The polynomial over the generic coefficient field may be
oriented after that field has been constructed.
-/

namespace ER.NF
open MvPolynomial

theorem orientedOver_model {d : ℕ} {G : ℕ → Poly}
    (hg : GenericFamily d G) (t : Bool) :
    orientedOver t (geometricModel hg false) = geometricModel hg t := by
  cases t <;> rfl

theorem moving_of_grid {d p m : ℕ} {F : ℕ → Poly}
    (lim : LimitGT) (restrict : RestrictGT) (hg : GenericFamily d F)
    (hd : ∀ i, (F i).totalDegree ≤ d)
    (h : FixedGrid (geometricModel hg false) p m) : MovingGrid d F p m := by
  obtain ⟨a,b,hw,g,t,hg'⟩ := h
  rw [orientedOver_model] at hg'
  exact (Program.ofER g).movingGrid_of_boundaryGT lim restrict hg hd hw t hg'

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
    right
    left
    intro n hn
    let g : Program (n-1) (n-1) (n^2) := ⟨fun _ => 0, fun _ => 0⟩
    exact g.movingGrid_of_pinned lim hg hd
      (show Program.width (n-1) (n-1) = 2*n by unfold Program.width; omega)
      t (g.toER.pinned_of_level restrict tower (level.generic restrict) hH)
  · exact .inr (.inl (fun n hn => moving_of_grid lim restrict hg hd (rect n hn)))
  · exact .inr (.inr (fun n hn => moving_of_grid lim restrict hg hd (alt n hn)))

theorem numberFieldER_of_fixed (u : UniformBombieriLang.Statement)
    (lim : LimitGT) (restrict : RestrictGT) (tower : TowerGT)
    (fixed : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
      (H : MvPolynomial (Fin 2) K), ¬ SpecialOver H → IndecompOver H → FixedGeometry H) :
    NumberFieldER :=
  numberFieldER_of_moving u (movingInput_of_fixed lim restrict tower fixed)

end ER.NF
