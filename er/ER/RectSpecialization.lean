import ER.SeriesBoundary
import ER.RectDeformed
import ER.AffineFamily

/-!
# Affine degeneration on a square grid

The internal variables lift over the field of the actual boundary
coordinates. An independent special projection and a nonzero internal
Jacobian minor therefore suffice to transfer the special fiber's
general-type property to the original grid.
-/

namespace ER.Program

open MvPolynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] {a b m : ℕ}

/-- Use one value on all horizontal positions and another on all vertical ones. -/
def direction {J : Type} (a b m : ℕ) (x y : J) (q : Fin (size a b m)) : J :=
  if ((finProdFinEquiv (m := m+1) (n := width a b)).symm q).2.val < a+1 then x else y

private theorem direction_cell {J : Type} (x y : J) (p : Fin (m+1)) (j : Fin (width a b)) :
    direction a b m x y (cell p j) = if j.val < a+1 then x else y := by
  simp [direction,cell]

theorem rescale_affine (g : Program a b m) {H : MvPolynomial (Fin 2) k}
    {P : MvPolynomial (Fin 2) (Polynomial k)} (F : AffineFamily H P)
    {t : L} (ht : t ≠ 0) {z : Fin (size a b m) → L}
    (hc : g.CutCompatible (MvPolynomial.map (Polynomial.aeval t).toRingHom P) z) :
    g.CutCompatible H (rescale (direction a b m F.α F.β) (direction a b m F.r F.s) t z) := by
  let u := rescale (direction a b m F.α F.β) (direction a b m F.r F.s) t z
  have he (p : Fin (m+1)) (j : Fin (width a b)) :
      cut u p j = algebraMap k L (if j.val < a+1 then F.α else F.β) +
        t ^ (if j.val < a+1 then F.r else F.s) * cut z p j := by
    simp only [u,rescale,cut,direction_cell]
  intro i
  have hx : (g.xSlot i).val < a+1 := (g.row i).isLt
  have hy : ¬ (g.ySlot i).val < a+1 := by simp [ySlot]; omega
  refine ⟨?_,?_⟩
  · intro j h₁ h₂
    rw [he,he,(hc i).1 j h₁ h₂]
  · have h := (hc i).2
    rw [aeval_eq_eval,aeval_eq_eval] at h
    change aeval ![cut u i.castSucc (g.xSlot i),cut u i.castSucc (g.ySlot i)] H =
      aeval ![cut u i.succ (g.xSlot i),cut u i.succ (g.ySlot i)] H
    simp only [he,ite_eq_left hx,ite_eq_right hy,F.eval L t _ _ ht,h]

end ER.Program

namespace ER.Rect

open Program IntermediateField UniformBombieriLang.BirationalTypes
open MvPolynomial (aeval)

variable {k S : Type} [Field k] [Field S] [Algebra k S] {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem outer_or_interior (j : Fin (n+1)) :
    j = 0 ∨ j = Fin.last n ∨ ∃ t : Fin (n-1), (beforeEdge t).succ = j := by
  by_cases hz : j = 0
  · exact .inl hz
  by_cases hn : j = Fin.last n
  · exact .inr (.inl hn)
  simp only [Fin.ext_iff,Fin.val_last,Fin.val_zero] at hz hn
  refine .inr (.inr ⟨⟨j.val - 1,by omega⟩,Fin.ext ?_⟩)
  change j.val - 1 + 1 = j.val
  omega

private theorem outer_mem (w : Edge n → S) (e : Edge n)
    (h : ∀ i, interior i ≠ e) : w e ∈ boundaryField k (history w) := by
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · rcases outer_or_interior j with rfl|rfl|⟨t,rfl⟩
    · rw [← history_x w]
      exact x_left_mem _ _
    · rw [← history_right w]
      exact subset_adjoin k _ (.inr (Set.mem_range_self _))
    · exact (h (.inl (i,t)) rfl).elim
  · rcases outer_or_interior i with rfl|rfl|⟨t,rfl⟩
    · rw [← history_y w]
      exact y_top_mem _ _
    · rw [← history_bottom w]
      exact subset_adjoin k _ (.inr (Set.mem_range_self _))
    · exact (h (.inr (t,j)) rfl).elim

private theorem pin_exists (k : Type) [Field k] [Algebra k S] (w : Edge n → S) :
    ∃ pin : Edge n → boundaryField k (history w), extend pin (w ∘ interior) = w := by
  classical
  let T := boundaryField k (history w)
  let pin : Edge n → T := fun e => if h : w e ∈ T then ⟨w e,h⟩ else 0
  refine ⟨pin,extend_restrict pin w ?_⟩
  intro e he
  rw [show pin e = ⟨w e,outer_mem w e he⟩ from dite_eq_left (outer_mem w e he)]
  rfl

omit [NeZero n] in
private theorem internal_generation {T : Type} [Field T] [Algebra k T] [Algebra T S]
    [IsScalarTower k T S] {pin : Edge n → T} {x : Interior n → S}
    (gen : adjoin k (Set.range (extend pin x)) = ⊤) : adjoin T (Set.range x) = ⊤ := by
  apply top_unique
  rw [← adjoin_eq_top_of_adjoin_eq_top k gen]
  apply adjoin_le_iff.mpr
  rintro _ ⟨e,rfl⟩
  rw [extend_eq]
  cases locator pin e with
  | inl c => exact (adjoin T (Set.range x)).algebraMap_mem c
  | inr i => exact subset_adjoin _ _ (Set.mem_range_self i)

private theorem boundary_generation {w : Edge n → S}
    {β : Fin (Width n) ⊕ Fin (Width n) → boundaryField k (history w)}
    (h : (boundaryField k (history w)).val ∘ β = boundaryValues (history w)) :
    adjoin k (Set.range β) = ⊤ := by
  apply lift_injective (boundaryField k (history w))
  rw [lift_adjoin, lift_top, ← Set.range_comp]
  change adjoin k (Set.range ((boundaryField k (history w)).val ∘ β)) = _
  rw [h,boundaryField_eq]

omit [Field S] in
theorem range_history (w : Edge n → S) : Set.range (history w) = Set.range w := by
  refine Set.Subset.antisymm (Set.range_comp_subset_range _ _) ?_
  rintro _ ⟨e,rfl⟩
  rcases e with ⟨i,j⟩|⟨i,j⟩
  · rw [← history_x w]
    cases j using Fin.cases with
    | zero => exact Set.mem_range_self _
    | succ j => rw [x_out]; exact Set.mem_range_self _
  · rw [← history_y w]
    cases i using Fin.cases with
    | zero => exact Set.mem_range_self _
    | succ i => rw [y_out]; exact Set.mem_range_self _

variable [CharZero k] [IsAlgClosed k]

/-- A generic, smooth solution for the limiting polynomial, with
general-type field over its boundary, certifies the corresponding
property of the original square grid. -/
theorem boundary_of_affine (desc : DescendGT) (spec : SpecialGT)
    {W : MvPolynomial (Fin 2) k} {P : MvPolynomial (Fin 2) (Polynomial k)}
    (F : AffineFamily W P) (hH : IndecompOver W) (hd : W.degreeOf 1 ≠ 0)
    (w : Edge n → S)
    (he : ∀ p, aeval w (gatePoly (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) P) p) = 0)
    (hb : AlgebraicIndependent k (boundaryValues (history w)))
    (hp : AlgebraicIndependent k ((program n).cutProjection (history w)))
    (gen : adjoin k (Set.range w) = ⊤)
    (hgt : GeneralType (boundaryField k (history w)) S)
    (f : Gate n → Interior n)
    (hdet : ((gateJac (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) P) w).submatrix
      id f).det ≠ 0) :
    (program n).BoundaryGT W := by
  let T := boundaryField k (history w)
  let x := w ∘ interior
  obtain ⟨pin, hpin⟩ := pin_exists k w
  choose β hβ using locator_boundary pin
  have hv : T.val ∘ β = boundaryValues (history w) := by
    have h : boundaryValues (history (extend pin x)) = boundaryValues (history w) :=
      congrArg (fun e => boundaryValues (history e)) hpin
    rw [history_extend,boundaryValues_comp] at h
    refine Eq.trans ?_ h
    funext i
    rw [Function.comp_apply,Function.comp_apply,hβ]
    rfl
  have hbi : AlgebraicIndependent k β :=
    AlgebraicIndependent.of_comp T.val (by rw [hv]; exact hb)
  have hgen : adjoin T (Set.range x) = ⊤ := by
    apply internal_generation (pin := pin) (k := k)
    exact (congrArg (fun e => adjoin k (Set.range e)) hpin).trans gen
  have hfilled : fill (history (locator pin)) x = history w :=
    (history_extend pin x).symm.trans (congrArg history hpin)
  refine (program n).boundary_of_minor desc spec hH hd (deformed P pin) x
    (history (locator pin)) β (locator_range pin) hβ hbi (boundary_generation hv)
    (by rw [hfilled]; exact hp) hgen hgt ?_ f ?_
    (direction _ _ _ F.α F.β) (direction _ _ _ F.r F.s) ?_
  · intro i
    rw [deformed_zero,show extend pin x = w from hpin]
    exact he i
  · rw [deformed_jacobian,show extend pin x = w from hpin]
    exact hdet
  · intro L _ _ _ _ t u ht hu
    apply (program n).rescale_affine F ht
    change (program n).CutCompatible _ (history (extend pin u))
    apply history_compatible
    intro p
    rw [← deformed_eval]
    exact hu p

/-- Apply an intrinsic general-type statement for the limiting grid to
the given point before lifting. -/
theorem boundary_of_affine_limit (restrict : RestrictGT) (desc : DescendGT) (spec : SpecialGT)
    {W : MvPolynomial (Fin 2) k} {P : MvPolynomial (Fin 2) (Polynomial k)}
    (F : AffineFamily W P) (hH : IndecompOver W) (hd : W.degreeOf 1 ≠ 0)
    (w : Edge n → S)
    (he : ∀ p, aeval w (gatePoly (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) P) p) = 0)
    (hb : AlgebraicIndependent k (boundaryValues (history w)))
    (hp : AlgebraicIndependent k ((program n).cutProjection (history w)))
    (gen : adjoin k (Set.range w) = ⊤)
    (hlim : (program n).BoundaryGT (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) P))
    (f : Gate n → Interior n)
    (hdet : ((gateJac (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) P) w).submatrix
      id f).det ≠ 0) :
    (program n).BoundaryGT W := by
  refine boundary_of_affine desc spec F hH hd w he hb hp gen ?_ f hdet
  have hg : adjoin k (Set.range (history w)) = ⊤ := by rw [range_history,gen]
  exact restrict_adjoin_top restrict (boundaryField k (history w)) (boundaryField k (history w))
    _ (Set.finite_range (history w)) (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
    (hlim S _ (history_compatible he) hp) (adjoin_eq_top_of_adjoin_eq_top k hg)

end ER.Rect
