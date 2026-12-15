import ER.AltRow
import ER.RectRank

/-!
# An algebraic regular point for the alternating grid

All coordinates in the real construction are algebraic over the rationals.
Separation of the two diamond products proves full rank over the reals.
A nonzero minor thus lives in the field of real algebraic numbers, and
its image in any algebraically closed field of characteristic zero is
still nonzero. The embedding transports all gate equations at once.
-/

noncomputable section
namespace ER.Alternating.Grid

open IntermediateField

private theorem root_algebraic {x : ℝ} (hx : IsAlgebraic ℚ x) (hp : 0 < x) (m : ℕ) :
    IsAlgebraic ℚ (x ^ ((m : ℝ)⁻¹)) := by
  by_cases hm : m = 0
  · simpa [hm] using (isAlgebraic_one (R := ℚ) (A := ℝ))
  apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero hm)
  rwa [Real.rpow_inv_natCast_pow hp.le hm]

private theorem values_algebraic (r : ℕ → ℕ) (i : ℕ) :
    IsAlgebraic ℚ (values r i).1 ∧ IsAlgebraic ℚ (values r i).2 := by
  have ht : IsAlgebraic ℚ (2 : ℝ) := by
    simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
  induction i with
  | zero => exact ⟨isAlgebraic_one,ht.pow _⟩
  | succ i ih =>
    cases i with
    | zero => exact ⟨ht,isAlgebraic_one⟩
    | succ i =>
      rw [values]
      exact ⟨root_algebraic ih.2 (values_pos r (i+1)).2 _,
        root_algebraic ih.1 (values_pos r (i+1)).1 _⟩

private def algebraicPoint (r : ℕ → ℕ) (j i : ℕ) : algebraicClosure ℚ ℝ :=
  ⟨point r j i,mem_algebraicClosure_iff.mpr (by
    unfold point
    split
    · exact (values_algebraic r i).1
    · exact (values_algebraic r i).2)⟩

variable {K L s : ℕ} [NeZero s] {r : ℕ → ℕ}

/-- Interior columns are a finite set even though their ambient index
type includes unrestricted natural numbers. -/
theorem column_finite (K L s : ℕ) [NeZero s] : Finite (Column K L s) := by
  let f : Column K L s → Fin K × ZMod s × Fin L := fun x =>
    (⟨x.val.1.1.1,x.property.2.1⟩,x.val.1.2,⟨x.val.2,x.property.2.2.2.2⟩)
  apply Finite.of_injective f
  rintro ⟨⟨⟨⟨i,j⟩,z⟩,u⟩,hi⟩ ⟨⟨⟨⟨i',j'⟩,z'⟩,u'⟩,hi'⟩ h
  simp only [f,Prod.mk.injEq,Fin.mk.injEq] at h
  simp only [Subtype.mk.injEq,Prod.mk.injEq]
  exact ⟨⟨⟨h.1,hi.2.2.1.trans hi'.2.2.1.symm⟩,h.2.1⟩,h.2.2⟩

private theorem real_minor (hK : 3 ≤ K) (hL : 3 ≤ L) (hr : ∀ i < L, 2 ≤ r i) :
    ∃ f : Gate K L s ↪ Column K L s,
      (Matrix.of fun g h => regularRow r (point r) (g : Gate K L s).val (f h)).det ≠ 0 := by
  let _ := column_finite K L s
  let _ := Fintype.ofFinite (Column K L s)
  let A : Matrix (Gate K L s) (Column K L s) ℝ := Matrix.of fun g x => row r g.val x
  have hli : LinearIndependent ℝ A.row := row_independent hK hL hr
  have hA : A.rank = Fintype.card (Gate K L s) := by
    rw [Matrix.rank_eq_finrank_span_row,finrank_span_eq_card hli]
  exact Rect.minor_of_rank A hA

private theorem map_regular_det {k k' : Type} [Field k] [Field k']
    (φ : k →+* k') (r : ℕ → ℕ) (Z : ℕ → ℕ → k) (f : Gate K L s ↪ Column K L s) :
    φ (Matrix.of fun g h => regularRow r Z (g : Gate K L s).val (f h)).det =
      (Matrix.of fun g h => regularRow r (fun j i => φ (Z j i)) (g : Gate K L s).val (f h)).det := by
  rw [RingHom.map_det]
  congr 1
  ext g h
  exact map_regularRow φ r Z g.val (f h)

/-- The unpinned Jacobian has a nonsingular square minor at a solution
with every path coordinate nonzero. -/
theorem regular_point (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    (hK : 3 ≤ K) (hL : 3 ≤ L) (hr : ∀ i < L, 2 ≤ r i) :
    ∃ (Z : ℕ → ℕ → k) (f : Gate K L s ↪ Column K L s),
      (∀ j i, Z j i ≠ 0) ∧
      (∀ j i, i < L → Z j i + Z j (i+1)^r i = Z (j+1) i + Z (j+1) (i+1)^r i) ∧
      (Matrix.of fun g h => regularRow r Z (g : Gate K L s).val (f h)).det ≠ 0 := by
  obtain ⟨f,hf⟩ := real_minor (s := s) hK hL hr
  let T := algebraicClosure ℚ ℝ
  let φ : T →ₐ[ℚ] k := IsAlgClosed.lift
  let Z := algebraicPoint r
  refine ⟨fun j i => φ (Z j i),f,?_,?_,?_⟩
  · intro j i
    apply (map_ne_zero_iff φ φ.injective).mpr
    intro he
    exact (point_pos r j i).ne' (congrArg (fun a : T => (a : ℝ)) he)
  · intro j i hi
    rw [← map_pow,← map_add,← map_pow,← map_add]
    exact congrArg φ (Subtype.ext (satisfies r j i (hr i hi)))
  · have h : (Matrix.of fun g h => regularRow r Z (g : Gate K L s).val (f h)).det ≠ 0 := by
      intro hz
      apply hf
      exact (map_regular_det T.val.toRingHom r Z f).symm.trans
        ((congrArg T.val.toRingHom hz).trans (map_zero _))
    intro hz
    exact (map_ne_zero_iff φ φ.injective).mpr h ((map_regular_det φ.toRingHom r Z f).trans hz)

end ER.Alternating.Grid
