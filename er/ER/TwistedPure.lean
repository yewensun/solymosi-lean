import ER.Twisted
import ER.ChargeForms
import ER.MixedPole
import ER.SlotResidue
import ER.MixedResidue

/-!
# Pure top powers and exclusive mixed factors on a twisted grid

Polar histories give at least six units of charge by the three-track
variation estimate. In an integral history we mark constant reductions
and apply the four-unit critical-slot criterion.
-/

noncomputable section
namespace ER.Twisted.Layout

open Program MvPolynomial DiscreteOrder SlotResidue IsLocalRing

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {a b m u v s : ℕ} [NeZero s] (L : Layout a b m u v s)
variable {H U V : MvPolynomial (Fin 2) k}
variable {O : ValuationSubring E}
variable {z : Fin (size a b m) → E} {r : Fin m → Bool → Rate}

theorem level_eq (hc : L.program.CutCompatible H z) (i : Fin m) :
    aeval (L.program.pairAt z i true) H = aeval (L.program.pairAt z i false) H := by
  rw [L.program.pairAt_eq hc, L.program.pairAt_eq hc]
  exact (hc i).2

theorem pin_constants (ho : OverPins k z O) :
    ∀ c : k, algebraMap k E c ∈ O :=
  fun c => ho _ ((boundaryField k z).algebraMap_mem c)

theorem pins_start (j : Fin (width a b)) :
    L.program.value z (start j) ∈ boundaryField k z := by
  rw [value_start]
  exact IntermediateField.subset_adjoin k _ (.inl (Set.mem_range_self j))

theorem pins_finish (hc : L.program.CutCompatible H z) (j : Fin (width a b)) :
    L.program.value z (L.program.finish j) ∈ boundaryField k z := by
  rw [L.program.value_finish hc]
  exact IntermediateField.subset_adjoin k _ (.inr (Set.mem_range_self j))

theorem integral_vertices (hf : ∀ j, z j ∈ O) :
    ∀ x, L.program.value z x ∈ O := by
  rintro (i | j)
  · exact hf _
  obtain ⟨j | i, rfl⟩ := (finSumFinEquiv (m := width a b) (n := m)).surjective j
  · change L.program.value z (start j) ∈ O
    rw [value_start]
    exact hf _
  · change L.program.value z (outX i) ∈ O
    rw [value_outX]
    exact hf _

variable [CharZero k] [IsDiscreteValuationRing O]

/-- If any history coordinate has a pole, strict positivity over the
four-unit threshold follows from the clipped integral weights. -/
theorem six_of_pole (hs : v < s) (hH : ∀ i, H.degreeOf i ≠ 0)
    (ht : ∀ i, PureTop H i) (mixed : MixedPair H U V)
    (hc : L.program.CutCompatible H z) (ho : OverPins k z O)
    (hr : ∀ i t, FullRate O H (L.program.pairAt z i t) (r i t))
    (hp : ∃ j, 0 < w O (z j)) :
    6 ≤ ∑ i, L.program.gridCharge O (mixedMultiplier H U V) 2 z r i := by
  have hk := pin_constants ho
  let wt : Vertex a b m → ℤ := fun x => max (w O (L.program.value z x)) 0
  have hpin : L.Pinned wt :=
    ⟨fun j => max_eq_right ((w_nonpos_iff O _).mpr (ho _ (L.pins_start j))),
     fun j => max_eq_right ((w_nonpos_iff O _).mpr (ho _ (L.pins_finish hc j)))⟩
  have tr {x y : Fin 2 → E} (he : aeval x H = aeval y H)
      (h : Transition (max (w O (x 0)) 0) (max (w O (x 1)) 0)) :
      max (w O (y 0)) 0 ≠ 0 ∨ max (w O (y 1)) 0 ≠ 0 := by
    unfold Transition at h
    have := pole_of_transition hH ht hk he (by omega)
    omega
  have hl : L.Linked wt := by
    intro i
    have hin := tr (L.level_eq hc i)
    have hout := tr (L.level_eq hc i).symm
    exact ⟨hin, hout⟩
  have hex : ∃ x, wt x ≠ 0 := by
    obtain ⟨j,hj⟩ := hp
    obtain ⟨⟨t,i⟩, rfl⟩ := (finProdFinEquiv (m := m+1) (n := width a b)).surjective j
    refine ⟨L.program.live t i, ?_⟩
    unfold wt
    rw [L.program.value_live hc]
    exact ne_of_gt (lt_of_lt_of_le hj (le_max_left _ _))
  apply le_trans (L.variation_six hs hpin hl hex)
  unfold variation
  apply Finset.sum_le_sum
  intro i _
  exact (add_le_add (mixed.variation_le_slotCharge ht hk (hr i true))
    (mixed.variation_le_slotCharge ht hk (hr i false))).trans
      (mixed.slotCharge_add_le (hr i true) (hr i false))

/-- Critical pairs have either two constant coordinates or two
individually transcendental coordinates, over every extension. -/
def CriticalDichotomy (H : MvPolynomial (Fin 2) k) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (x : Fin 2 → K),
    (∀ i, aeval x (pderiv i H) = 0) →
      (∀ i, x i ∈ Set.range (algebraMap k K)) ∨ (∀ i, Transcendental k (x i))

variable [IsAlgClosed k]

def mark (k : Type) [Field k] {K : Type} [Field K] [Algebra k K] (x : K) : ℤ := by
  classical
  exact if Transcendental k x then 0 else 1

omit [CharZero k] [IsAlgClosed k] in
theorem mark_eq_zero {K : Type} [Field K] [Algebra k K] {x : K} :
    mark k x = 0 ↔ Transcendental k x := by
  classical
  simp [mark]

section Integral
variable [Algebra k O] [IsScalarTower k O E]
variable {x y : Fin 2 → E} {p : Rate}

theorem mark_bound (mixed : MixedPair H U V) (hp : FullRate O H x p)
    (hx : ∀ i, x i ∈ O) :
    |mark k (rho hx 0) - mark k (rho hx 1)| ≤ slotCharge O U V x p := by
  classical
  have hc (j : Fin 2) (h : ¬ Transcendental k (rho hx j)) :
      rho hx j ∈ Set.range (algebraMap k (ResidueField O)) :=
    Separated.algebraic_iff_constant.mp (not_not.mp h)
  by_cases h₀ : Transcendental k (rho hx 0) <;> by_cases h₁ : Transcendental k (rho hx 1)
  · simpa [mark,h₀,h₁] using mixed.slotCharge_nonneg hp
  · simpa [mark,h₀,h₁] using mixed.one_le_of_right_mark hp hx h₀ (hc 1 h₁)
  · simpa [mark,h₀,h₁] using mixed.one_le_of_left_mark hp hx (hc 0 h₀) h₁
  · simpa [mark,h₀,h₁] using mixed.slotCharge_nonneg hp

omit [CharZero k] [IsAlgClosed k] [Algebra k E] [IsDiscreteValuationRing O] [IsScalarTower k O E] in
theorem unmarked_pair (hx : ∀ i, x i ∈ O)
    (h : mark k (rho hx 0) = 0 ∧ mark k (rho hx 1) = 0) :
    ∀ i, Transcendental k (rho hx i) :=
  Fin.forall_fin_two.mpr ⟨mark_eq_zero.mp h.1, mark_eq_zero.mp h.2⟩

omit [IsAlgClosed k] in
private theorem critical_slopes (hd : CriticalDichotomy H)
    (hp : FullRate O H x p) (hx : ∀ i, x i ∈ O)
    (hc : ∀ j, aeval (rho hx) (pderiv j H) = 0) : 1 ≤ p.α ∧ 1 ≤ p.β := by
  rcases hd (ResidueField O) (rho hx) hc with hm | htr
  · exact hp.slopes_of_marks hx hm
  · exact hp.slopes_of_critical hx htr hc

private theorem opposite_units (hp : FullRate O H x p)
    (hx : ∀ i, x i ∈ O) (hy : ∀ i, y i ∈ O)
    (he : aeval x H = aeval y H)
    (ht : ∀ i, Transcendental k (rho hx i))
    (hc : ∀ j, aeval (rho hy) (pderiv j H) = 0)
    (hn : ¬ ∀ j, aeval (rho hx) (pderiv j H) = 0) : p.A = 0 ∧ p.B = 0 := by
  have hu := CriticalPair.opposite_partials_ne_zero ht (aeval_rho_eq hx hy he) hc hn
  rw [← hp.wx, ← hp.wy]
  exact ⟨(aeval_rho_ne_zero_iff hx hp.nx).mp (hu 0), (aeval_rho_ne_zero_iff hx hp.ny).mp (hu 1)⟩

omit [CharZero k] [IsAlgClosed k] in
theorem mark_pinned (hH : ∀ i, H.degreeOf i ≠ 0)
    (hc : L.program.CutCompatible H z) (hi : AlgebraicIndependent k (L.program.cutProjection z))
    (ho : OverPins k z O) (hv : ∀ x, L.program.value z x ∈ O) :
    L.Pinned (fun x => mark k (rho hv x)) := by
  have hA : ∀ c : boundaryField k z, algebraMap (boundaryField k z) E c ∈ O :=
    fun c => ho _ c.property
  have hzero (x : Vertex a b m) (hp : L.program.value z x ∈ boundaryField k z)
      (ht : Transcendental k (L.program.value z x)) : mark k (rho hv x) = 0 :=
    mark_eq_zero.mpr (transcendental_red_of_pin (hv x) ht hA ⟨⟨_,hp⟩,rfl⟩)
  constructor
  · intro j
    apply hzero _ (L.pins_start j)
    rw [value_start]
    exact (L.program.cut_independent (hH 1) hc hi 0).transcendental j
  · intro j
    apply hzero _ (L.pins_finish hc j)
    rw [L.program.value_finish hc]
    exact (L.program.cut_independent (hH 1) hc hi _).transcendental j

end Integral

/-- At a finite history, constant residues are marks. Criticality means
that both partials vanish in the residue field. -/
theorem sufficient_integral (hH : ∀ i, H.degreeOf i ≠ 0)
    (hd : CriticalDichotomy H) (mixed : MixedPair H U V)
    (hc : L.program.CutCompatible H z) (hi : AlgebraicIndependent k (L.program.cutProjection z))
    (ho : OverPins k z O) (hr : ∀ i t, FullRate O H (L.program.pairAt z i t) (r i t))
    (hf : ∀ j, z j ∈ O) :
    L.program.Sufficient O (mixedMultiplier H U V) 2 z r := by
  have hk := pin_constants ho
  let _ := constants hk
  let _ := tower hk
  have hv := L.integral_vertices hf
  have hx (i : Fin m) (t : Bool) : ∀ j, L.program.pairAt z i t j ∈ O := by
    intro j
    fin_cases j <;> exact hv _
  let wt : Vertex a b m → ℤ := fun x => mark k (rho hv x)
  let crit (t : Bool) (i : Fin m) : Prop := ∀ j, aeval (rho (hx i t)) (pderiv j H) = 0
  let f (t : Bool) (i : Fin m) := slotCharge O U V (L.program.pairAt z i t) (r i t)
  have hin (i : Fin m) (h : L.IdleIn wt i) : ∀ j, Transcendental k (rho (hx i true) j) :=
    unmarked_pair (hx i true) h
  have hout (i : Fin m) (h : IdleOut wt i) : ∀ j, Transcendental k (rho (hx i false) j) :=
    unmarked_pair (hx i false) h
  have hb : L.CriticalBudget wt (crit true) (crit false) (f true) (f false) := by
    refine ⟨L.mark_pinned hH hc hi ho hv, ?_, ?_, ?_, ?_⟩
    · intro i
      exact mark_bound mixed (hr i true) (hx i true)
    · intro i
      exact mark_bound mixed (hr i false) (hx i false)
    · intro i hci h
      exact mixed.two_le_of_critical (hr i true) (hx i true) (hin i h) hci
    · intro i hco h
      exact mixed.two_le_of_critical (hr i false) (hx i false) (hout i h) hco
  by_cases hex : ∃ i, crit true i ∨ crit false i
  · left
    refine ⟨?_, fun ⟨j,hj⟩ => ((w_pos_iff O _).mp hj (hf j)).elim⟩
    apply hb.four_of_critical (L.program.gridCharge O (mixedMultiplier H U V) 2 z r) _ _ _ hex
    · intro i
      exact mixed.slotCharge_add_le (hr i true) (hr i false)
    · intro i hci h hn
      obtain ⟨ha,hb⟩ := critical_slopes hd (hr i true) (hx i true) hci
      obtain ⟨hA,hB⟩ := opposite_units (hr i false) (hx i false) (hx i true)
        (L.level_eq hc i).symm (hout i h) hci hn
      exact four_le_charge _ hk (hx i true) (hx i false) ha hb hA hB
    · intro i hco h hn
      obtain ⟨ha,hb⟩ := critical_slopes hd (hr i false) (hx i false) hco
      obtain ⟨hA,hB⟩ := opposite_units (hr i true) (hx i true) (hx i false)
        (L.level_eq hc i) (hin i h) hco hn
      exact four_le_charge_rev _ hk (hx i true) (hx i false) ha hb hA hB
  · right
    refine ⟨hf, fun i => ?_⟩
    have hn : ¬ crit false i := fun h => hex ⟨i,.inr h⟩
    unfold crit at hn
    rw [Fin.forall_fin_two] at hn
    rw [← (hr i false).wx, ← (hr i false).wy,
      ← aeval_rho_ne_zero_iff (hx i false) (hr i false).nx,
      ← aeval_rho_ne_zero_iff (hx i false) (hr i false).ny]
    exact not_and_or.mp hn

/-- The multiplier from the two exclusive factors passes the complete
grid test, including the strict inequality along every polar history. -/
theorem charged_of_pureTop (hs : v < s) (hH : ∀ i, H.degreeOf i ≠ 0)
    (ht : ∀ i, PureTop H i) (mixed : MixedPair H U V) :
    L.program.Charged H (mixedMultiplier H U V) 2 := by
  intro K _ _ z hc hi O _ ho r hr
  by_cases hf : ∀ j, z j ∈ O
  · exact L.sufficient_integral hH
      (fun _ _ _ _ => CriticalPair.marks_or_transcendental hH ht) mixed hc hi ho hr hf
  · push Not at hf
    obtain ⟨j,hj⟩ := hf
    have h := L.six_of_pole hs hH ht mixed hc ho hr ⟨j,(w_pos_iff O _).mpr hj⟩
    left
    exact ⟨le_trans (by decide) h, fun _ => lt_of_lt_of_le (by decide) h⟩

end ER.Twisted.Layout

namespace ER

open Program MvPolynomial

/-- Shifted rectangles establish the fixed geometric alternative for a
polynomial with pure top powers and two exclusive mixed factors. -/
theorem FixedGeometry.of_pureTop {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {H U V : MvPolynomial (Fin 2) k}
    (strict : StrictAbsoluteGT) (hn : ¬ SpecialOver H) (ht : ∀ i, PureTop H i)
    (mixed : MixedPair H U V) : FixedGeometry H := by
  apply FixedGeometry.of_twisted strict hn
  intro n _ a b m L
  have hH := not_special_degreeOf_ne_zero hn
  exact (L.charged_of_pureTop (Nat.lt_succ_self _) hH ht mixed).absolute
    (fun dir => ⟨_, L.ordered_rank dir⟩) hH (mixed.multiplier_ne_zero hH) (by decide)

end ER
