import ER.TwistedPure
import ER.LeadingPole
import ER.UnivariatePole

/-!
# Constant leading coefficients of two mixed factors

No condition on the leading coefficients of H or on its constant slices
is needed. We record two sets of vertices. The first consists of poles,
the second of poles and finite vertices with constant residue. At a gate
of bounded level a polar transition costs two and the second indicator
does not change. Thus the two variations can be added on such gates.
-/

noncomputable section
namespace ER.Twisted.Layout

open Program MvPolynomial DiscreteOrder Finset SlotResidue IsLocalRing

variable {a b m u v s : ℕ} [NeZero s] (L : Layout a b m u v s)

private theorem transition_abs {x y : ℤ} (h : Transition x y) : 1 ≤ |x-y| := by
  have hne : x - y ≠ 0 := by unfold Transition at h; omega
  have := abs_pos.mpr hne
  omega

def step (wt : Vertex a b m → ℤ) (i : Fin m) :=
  |wt (L.program.inX i) - wt (L.program.inY i)| + |wt (outX i) - wt (outY i)|

theorem step_nonneg (wt : Vertex a b m → ℤ) (i : Fin m) : 0 ≤ L.step wt i :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- A gate where one side is free of poles has bounded level. If the
polar variation is small, every gate has this property. Otherwise even
one such gate at a polar transition suffices for strict excess. -/
theorem five_of_exposed (hs : v < s) {wt wt' : Vertex a b m → ℤ}
    (hpin : L.Pinned wt) (hpin' : L.Pinned wt')
    (hex : ∃ x, wt x ≠ 0) (hex' : ∃ x, wt' x ≠ 0) (C : Fin m → ℤ)
    (hC : ∀ i, L.step wt i ≤ C i)
    (hb : ∀ i, L.IdleIn wt i ∨ IdleOut wt i → 2 * L.step wt i + L.step wt' i ≤ C i) :
    5 ≤ ∑ i, C i := by
  have htotal : L.variation wt = ∑ i, L.step wt i := rfl
  have htotal' : L.variation wt' = ∑ i, L.step wt' i := rfl
  by_cases hsmall : L.variation wt < 4
  · have := L.variation_two hpin hex
    have := L.variation_two hpin' hex'
    suffices h : 2 * L.variation wt + L.variation wt' ≤ ∑ i, C i by omega
    rw [htotal, htotal', Finset.mul_sum, ← sum_add_distrib]
    exact sum_le_sum (fun i _ => hb i (L.idle_slot hpin hsmall i))
  have hsum : L.variation wt ≤ ∑ i, C i := sum_le_sum (fun i _ => hC i)
  by_contra! hlt
  have he (i : Fin m) (h : L.IdleIn wt i ∨ IdleOut wt i) : L.step wt i ≤ 0 := by
    have h' := single_le_sum (s := univ) (f := fun j => C j - L.step wt j)
      (fun j _ => sub_nonneg.mpr (hC j)) (mem_univ i)
    rw [sum_sub_distrib, ← htotal] at h'
    have := hb i h
    have := L.step_nonneg wt' i
    omega
  have hl : L.Linked wt := by
    intro i
    constructor
    · intro h
      by_contra! h0
      have hz := he i (.inr h0)
      have := transition_abs h
      simp only [step, h0.1, h0.2, sub_zero, abs_zero, add_zero] at hz
      omega
    · intro h
      by_contra! h0
      have hz := he i (.inl h0)
      have := transition_abs h
      simp only [step, h0.1, h0.2, sub_zero, abs_zero, zero_add] at hz
      omega
  have := L.variation_six hs hpin hl hex
  omega

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {H U V : MvPolynomial (Fin 2) k} {O : ValuationSubring E}
variable {z : Fin (size a b m) → E} {r : Fin m → Bool → Rate}

private def polar (O : ValuationSubring E) (x : E) : ℤ := by
  classical
  exact if x ∈ O then 0 else 1

private theorem polar_zero {x : E} : polar O x = 0 ↔ x ∈ O := by
  classical
  simp [polar]

private theorem integral_pair {x : Fin 2 → E} (h : polar O (x 0) = 0 ∧ polar O (x 1) = 0) :
    ∀ i, x i ∈ O :=
  Fin.forall_fin_two.mpr ⟨polar_zero.mp h.1, polar_zero.mp h.2⟩

private def flag (k : Type) [Field k] (O : ValuationSubring E) [Algebra k O] (x : E) : ℤ := by
  classical
  exact if h : x ∈ O then mark k (red h) else 1

variable [IsDiscreteValuationRing O] [CharZero k] [IsAlgClosed k]

omit [CharZero k] in
/-- If the finite endpoint is constant in the residue field, its
logarithmic derivative costs at least one, even if the other endpoint
has a pole. -/
private theorem finite_slope {x : Fin 2 → E} {j : Fin 2} {s : ℤ}
    (hk : ∀ c : k, algebraMap k E c ∈ O) (hi : AlgebraicIndependent k x)
    (hs : ER.Slope.Maximal (k := k) O x j s) (hx : x j ∈ O)
    (ht : let _ := constants hk; ¬ Transcendental k (red hx)) :
    1 ≤ s := by
  let _ := constants hk
  obtain ⟨c,hc⟩ := Separated.algebraic_iff_constant.mp (not_not.mp ht)
  have hn : x j ≠ algebraMap k E c := by
    intro h
    exact hi.transcendental j (h ▸ isAlgebraic_algebraMap c)
  have hw : w O (x j - algebraMap k E c) < 0 := by
    rw [← red_eq_zero_iff (sub_mem hx (hk c)) (sub_ne_zero.mpr hn)]
    change residue O ((⟨x j,hx⟩ : O) - algebraMap k O c) = 0
    rw [map_sub, sub_eq_zero]
    exact hc.symm
  have hh := hs.le (X j - C c) (by simp)
  simp [one_div] at hh
  omega

private theorem step_bounds {x : Fin 2 → E} {p : Rate}
    (hH : ∀ i, H.degreeOf i ≠ 0)
    (mixed : MixedPair H U V) (hu : Leading U 1) (hv : Leading V 0)
    (hk : ∀ c : k, algebraMap k E c ∈ O) (hf : FullRate O H x p) :
    let _ := constants hk
    |polar O (x 0) - polar O (x 1)| ≤ slotCharge O U V x p ∧
      (w O (aeval x H) ≤ 0 →
        2 * |polar O (x 0) - polar O (x 1)| + |flag k O (x 0) - flag k O (x 1)| ≤
        slotCharge O U V x p) := by
  classical
  let _ := constants hk
  let _ := tower hk
  have hn := mixed.slotCharge_nonneg hf
  by_cases h₀ : x 0 ∈ O <;> by_cases h₁ : x 1 ∈ O
  · have hx : ∀ i, x i ∈ O := Fin.forall_fin_two.mpr ⟨h₀,h₁⟩
    have hm := mark_bound mixed hf hx
    simp only [polar,flag,h₀,h₁,↓reduceIte,↓reduceDIte,sub_zero,abs_zero,mul_zero,zero_add]
    exact ⟨hn,fun _ => hm⟩
  · have hp := (w_pos_iff O _).mpr h₁
    have hw := (w_nonpos_iff O _).mpr h₀
    have hc := mixed.slotCharge_y_pole hu hk hf hp hw
    have := hf.mx.coord
    simp only [polar,flag,h₀,h₁,↓reduceIte,↓reduceDIte,zero_sub,abs_neg,abs_one,mul_one]
    refine ⟨by omega, fun hb => ?_⟩
    have ht : ¬ Transcendental k (red h₀) :=
      fun h => hb.not_gt (UnivariatePole.pole_of_transcendental (hH 1) hk one_ne_zero hp h₀ h)
    have := finite_slope hk hf.hi hf.mx h₀ ht
    simp [mark,ht]
    omega
  · have hp := (w_pos_iff O _).mpr h₀
    have hw := (w_nonpos_iff O _).mpr h₁
    have hc := mixed.slotCharge_x_pole hv hk hf hp hw
    have := hf.my.coord
    simp only [polar,flag,h₀,h₁,↓reduceIte,↓reduceDIte,sub_zero,abs_one,mul_one]
    refine ⟨by omega, fun hb => ?_⟩
    have ht : ¬ Transcendental k (red h₁) :=
      fun h => hb.not_gt (UnivariatePole.pole_of_transcendental (hH 0) hk zero_ne_one hp h₁ h)
    have := finite_slope hk hf.hi hf.my h₁ ht
    simp [mark,ht]
    omega
  · simp [polar,flag,h₀,h₁,hn]

omit [CharZero k] [IsAlgClosed k] in
private theorem flags_pinned (hH : ∀ i, H.degreeOf i ≠ 0)
    (hc : L.program.CutCompatible H z) (hi : AlgebraicIndependent k (L.program.cutProjection z))
    (ho : OverPins k z O) :
    let _ := constants (pin_constants ho)
    L.Pinned (fun x => flag k O (L.program.value z x)) := by
  classical
  let _ := constants (pin_constants ho)
  let _ := tower (pin_constants ho)
  have hA : ∀ c : boundaryField k z, algebraMap (boundaryField k z) E c ∈ O :=
    fun c => ho _ c.property
  have hzero (x : Vertex a b m) (hp : L.program.value z x ∈ boundaryField k z)
      (ht : Transcendental k (L.program.value z x)) : flag k O (L.program.value z x) = 0 := by
    have hx := ho _ hp
    rw [flag, dite_eq_left hx]
    exact mark_eq_zero.mpr (transcendental_red_of_pin hx ht hA ⟨⟨_,hp⟩,rfl⟩)
  constructor
  · intro j
    apply hzero _ (L.pins_start j)
    rw [value_start]
    exact (L.program.cut_independent (hH 1) hc hi 0).transcendental j
  · intro j
    apply hzero _ (L.pins_finish hc j)
    rw [L.program.value_finish hc]
    exact (L.program.cut_independent (hH 1) hc hi _).transcendental j

/-- A polar history gives at least five units of charge, with no
assumption on the leading terms of H. -/
theorem five_of_pole (hs : v < s) (hH : ∀ i, H.degreeOf i ≠ 0)
    (mixed : MixedPair H U V) (hu : Leading U 1) (hv : Leading V 0)
    (hc : L.program.CutCompatible H z) (hi : AlgebraicIndependent k (L.program.cutProjection z))
    (ho : OverPins k z O) (hr : ∀ i t, FullRate O H (L.program.pairAt z i t) (r i t))
    (hp : ∃ j, z j ∉ O) :
    5 ≤ ∑ i, L.program.gridCharge O (mixedMultiplier H U V) 2 z r i := by
  classical
  have hk := pin_constants ho
  let _ := constants hk
  let wt : Vertex a b m → ℤ := fun x => polar O (L.program.value z x)
  let wt' : Vertex a b m → ℤ := fun x => flag k O (L.program.value z x)
  have hpin : L.Pinned wt :=
    ⟨fun j => polar_zero.mpr (ho _ (L.pins_start j)),
     fun j => polar_zero.mpr (ho _ (L.pins_finish hc j))⟩
  have hpin' : L.Pinned wt' := L.flags_pinned hH hc hi ho
  have hex : ∃ x, wt x ≠ 0 ∧ wt' x ≠ 0 := by
    obtain ⟨j,hj⟩ := hp
    obtain ⟨⟨t,i⟩, rfl⟩ := (finProdFinEquiv (m := m+1) (n := width a b)).surjective j
    refine ⟨L.program.live t i, ?_⟩
    unfold wt wt'
    rw [L.program.value_live hc]
    change cut z t i ∉ O at hj
    exact ⟨mt polar_zero.mp hj, by rw [flag, dite_eq_right hj]; exact one_ne_zero⟩
  obtain ⟨x,hx,hx'⟩ := hex
  have hc' i := mixed.slotCharge_add_le (hr i true) (hr i false)
  have hb i t := step_bounds hH mixed hu hv hk (hr i t)
  apply L.five_of_exposed hs hpin hpin' ⟨x,hx⟩ ⟨x,hx'⟩
  · intro i
    exact (add_le_add (hb i true).1 (hb i false).1).trans (hc' i)
  · intro i h
    have hl : w O (aeval (L.program.pairAt z i true) H) ≤ 0 := by
      rcases h with h | h
      · exact w_aeval_nonpos hk (integral_pair (x := L.program.pairAt z i true) h) H
      · rw [L.level_eq hc i]
        exact w_aeval_nonpos hk (integral_pair (x := L.program.pairAt z i false) h) H
    have hr' : w O (aeval (L.program.pairAt z i false) H) ≤ 0 := by
      rw [← L.level_eq hc i]
      exact hl
    rw [step,step,mul_add,add_add_add_comm]
    exact (add_le_add ((hb i true).2 hl) ((hb i false).2 hr')).trans (hc' i)

/-- Every mixed pair gives the integral part of the test. Use the
constant level as the event shared by the two slots. A constant level
with two unmarked endpoints pays two even at a regular point. -/
theorem sufficient_integral_mixed (hH : ∀ i, H.degreeOf i ≠ 0)
    (mixed : MixedPair H U V)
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
  let fixed (i : Fin m) := aeval (rho (hx i false)) H ∈ Set.range (algebraMap k (ResidueField O))
  let f (t : Bool) (i : Fin m) := slotCharge O U V (L.program.pairAt z i t) (r i t)
  have hin (i : Fin m) (h : L.IdleIn wt i) : ∀ j, Transcendental k (rho (hx i true) j) :=
    unmarked_pair (hx i true) h
  have hout (i : Fin m) (h : IdleOut wt i) : ∀ j, Transcendental k (rho (hx i false) j) :=
    unmarked_pair (hx i false) h
  have hb : L.CriticalBudget wt fixed fixed (f true) (f false) := by
    refine ⟨L.mark_pinned hH hc hi ho hv, ?_, ?_, ?_, ?_⟩
    · intro i
      exact mark_bound mixed (hr i true) (hx i true)
    · intro i
      exact mark_bound mixed (hr i false) (hx i false)
    · intro i hci h
      apply mixed.two_le_of_constant (hr i true) (hx i true) (hin i h)
      rw [aeval_rho_eq (hx i true) (hx i false) (L.level_eq hc i)]
      exact hci
    · intro i hco h
      exact mixed.two_le_of_constant (hr i false) (hx i false) (hout i h) hco
  by_cases hex : ∃ i, fixed i
  · left
    refine ⟨?_, fun ⟨j,hj⟩ => ((w_pos_iff O _).mp hj (hf j)).elim⟩
    obtain ⟨i,hf'⟩ := hex
    exact hb.four_of_critical (L.program.gridCharge O (mixedMultiplier H U V) 2 z r)
      (fun j => mixed.slotCharge_add_le (hr j true) (hr j false))
      (fun _ h _ hn => (hn h).elim) (fun _ h _ hn => (hn h).elim) ⟨i,.inl hf'⟩
  · right
    refine ⟨hf, fun i => ?_⟩
    rw [← (hr i false).wx, ← (hr i false).wy,
      ← aeval_rho_ne_zero_iff (hx i false) (hr i false).nx,
      ← aeval_rho_ne_zero_iff (hx i false) (hr i false).ny]
    exact not_and_or.mp (fun h => hex ⟨i,CriticalPair.constant_of_partials h.1 h.2⟩)

theorem charged_of_leading (hs : v < s) (hH : ∀ i, H.degreeOf i ≠ 0)
    (mixed : MixedPair H U V) (hu : Leading U 1) (hv : Leading V 0) :
    L.program.Charged H (mixedMultiplier H U V) 2 := by
  intro K _ _ z hc hi O _ ho r hr
  by_cases hf : ∀ j, z j ∈ O
  · exact L.sufficient_integral_mixed hH mixed hc hi ho hr hf
  · push Not at hf
    have h := L.five_of_pole hs hH mixed hu hv hc hi ho hr hf
    left
    exact ⟨le_trans (by decide) h, fun _ => lt_of_lt_of_le (by decide) h⟩

end ER.Twisted.Layout

namespace ER

open Program MvPolynomial

/-- The two selected mixed factors can be monic up to scalars in their
respective directions, independently of the Newton polygon of H. -/
theorem FixedGeometry.of_leading {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {H U V : MvPolynomial (Fin 2) k}
    (strict : StrictAbsoluteGT) (hn : ¬ SpecialOver H)
    (mixed : MixedPair H U V) (hu : Leading U 1) (hv : Leading V 0) : FixedGeometry H := by
  apply FixedGeometry.of_twisted strict hn
  intro n _ a b m L
  have hH := not_special_degreeOf_ne_zero hn
  exact (L.charged_of_leading (Nat.lt_succ_self _) hH mixed hu hv).absolute
    (fun dir => ⟨_, L.ordered_rank dir⟩) hH (mixed.multiplier_ne_zero hH) (by decide)

end ER
