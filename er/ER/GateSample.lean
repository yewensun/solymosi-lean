import ER.GateFrame
import ER.PivotOrder
import ER.SweepDet
import ER.LogOrder

/-!
# Sampling determinants

At each gate the equation row determines one output. The free coordinate
row selects the other. Choosing Y as the pivot everywhere gives the original
normalizer. At an integral place we can instead choose any unit partial.
-/

noncomputable section

namespace ER.Program

open Matrix MvPolynomial DiscreteOrder
open SweepDet (rank')

variable {a b m : ℕ} {k E : Type} [Field k] [Field E] [Algebra k E]
variable (g : Program a b m) (H : MvPolynomial (Fin 2) k) (z : Fin (size a b m) → E)

/-- A partial derivative evaluated on the outgoing pair of a gate. -/
def outputPartial (i : Fin m) (j : Fin 2) : E :=
  aeval ![cut z i.succ (g.xSlot i), cut z i.succ (g.ySlot i)] (pderiv j H)

private theorem gate_sample_X (i : Fin m) :
    g.gateRows H z i (outX i) = g.outputPartial H z i 0 := by
  rw [gateRows, Matrix.of_apply, Pi.sub_apply,
    Slot.deriv_x _ _ _ _ (outX_ne_outY i i),
    Slot.deriv_other _ _ _ _ (v := outX i) (g.before_inX i).ne_outX (g.before_inY i).ne_outX,
    sub_zero, value_outX, value_outY]
  rfl

private theorem gate_sample_Y (i : Fin m) :
    g.gateRows H z i (outY i) = g.outputPartial H z i 1 := by
  rw [gateRows, Matrix.of_apply, Pi.sub_apply,
    Slot.deriv_y _ _ _ _ (outX_ne_outY i i),
    Slot.deriv_other _ _ _ _ (v := outY i) (g.before_inX i).ne_outY (g.before_inY i).ne_outY,
    sub_zero, value_outX, value_outY]
  rfl

private theorem sample_support (s : Fin m → Bool) (i : Fin m) (v : Vertex a b m)
    (hn : g.gateRows H z i (outputPerm s v) ≠ 0) :
    v = outX i ∨ v = outY i ∨ rank' Fin.val v < i.val + 1 := by
  by_cases he : outputPerm s v = outX i ∨ outputPerm s v = outY i
  · have hx := (outputPerm (a:=a) (b:=b) s).injective.eq_iff (a := v) (b := outX i)
    have hy := (outputPerm (a:=a) (b:=b) s).injective.eq_iff (a := v) (b := outY i)
    cases h : s i <;> simp only [outputPerm_outX, outputPerm_outY, h,
      Bool.false_eq_true, ↓reduceIte] at hx hy
    · exact he.elim (fun e => .inr (.inl (hy.mp e))) (fun e => .inl (hx.mp e))
    · exact he.elim (fun e => .inl (hx.mp e)) (fun e => .inr (.inl (hy.mp e)))
  obtain ⟨hx,hy⟩ := not_or.mp he
  have h : outputPerm s v = g.inX i ∨ outputPerm s v = g.inY i := by
    by_contra! h
    apply hn
    rw [gateRows, Matrix.of_apply, Pi.sub_apply, Slot.deriv_other _ _ _ _ (Ne.symm hx) (Ne.symm hy),
      Slot.deriv_other _ _ _ _ (Ne.symm h.1) (Ne.symm h.2), sub_self]
  right
  right
  rw [← rank_outputPerm Fin.val s v]
  apply Before.rank_lt (e := Equiv.refl _)
  rcases h with h | h
  · rw [Equiv.refl_apply, h]
    exact g.before_inX i
  · rw [Equiv.refl_apply, h]
    exact g.before_inY i

private def freeRows (e : Equiv.Perm (Vertex a b m)) (E : Type) [Field E] :
    Matrix (Fin (dim a b m)) (Vertex a b m) E :=
  Matrix.of fun j v => if v = e (Sum.inr j) then 1 else 0

/-- True keeps X free and uses the Y partial. False reverses the roles. -/
private theorem sample_det_sq (s : Fin m → Bool) :
    ((g.gateRows H z).fromRows (freeRows (outputPerm s) E)).det ^ 2 =
      (∏ i, g.outputPartial H z i (if s i then 1 else 0)) ^ 2 := by
  have he := SweepDet.det_sq_of_cases (g.gateRows H z) (freeRows (outputPerm s) E)
    (outputPerm s) Fin.val (g.sample_support H z s) (fun _ _ => rfl) (by
      intro i v h
      left
      by_contra hn
      exact h (ite_eq_right (fun he => hn ((outputPerm s).injective he))))
  rw [he]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change g.gateRows H z i (outputPerm s (outY i)) *
    (if outputPerm s (outX i) = outputPerm s (outX i) then 1 else 0) = _
  rw [ite_eq_left rfl, mul_one, outputPerm_outY]
  cases h : s i
  · exact g.gate_sample_X H z i
  · exact g.gate_sample_Y H z i

theorem normalizer_sq :
    g.normalizer H z ^ 2 = (∏ i, g.outputPartial H z i 1) ^ 2 := by
  have ho : outputPerm (a:=a) (b:=b) (fun _ : Fin m => true) = Equiv.refl _ := by
    ext v
    rcases vertex_cases v with ⟨j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> simp
  have he := g.sample_det_sq H z (fun _ => true)
  rw [ho] at he
  exact he

variable {H z}

theorem normalizer_ne_zero [CharZero k] (hH : ∀ i, H.degreeOf i ≠ 0)
    (hc : g.CutCompatible H z) (hp : AlgebraicIndependent k (g.cutProjection z)) :
    g.normalizer H z ≠ 0 := by
  have hn : (∏ i, g.outputPartial H z i 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => g.slot_derivative_ne_zero hH hc hp i.succ i 1
  intro he
  apply pow_ne_zero 2 hn
  rw [← g.normalizer_sq, he, zero_pow (by decide : 2 ≠ 0)]


private theorem freeRows_jac (D : Fin (dim a b m) → Derivation k E E)
    (e : Equiv.Perm (Vertex a b m)) :
    g.vertexJac z D * (freeRows e E)ᵀ =
      Matrix.of fun i j => D i (g.value z (e (Sum.inr j))) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e (Sum.inr j))]
  · simp [vertexJac, freeRows]
  · intro v _ hv
    simp [freeRows, hv]
  · simp

variable {O : ValuationSubring E}

theorem value_mem (hz : ∀ v, z v ∈ O) (v : Vertex a b m) :
    g.value z v ∈ O := by
  rcases vertex_cases v with ⟨j,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · rw [value_start]; exact hz _
  · rw [value_outX]; exact hz _
  · rw [value_outY]; exact hz _

variable [IsDiscreteValuationRing O] {D : Fin (dim a b m) → Derivation k E E} {d : ℤ}

/-- The chosen partials record the determinant of the equations together
with an integral tuple of free coordinates. Maximality bounds its weight. -/
theorem outputPartial_sum_le (hc : g.CutCompatible H z)
    (hd : (Matrix.of fun i j => D i (g.frame z j)) = 1)
    (hmax : LogOrder.Maximum O D d) (hz : ∀ v, z v ∈ O)
    (q : Fin m → Fin 2) (hq : ∀ i, g.outputPartial H z i (q i) ≠ 0) :
    (∑ i, w O (g.outputPartial H z i (q i))) ≤ w O (g.normalizer H z) + d := by
  let s (i : Fin m) : Bool := decide (q i = 1)
  have hs (i : Fin m) : (if s i then (1 : Fin 2) else 0) = q i := by
    unfold s
    generalize q i = t
    fin_cases t <;> decide
  let e := outputPerm (a:=a) (b:=b) s
  let u : Fin (dim a b m) → O :=
    fun j => ⟨g.value z (e (.inr j)), g.value_mem hz _⟩
  have he : (g.normalizer H z * LogOrder.J D u)^2 =
      (∏ i, g.outputPartial H z i (q i))^2 := by
    have h := g.sample_det_sq H z s
    rw [g.det_stack hc D hd, g.freeRows_jac] at h
    simp only [hs] at h
    exact h
  have hn : g.normalizer H z * LogOrder.J D u ≠ 0 := by
    intro hn
    have hprod : (∏ i, g.outputPartial H z i (q i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hq i
    apply pow_ne_zero 2 hprod
    rw [← he, hn, zero_pow (by decide : 2 ≠ 0)]
  obtain ⟨hN,hJ⟩ := mul_ne_zero_iff.mp hn
  have hw := congrArg (w O) he
  rw [w_pow, w_pow, w_mul O hN hJ, w_prod O _ _ (fun i _ => hq i)] at hw
  have hj := hmax.dominates u hJ
  norm_num only [Nat.cast_ofNat] at hw
  omega

theorem normalizer_nonneg_of_weight_zero (hc : g.CutCompatible H z)
    (hd : (Matrix.of fun i j => D i (g.frame z j)) = 1)
    (hmax : LogOrder.Maximum O D d) (hz : ∀ v, z v ∈ O)
    (hs : ∀ i, ∃ j, g.outputPartial H z i j ≠ 0 ∧ w O (g.outputPartial H z i j) = 0) :
    0 ≤ w O (g.normalizer H z) + d := by
  choose q hn hw using hs
  simpa only [hw, Finset.sum_const_zero] using g.outputPartial_sum_le hc hd hmax hz q hn

/-- One unit partial per output pair suffices, with the choice allowed to
vary from gate to gate. -/
theorem normalizer_nonneg_of_smooth (hc : g.CutCompatible H z)
    (hd : (Matrix.of fun i j => D i (g.frame z j)) = 1)
    (hmax : LogOrder.Maximum O D d) (hz : ∀ v, z v ∈ O)
    (hs : ∀ i : Fin m, ∃ j : Fin 2, O.valuation
      (aeval ![cut z i.succ (g.xSlot i), cut z i.succ (g.ySlot i)] (pderiv j H)) = 1) :
    0 ≤ w O (g.normalizer H z) + d := by
  apply g.normalizer_nonneg_of_weight_zero hc hd hmax hz
  intro i
  obtain ⟨j,hj⟩ := hs i
  change O.valuation (g.outputPartial H z i j) = 1 at hj
  have hn : g.outputPartial H z i j ≠ 0 := O.valuation.ne_zero_iff.mp (hj ▸ one_ne_zero)
  exact ⟨j, hn, (w_eq_zero_iff O hn).mpr hj⟩

end ER.Program
