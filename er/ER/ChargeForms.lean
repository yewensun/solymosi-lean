import ER.GridCharge
import ER.SlotResidue

/-!
# The charged section

Divide the product of the multipliers by the sampling determinant to
the power 2n. The resulting coefficient is a pluricanonical form whose
valuation is controlled by the two sweeps and the integral chart.
-/

namespace ER.Program
open Matrix MvPolynomial DiscreteOrder LogOrder AbsoluteFrame

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {a b m n : ℕ} {g : Program a b m}
variable {H M : MvPolynomial (Fin 2) k} {z : Fin (size a b m) → E}
variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
variable {D : Fin (dim a b m) → Derivation k E E} {d : ℤ}

omit [IsDiscreteValuationRing O] in
theorem multiplier_mem (hb : OverPins k z O) (hz : ∀ j, z j ∈ O)
    (g : Program a b m) (M : MvPolynomial (Fin 2) k) : g.multiplier M z ∈ O := by
  have hk : ∀ c : k, algebraMap k E c ∈ O := fun c =>
    hb _ ((boundaryField k z).algebraMap_mem c)
  let := SlotResidue.constants hk
  have := SlotResidue.tower hk
  have hi (i : Fin m) (t : Bool) (j : Fin 2) : g.pairAt z i t j ∈ O := by
    fin_cases j <;> exact g.value_mem hz _
  exact prod_mem fun i _ => mul_mem (SlotResidue.aeval_mem (hi i true) M)
    (SlotResidue.aeval_mem (hi i false) M)

theorem smooth_of_rates {u : Fin m → Bool → Rate}
    (hc : g.CutCompatible H z) (hD : (Matrix.of fun i j => D i (g.frame z j)) = 1)
    (hd : Maximum O D d) (hu : ∀ i t, FullRate O H (g.pairAt z i t) (u i t))
    (hz : ∀ j, z j ∈ O) (hs : ∀ i, (u i false).A = 0 ∨ (u i false).B = 0) :
    0 ≤ w O (g.normalizer H z) + d := by
  apply g.normalizer_nonneg_of_weight_zero hc hD hd hz
  intro i
  have h := (hu i false).toRealized
  rw [g.pairAt_eq hc] at h
  rcases hs i with h1 | h2
  · exact ⟨0,h.nx,h.wx.trans h1⟩
  · exact ⟨1,h.ny,h.wy.trans h2⟩

private theorem arith {m N C n d : ℤ} (hn : 0 ≤ n)
    (h : C ≤ 2 * (N + d + 1)) :
    (2*n ≤ n*C-m → m-2*n*N ≤ 2*n*d) ∧
    (2*n < n*C-m → m-2*n*N < 2*n*d) := by
  have hh := mul_le_mul_of_nonneg_left h hn
  constructor <;> intro h' <;> linarith

theorem Sufficient.estimate {u : Fin m → Bool → Rate}
    (hs : g.Sufficient O M n z u) (hM : M ≠ 0)
    (hord : ∀ dir, ∃ r, g.Ordered dir r) (hc : g.CutCompatible H z)
    (hD : (Matrix.of fun i j => D i (g.frame z j)) = 1)
    (hd : Maximum O D d) (hb : OverPins k z O)
    (hu : ∀ i t, FullRate O H (g.pairAt z i t) (u i t)) :
    let m := w O (g.multiplier M z)
    let N := w O (g.normalizer H z)
    m - 2*n*N ≤ 2*n*d ∧ ((∃ j, 0 < w O (z j)) → m - 2*n*N < 2*n*d) := by
  have hsum := cost_sum_le hord hc hD hd hb (fun i t => (hu i t).toRealized)
  unfold Sufficient at hs
  rw [sum_charge hM (fun i t => (hu i t).hi)] at hs
  rcases hs with ⟨hl,he⟩ | ⟨hz,ho⟩
  · have hh := arith (m := w O (g.multiplier M z)) (Int.natCast_nonneg n) hsum
    exact ⟨hh.1 hl, fun h => hh.2 (he h)⟩
  · have hh := smooth_of_rates hc hD hd hu hz ho
    have h1 := (w_nonpos_iff O _).mpr (multiplier_mem hb hz g M)
    refine ⟨?_,?_⟩
    · have := mul_nonneg (show 0 ≤ 2 * (n : ℤ) by positivity) hh
      linarith
    · rintro ⟨j,hj⟩
      exact (not_lt_of_ge ((w_nonpos_iff O _).mpr (hz j)) hj).elim

theorem Charged.absolute [CharZero k] (h : g.Charged H M n)
    (hord : ∀ dir, ∃ r, g.Ordered dir r) (hH : ∀ i, H.degreeOf i ≠ 0)
    (hM : M ≠ 0) (hn : 0 < n) : g.AbsoluteForms H := by
  intro K _ _ z hc hp ht D hD
  have hz := g.frame_basis (hH 1) hc hp ht
  have hi := g.pairAt_independent (hH 1) hc hp
  have hm := multiplier_ne_zero hM hi
  have hN := g.normalizer_ne_zero hH hc hp
  have hn' : 0 < 2*n := by omega
  have hN' := pow_ne_zero (2*n) hN
  refine ⟨2*n,g.multiplier M z / g.normalizer H z ^ (2*n),hn',div_ne_zero hm hN',?_⟩
  intro O hO hb _
  have hj : (FormFrame.jacobian D (g.frame z)).det ≠ 0 := by
    change (Matrix.of fun i j => D i (g.frame z j)).det ≠ 0
    rw [hD, det_one]
    exact one_ne_zero
  apply strictBound_of_maximum O D hj hn' (div_ne_zero hm hN') z
  intro d hd
  choose u hu using fun i t => exists_fullRate hd hz hH (hi i t)
  rw [w_div O hm hN', w_pow]
  push_cast
  exact (h K z hc hp O hb u hu).estimate hM hord hc hD hd hb hu

end ER.Program
