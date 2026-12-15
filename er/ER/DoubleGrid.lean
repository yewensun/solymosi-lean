import ER.DoubleSlot
import ER.DoubleWeights
import ER.DoublePolynomial
import ER.LevelGenerators

/-!
# Two binomial factors on a square

When the variation is nonzero, the two chronological determinants see
the full sum of absolute weights. At zero variation the crossed sweeps
detect a root on both sides of a gate. In the remaining unit chart one
partial is a unit in each outgoing pair. All three estimates test the
same multiplier and require strict vanishing at poles of the levels.
-/
namespace ER.TwoRoot
open MvPolynomial DiscreteOrder Rect

variable {k E : Type} [Field k] [Field E] [Algebra k E] [CharZero k]
variable {N : ℕ} [NeZero N] {a b d m n : ℕ} {c f : k}
  {z : Fin (Size N) → E} {O : ValuationSubring E} [IsDiscreteValuationRing O]

theorem Data.chrono (h : Data a b d m n c f) (hk : ∀ t : k, algebraMap k E t ∈ O)
    (hi : ∀ i t, AlgebraicIndependent k ((program N).pairAt z i t)) :
    ∃ C : Fin (N^2) → Bool → ℤ,
      (∀ i t, (program N).ChronoAttained (initial a b d m n c f) z O t i (C i t)) ∧
      variation O b d z ≤ (∑ i, (C i true + C i false)) -
        w O ((program N).multiplier (multiplier a b d m n c f) z) := by
  let g := program N
  let H := initial a b d m n c f
  let M := multiplier a b d m n c f
  have he (i : Fin (N^2)) (t : Bool) : ∃ C : ℤ, g.ChronoAttained H z O t i C ∧
      w O (aeval (g.pairAt z i t) M) + |w O (ratio b d (g.pairAt z i t))| ≤ C := by
    obtain ⟨P,hp,hle⟩ := h.log_ratio hk (hi i t)
    exact ⟨_,⟨P,hp,rfl⟩,hle⟩
  choose C hc hl using he
  refine ⟨C,hc,?_⟩
  have hn (i : Fin (N^2)) (t : Bool) : aeval (g.pairAt z i t) M ≠ 0 :=
    Program.eval_ne_of_indep (hi i t) h.multiplier_ne_zero
  rw [le_sub_iff_add_le, Program.multiplier, w_prod O _ _
    (fun i _ => mul_ne_zero (hn i true) (hn i false)), variation, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [w_mul O (hn i true) (hn i false)]
  exact by linarith only [hl i true,hl i false]

theorem Data.charged (h : Data a b d m n c f) (N : ℕ) [NeZero N] :
    (program N).LevelCharged (initial a b d m n c f) (multiplier a b d m n c f) := by
  intro L _ _ z hc hp V _ ho u hu
  have hk : ∀ t : k, algebraMap k L t ∈ V :=
    fun t => ho _ ((Program.boundaryField k z).algebraMap_mem t)
  by_cases hD : variation V b d z = 0
  · obtain ⟨hz,hw⟩ := h.variation_zero hc hp ho hD
    rcases h.depth_or_units hc hp ho hD with hdepth | hunit
    · left
      left
      constructor
      · rw [Nat.cast_one, mul_one]
        exact hdepth.trans (Finset.sum_le_sum (fun i _ =>
          h.gridCharge_le hk hu i (hw i true).1 (hw i false).1))
      · rintro ⟨i,hi⟩
        exact (not_lt_of_ge (h.variation_low hc hp ho (by omega) i true) hi).elim
    · apply Program.LevelSufficient.integral ho hz
      intro i
      exact .inl (h.partial_unit hk (hu i false) (hw i false).1 (hw i false).2.1
        (hunit i false).1 (hunit i false).2)
  · right
    obtain ⟨C,hC,hle⟩ := h.chrono hk (fun i t => (hu i t).hi)
    refine ⟨C,hC,(h.variation_two hc hp ho hD).trans hle,?_⟩
    rintro ⟨i,hi⟩
    have hh : ¬ variation V b d z < 4 :=
      fun hlt => not_lt_of_ge (h.variation_low hc hp ho hlt i true) hi
    exact lt_of_lt_of_le (by omega) hle

theorem Data.boundaryGT [IsAlgClosed k] (h : Data a b d m n c f)
    (strict : StrictAbsoluteGT) (N : ℕ) [NeZero N] :
    (program N).BoundaryGT (initial a b d m n c f) :=
  Rect.boundary_of_level_charged strict h.degree h.multiplier_ne_zero (h.charged N)

end ER.TwoRoot
