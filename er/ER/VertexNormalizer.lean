import ER.VertexProjection
import ER.ChronoWeights
import ER.GateSample

/-!
# Normalizer for a vertex trajectory

The initial vertices and the horizontal outputs form the sampled projection.
In chronological order its complementary pivots are exactly the vertical
partials at the output pairs, with a separate polynomial at each gate.
-/
namespace ER.Program

open MvPolynomial DiscreteOrder

variable {a b m : ℕ} (g : Program a b m)
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem vertex_normalizer_sq (F : Fin m → MvPolynomial (Fin 2) k) (x : Vertex a b m → E) :
    g.normalizerAt F (g.trajectory x) ^ 2 =
      (∏ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (F i))) ^ 2 := by
  have he := SweepDet.det_sq_of_cases (g.gateRowsAt F (g.trajectory x))
    (sample a b m E) (Equiv.refl _) Fin.val
    (fun i => g.chrono_gate_support (F i) (g.trajectory x) false i)
    (fun _ _ => rfl) (by
      intro i v h
      left
      by_contra hn
      exact h (ite_eq_right hn))
  rw [normalizerAt,he]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change g.gateRows (F i) (g.trajectory x) i (outY i) *
    (if (outX i : Vertex a b m) = outX i then 1 else 0) = _
  rw [ite_eq_left rfl, mul_one, gateRows, Matrix.of_apply, Pi.sub_apply,
    Slot.deriv_y _ _ _ _ (outX_ne_outY i i),
    Slot.deriv_other _ _ _ _ (v := outY i) (g.before_inX i).ne_outY (g.before_inY i).ne_outY,
    sub_zero, value_trajectory]

variable {F : Fin m → MvPolynomial (Fin 2) k} {x : Vertex a b m → E}

theorem vertex_normalizer_ne_zero
    (hy : ∀ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (F i)) ≠ 0) :
    g.normalizerAt F (g.trajectory x) ≠ 0 := by
  intro he
  have hn : (∏ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (F i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hy i)
  apply pow_ne_zero 2 hn
  rw [← g.vertex_normalizer_sq, he, sq, zero_mul]

theorem vertex_normalizer_unit {O : ValuationSubring E} [IsDiscreteValuationRing O]
    (hy : ∀ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (F i)) ≠ 0)
    (hw : ∀ i, w O (aeval ![x (outX i),x (outY i)] (pderiv 1 (F i))) = 0) :
    w O (g.normalizerAt F (g.trajectory x)) = 0 := by
  have he := congrArg (w O) (g.vertex_normalizer_sq F x)
  rw [w_pow, w_pow, w_prod O _ _ (fun i _ => hy i)] at he
  simpa [hw] using he

end ER.Program
