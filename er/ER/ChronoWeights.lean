import ER.ChronoBlock
import ER.ChronoFactor

/-!
# Pole bounds for chronological sweeps

Both orientations are available on every program. The determinant
calculation permits a different equation at each gate. Its specialization
to a fixed equation uses the usual normalizer.
-/

noncomputable section
namespace ER.Program
open Matrix MvPolynomial DiscreteOrder LogOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E] {a b m : ℕ}
variable (g : Program a b m) (F : Fin m → MvPolynomial (Fin 2) k)
variable (z : Fin (size a b m) → E)

def gateRowsAt : Matrix (Fin m) (Vertex a b m) E :=
  Matrix.of fun i => g.gateRows (F i) z i

def normalizerAt : E :=
  ((g.gateRowsAt F z).fromRows (sample a b m E)).det

theorem chrono_det_sq (dir : Bool) (P : Fin m → MvPolynomial (Fin 2) k) :
    ((g.gateRowsAt F z).fromRows (g.chronoRows z dir P)).det ^ 2 =
      (∏ i, g.chronoFactor (F i) z dir i (P i)) ^ 2 := by
  have he := SweepDet.det_sq_of_pairs (g.gateRowsAt F z) (g.chronoRows z dir P)
    (g.chronoPerm dir) (chronoRank dir)
    (fun i => g.chrono_gate_support (F i) z dir i)
    (g.chronoRows_left z dir P)
    (fun i v h => or_assoc.mp (.inl (g.chrono_log_support z dir P i v h)))
  rw [he, ← Finset.prod_pow, ← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun i _ => g.chrono_pivot_sq (F i) z dir P i)

variable {F z}
variable {D : Fin (dim a b m) → Derivation k E E}

theorem det_stackAt
    (hl : ∀ i, aeval (g.pairAt z i false) (F i) = aeval (g.pairAt z i true) (F i))
    (hD : (Matrix.of fun i j => D i (g.frame z j)) = 1)
    (B : Matrix (Fin (dim a b m)) (Vertex a b m) E) :
    ((g.gateRowsAt F z).fromRows B).det =
      g.normalizerAt F z * (g.vertexJac z D * Bᵀ).det := by
  have h : g.vertexJac z D * (g.gateRowsAt F z)ᵀ = 0 := by
    ext i j
    exact Slot.sum_deriv_sub (D i) (z := g.value z) (H := F j) (G := F j)
      (x := outX j) (y := outY j) (x' := g.inX j) (y' := g.inY j) (hl j)
  have eq := ResidueDet.stacked_exact (g.gateRowsAt F z) (g.vertexJac z D)
    B (sample a b m E) (Equiv.refl _) h
  rw [g.jac_sample D hD, det_one, mul_one] at eq
  exact eq

variable {g} {O : ValuationSubring E} [IsDiscreteValuationRing O] {d : ℤ}
variable {dir : Bool} {H : MvPolynomial (Fin 2) k}

theorem chrono_sum_le_at
    (hl : ∀ i, aeval (g.pairAt z i false) (F i) = aeval (g.pairAt z i true) (F i))
    (hf : ∀ j, g.value z (g.finish j) = cut z (Fin.last m) j)
    (hD : (Matrix.of fun i j => D i (g.frame z j)) = 1)
    (hd : Maximum O D d) (hb : OverPins k z O) {C : Fin m → ℤ}
    (hC : ∀ i, g.ChronoAttained (F i) z O dir i (C i)) :
    ∑ i, C i ≤ w O (g.normalizerAt F z) + d + 1 := by
  choose P hn hw using hC
  have eq := g.chrono_det_sq F z dir P
  rw [g.det_stackAt hl hD] at eq
  have hp : (∏ i, g.chronoFactor (F i) z dir i (P i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  have hne : g.normalizerAt F z * (g.vertexJac z D * (g.chronoRows z dir P)ᵀ).det ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at eq
    exact pow_ne_zero 2 hp eq.symm
  obtain ⟨n1,n2⟩ := mul_ne_zero_iff.mp hne
  have t := g.w_det_jac_chronoRows_le dir P hd hf hb n2
  have e := congrArg (w O) eq
  rw [w_pow, w_pow, w_mul O n1 n2, w_prod O _ _ (fun i _ => hn i)] at e
  simp only [hw, Nat.cast_ofNat] at e
  omega

/-- With a fixed gate equation, false uses all output pairs chronologically,
and true uses all input pairs in reverse chronological order. -/
theorem chrono_sum_le (hc : g.CutCompatible H z)
    (hD : (Matrix.of fun i j => D i (g.frame z j)) = 1)
    (hd : Maximum O D d) (hb : OverPins k z O) {C : Fin m → ℤ}
    (hC : ∀ i, g.ChronoAttained H z O dir i (C i)) :
    ∑ i, C i ≤ w O (g.normalizer H z) + d + 1 := by
  refine chrono_sum_le_at (F := fun _ => H) ?_ (g.value_finish hc) hD hd hb hC
  intro i
  rw [g.pairAt_eq hc, g.pairAt_eq hc]
  exact (hc i).2.symm

end ER.Program
