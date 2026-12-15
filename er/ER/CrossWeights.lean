import ER.CrossDet
import ER.GateSample

/-!
# Pole orders supplied by the two sweeps
The product is computed with the ordinary determinant. Squaring only
removes the signs of the selected pivots.
-/

noncomputable section
namespace ER.Program
open DiscreteOrder Matrix MvPolynomial LogOrder

variable {k E : Type} [Field k] [Field E] [Algebra k E] {a b m : ℕ}
variable {H : MvPolynomial (Fin 2) k} {z : Fin (size a b m) → E}
variable {g : Program a b m} {dir : Bool} {r : Fin m → ℕ}
variable {O : ValuationSubring E} [IsDiscreteValuationRing O]
variable {D : Fin (dim a b m) → Derivation k E E} {d : ℤ}

theorem Ordered.sweep_sum_le (ho : g.Ordered dir r)
    (hc : g.CutCompatible H z) (hD : (Matrix.of fun i j => D i (g.frame z j)) = 1)
    (hd : Maximum O D d) (hb : OverPins k z O)
    (s : Fin m → Bool) (P : Fin m → MvPolynomial (Fin 2) k)
    (hf : ∀ i, g.crossFactor H z dir i (s i) (P i) ≠ 0) :
    (∑ i, w O (g.crossFactor H z dir i (s i) (P i))) ≤ w O (g.normalizer H z) + d + 1 := by
  have eq := ho.cross_det_sq H z s P
  rw [g.det_stack hc D hD] at eq
  have hf' : (∏ i, g.crossFactor H z dir i (s i) (P i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)
  have nn : g.normalizer H z * (g.vertexJac z D * (g.crossRows z dir s P)ᵀ).det ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at eq
    exact pow_ne_zero 2 hf' eq.symm
  obtain ⟨n1,n2⟩ := mul_ne_zero_iff.mp nn
  have t := g.w_det_jac_crossRows_le dir s P hd hc hb n2
  have e := congrArg (w O) eq
  rw [w_pow, w_pow, w_mul O n1 n2, w_prod O _ _ (fun i _ => hf i)] at e
  norm_num at e
  omega

/-- One gate, optimized separately before multiplying its contribution. -/
def Attained (g : Program a b m) (H : MvPolynomial (Fin 2) k)
    (z : Fin (size a b m) → E) (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (dir : Bool) (i : Fin m) (c : ℤ) : Prop :=
  ∃ (t : Bool) (P : MvPolynomial (Fin 2) k), g.crossFactor H z dir i t P ≠ 0 ∧
    w O (g.crossFactor H z dir i t P) = c

theorem Ordered.sum_le (ho : g.Ordered dir r)
    (hc : g.CutCompatible H z) (hD : (Matrix.of fun i j => D i (g.frame z j)) = 1)
    (hd : Maximum O D d) (hb : OverPins k z O) {C : Fin m → ℤ}
    (hC : ∀ i, g.Attained H z O dir i (C i)) :
    ∑ i, C i ≤ w O (g.normalizer H z) + d + 1 := by
  choose s P hn hw using hC
  simpa only [hw] using ho.sweep_sum_le hc hD hd hb s P hn

/-- Data for testing possible poles on a slot of the grid.
A and B are the weights of the two partials. The remaining fields
are weights of logarithmic derivatives. -/
structure Rate where
  A : ℤ
  B : ℤ
  α : ℤ
  β : ℤ

def Rate.forward (x y : Rate) := max (x.α + y.B) (y.β + x.A)

def Rate.cost (x y : Rate) := x.forward y + y.forward x

structure Realized (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (H : MvPolynomial (Fin 2) k) (x : Fin 2 → E) (u : Rate) : Prop where
  nx : aeval x (pderiv 0 H) ≠ 0
  ny : aeval x (pderiv 1 H) ≠ 0
  wx : w O (aeval x (pderiv 0 H)) = u.A
  wy : w O (aeval x (pderiv 1 H)) = u.B
  lx : ∃ P : MvPolynomial (Fin 2) k,
    aeval x (pderiv 0 P) / aeval x P ≠ 0 ∧ w O (aeval x (pderiv 0 P) / aeval x P) = u.α
  ly : ∃ P : MvPolynomial (Fin 2) k,
    aeval x (pderiv 1 P) / aeval x P ≠ 0 ∧ w O (aeval x (pderiv 1 P) / aeval x P) = u.β

theorem Realized.attained {i : Fin m} {x y : Rate}
    (hx : Realized O H (g.pairAt z i dir) x)
    (hy : Realized O H (g.pairAt z i (!dir)) y) :
    g.Attained H z O dir i (x.forward y) := by
  unfold Rate.forward
  rcases le_total (x.α + y.B) (y.β + x.A) with he | he
  · obtain ⟨P,hn,hw⟩ := hy.ly
    refine ⟨false,P,mul_ne_zero hx.nx hn,?_⟩
    simp only [crossFactor, Bool.false_eq_true, ↓reduceIte, w_mul O hx.nx hn, hw, hx.wx,
      max_eq_right he]
    exact add_comm _ _
  · obtain ⟨P,hn,hw⟩ := hx.lx
    refine ⟨true,P,mul_ne_zero hy.ny hn,?_⟩
    simp only [crossFactor, ↓reduceIte, w_mul O hy.ny hn, hw, hy.wy, max_eq_left he]
    exact add_comm _ _

theorem cost_sum_le (hord : ∀ dir, ∃ r, g.Ordered dir r)
    (hc : g.CutCompatible H z) (hD : (Matrix.of fun i j => D i (g.frame z j)) = 1)
    (hd : Maximum O D d) (hb : OverPins k z O) {u : Fin m → Bool → Rate}
    (hu : ∀ i t, Realized O H (g.pairAt z i t) (u i t)) :
    ∑ i, (u i true).cost (u i false) ≤ 2 * (w O (g.normalizer H z) + d + 1) := by
  obtain ⟨r,hr⟩ := hord true
  obtain ⟨s,hs⟩ := hord false
  simp only [Rate.cost, Finset.sum_add_distrib, two_mul]
  exact add_le_add (hr.sum_le hc hD hd hb (fun i => (hu i true).attained (hu i false)))
    (hs.sum_le hc hD hd hb (fun i => (hu i false).attained (hu i true)))

end ER.Program
