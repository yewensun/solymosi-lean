import ER.CrossWeights
import ER.LogSlope

/-!
# Reducing the global pluricanonical test to integral slot charges

The two logarithmic sweeps use the largest possible slopes at each slot.
A polynomial multiplier M and a positive integer n specify the section
of the 2n-th pluricanonical bundle.
-/

noncomputable section
namespace ER.Program

open Matrix MvPolynomial DiscreteOrder LogOrder AbsoluteFrame

variable {k E : Type} [Field k] [Field E] [Algebra k E]
variable {a b m : ℕ} {g : Program a b m}
variable {H M : MvPolynomial (Fin 2) k} {z : Fin (size a b m) → E}
variable {O : ValuationSubring E} [IsDiscreteValuationRing O]

structure FullRate (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (H : MvPolynomial (Fin 2) k) (x : Fin 2 → E) (u : Rate)  : Prop extends Realized O H x u where
  hi : AlgebraicIndependent k x
  mx : Slope.Maximal (k := k) O x 0 u.α
  my : Slope.Maximal (k := k) O x 1 u.β

theorem eval_ne_of_indep {x : Fin 2 → E} (hx : AlgebraicIndependent k x)
    {P : MvPolynomial (Fin 2) k} (hp : P ≠ 0) : aeval x P ≠ 0 := by
  intro h
  exact hp (hx (h.trans (map_zero (aeval x)).symm))

theorem exists_fullRate [CharZero k] {n : ℕ} {D : Fin n → Derivation k E E}
    {d : ℤ} (hd : Maximum O D d) {y : Fin n → E} (hy : IsTranscendenceBasis k y)
    (hH : ∀ i, H.degreeOf i ≠ 0) {x : Fin 2 → E} (hx : AlgebraicIndependent k x) :
    ∃ u, FullRate O H x u := by
  obtain ⟨α,hα⟩ := Slope.exists_maximal hd hy hx 0
  obtain ⟨β,hβ⟩ := Slope.exists_maximal hd hy hx 1
  have hlog (j : Fin 2) (t : ℤ) (ht : Slope.Maximal (k := k) O x j t) :
      ∃ P : MvPolynomial (Fin 2) k, aeval x (pderiv j P) / aeval x P ≠ 0 ∧
        w O (aeval x (pderiv j P) / aeval x P) = t := by
    obtain ⟨P,hp,he⟩ := ht.attained
    have hP : P ≠ 0 := fun eq => hp (by rw [eq, map_zero])
    exact ⟨P,div_ne_zero (eval_ne_of_indep hx hp) (eval_ne_of_indep hx hP),he⟩
  refine ⟨⟨_,_,α,β⟩,⟨⟨?_,?_,rfl,rfl,hlog 0 α hα,hlog 1 β hβ⟩,hx,hα,hβ⟩⟩
  · exact eval_ne_of_indep hx (pderiv_ne_zero_of_degreeOf (hH 0))
  · exact eval_ne_of_indep hx (pderiv_ne_zero_of_degreeOf (hH 1))

def charge (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (M : MvPolynomial (Fin 2) k) (n : ℕ)
    (x y : Fin 2 → E) (u v : Rate) : ℤ :=
  n * u.cost v - (w O (aeval x M) + w O (aeval y M))

def gridCharge (g : Program a b m) (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (M : MvPolynomial (Fin 2) k) (n : ℕ)
    (z : Fin (size a b m) → E) (u : Fin m → Bool → Rate) (i : Fin m) : ℤ :=
  charge O M n (g.pairAt z i true) (g.pairAt z i false) (u i true) (u i false)

def Sufficient (g : Program a b m) (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (M : MvPolynomial (Fin 2) k) (n : ℕ)
    (z : Fin (size a b m) → E) (u : Fin m → Bool → Rate) : Prop :=
  let total := ∑ i, g.gridCharge O M n z u i
  (2 * (n : ℤ) ≤ total ∧ ((∃ j, 0 < w O (z j)) → 2 * (n : ℤ) < total)) ∨
  ((∀ j, z j ∈ O) ∧ (∀ i, (u i false).A = 0 ∨ (u i false).B = 0))

def Charged (g : Program a b m) (H M : MvPolynomial (Fin 2) k) (n : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (x : Fin (size a b m) → K),
    g.CutCompatible H x → AlgebraicIndependent k (g.cutProjection x) →
    ∀ (V : ValuationSubring K) [IsDiscreteValuationRing V], OverPins k x V →
      ∀ u : Fin m → Bool → Rate, (∀ i t, FullRate V H (g.pairAt x i t) (u i t)) →
        g.Sufficient V M n x u

def multiplier (g : Program a b m) (M : MvPolynomial (Fin 2) k)
    (z : Fin (size a b m) → E) : E :=
  ∏ i, aeval (g.pairAt z i true) M * aeval (g.pairAt z i false) M

theorem multiplier_ne_zero (hM : M ≠ 0)
    (hi : ∀ i t, AlgebraicIndependent k (g.pairAt z i t)) :
    g.multiplier M z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _ => mul_ne_zero
    (eval_ne_of_indep (hi i true) hM) (eval_ne_of_indep (hi i false) hM))

theorem sum_charge (hM : M ≠ 0)
    (hi : ∀ i t, AlgebraicIndependent k (g.pairAt z i t))
    (O : ValuationSubring E) [IsDiscreteValuationRing O] (n : ℕ) (u : Fin m → Bool → Rate) :
    (∑ i, g.gridCharge O M n z u i) =
      (n : ℤ) * (∑ i, (u i true).cost (u i false)) - w O (g.multiplier M z) := by
  have h i t := eval_ne_of_indep (hi i t) hM
  unfold multiplier
  rw [w_prod O _ _ (fun i _ => mul_ne_zero (h i true) (h i false))]
  simp only [gridCharge, charge, Finset.sum_sub_distrib, Finset.mul_sum, w_mul O (h _ _) (h _ _)]

end ER.Program
