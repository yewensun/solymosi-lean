import ER.AltEstimate
import ER.AltValued
import Solymosi.AddWeights
import Solymosi.DoubleSumChrono
import Solymosi.LinearGTPoly

/-!
# The two orientations of a linear and a nonlinear summand

The slots on a path always read A + q(U). Which wire carries A changes
at every step. At each slot the two logarithmic minors use translated
coordinates, whose centers are allowed to depend on the valuation.
-/

noncomputable section
namespace ER.Alternating.Grid.Layout

open Program DiscreteOrder MvPolynomial Solymosi Solymosi.AddWeights

variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)
  {k E : Type} [Field k] [Field E] [Algebra k E]
  {q : Polynomial k} {x : Vertex a b m → E}
  {O : ValuationSubring E} [IsDiscreteValuationRing O]

def linearEq (q : Polynomial k) (i : Fin m) : MvPolynomial (Fin 2) k :=
  if (D.e i).val.1.2 % 2 = 0 then pairSum Polynomial.X q else pairSum q Polynomial.X

def linA (x : Vertex a b m → E) (i : Fin m) (t : Bool) :=
  D.extend x (D.slotPath i t,(D.e i).val.1.2)

def linU (x : Vertex a b m → E) (i : Fin m) (t : Bool) :=
  D.extend x (D.slotPath i t,(D.e i).val.1.2 + 1)

theorem linLabels (i : Fin m) (t : Bool) :
    (∃ v, D.v v = (D.slotPath i t,(D.e i).val.1.2)) ∧
    (∃ v, D.v v = (D.slotPath i t,(D.e i).val.1.2 + 1)) := by
  by_cases h : (D.e i).val.1.2 % 2 = 0
  · cases t
    · exact ⟨⟨outX i, by simp [slotPath,D.xOut,Grid.xOut,h]⟩,
        ⟨outY i, by simp [slotPath,D.yOut,Grid.yOut,h]⟩⟩
    · exact ⟨⟨D.g.inX i, by simp [slotPath,D.xIn,Grid.xIn,h]⟩,
        ⟨D.g.inY i, by simp [slotPath,D.yIn,Grid.yIn,h]⟩⟩
  · cases t
    · exact ⟨⟨outY i, by simp [slotPath,D.yOut,Grid.yOut,h]⟩,
        ⟨outX i, by simp [slotPath,D.xOut,Grid.xOut,h]⟩⟩
    · exact ⟨⟨D.g.inY i, by simp [slotPath,D.yIn,Grid.yIn,h]⟩,
        ⟨D.g.inX i, by simp [slotPath,D.xIn,Grid.xIn,h]⟩⟩

theorem linAt {P : E → Prop} (h : ∀ v, P (x v)) (i : Fin m) (t : Bool) :
    P (D.linA x i t) ∧ P (D.linU x i t) := by
  obtain ⟨⟨a,ha⟩,⟨u,hu⟩⟩ := D.linLabels i t
  rw [linA,linU,← ha,← hu,extend_v,extend_v]
  exact ⟨h a,h u⟩

theorem linPair (x : Vertex a b m → E) (i : Fin m) (t : Bool) :
    D.g.pairAt (D.g.trajectory x) i t =
      if (D.e i).val.1.2 % 2 = 0 then ![D.linA x i t,D.linU x i t]
      else ![D.linU x i t,D.linA x i t] :=
  D.pair_slot x i t

theorem linLevels (hx : ∀ i, aeval x (D.g.vertexPoly (D.linearEq q) i) = 0) (i : Fin m) :
    D.linA x i true + Polynomial.aeval (D.linU x i true) q =
    D.linA x i false + Polynomial.aeval (D.linU x i false) q := by
  have he := (D.g.vertex_levels hx i).symm
  by_cases h : (D.e i).val.1.2 % 2 = 0 <;>
    simpa only [linPair,linearEq,h,↓reduceIte,pairSum_aeval,Polynomial.aeval_X,add_comm] using he

def linMul (q : Polynomial k) (x : Vertex a b m → E) (i : Fin m) (t : Bool) : E :=
  Polynomial.aeval (D.linU x i t) (AddWeights.L q)

def linTotal (q : Polynomial k) (x : Vertex a b m → E) : E :=
  ∏ i, D.linMul q x i true * D.linMul q x i false

theorem linMul_ne [CharZero k] (hq : 2 ≤ q.natDegree) (ht : ∀ v, Transcendental k (x v))
    (i : Fin m) (t : Bool) : D.linMul q x i t ≠ 0 :=
  L_ne hq (D.linAt ht i t).2

theorem linTotal_ne [CharZero k] (hq : 2 ≤ q.natDegree) (ht : ∀ v, Transcendental k (x v)) :
    D.linTotal q x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (D.linMul_ne hq ht i true)
    (D.linMul_ne hq ht i false)

theorem linTotal_weight [CharZero k] (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (hq : 2 ≤ q.natDegree) (ht : ∀ v, Transcendental k (x v)) :
    w O (D.linTotal q x) = ∑ i, (w O (D.linMul q x i true) + w O (D.linMul q x i false)) := by
  rw [linTotal,w_prod O _ _ (fun i _ =>
    mul_ne_zero (D.linMul_ne hq ht i true) (D.linMul_ne hq ht i false))]
  exact Finset.sum_congr rfl fun i _ =>
    w_mul O (D.linMul_ne hq ht i true) (D.linMul_ne hq ht i false)

theorem linDeriv_ne [CharZero k] (hq : 2 ≤ q.natDegree) (ht : ∀ v, Transcendental k (x v))
    (i : Fin m) : aeval ![x (outX i),x (outY i)] (pderiv 1 (D.linearEq q i)) ≠ 0 := by
  unfold linearEq
  split
  · rw [pairSum_pderiv_one]
    exact deriv_ne hq (ht _)
  · simp only [pairSum_pderiv_one, Polynomial.derivative_X, map_one, ne_eq, one_ne_zero, not_false_eq_true]

def linC (O : ValuationSubring E) [IsDiscreteValuationRing O]
    (q : Polynomial k) (x : Vertex a b m → E) (i : Fin m) (t : Bool) : ℤ :=
  max (W O q (D.linA x i t)) (M O q (D.linU x i t)) -
    W O q (D.linA x i t) - W O q (D.linU x i t)

theorem linChrono (ht : ∀ v, Transcendental k (x v))
    (hd : ∀ v, Data O q (x v)) (i : Fin m) (t : Bool) :
    D.g.ChronoAttained (D.linearEq q i) (D.g.trajectory x) O t i (D.linC O q x i t) := by
  obtain ⟨htA,htU⟩ := D.linAt ht i t
  obtain ⟨hdA,hdU⟩ := D.linAt hd i t
  have h := D.linPair x i t
  unfold linearEq linC
  split
  next hp =>
    simp only [hp,↓reduceIte] at h
    have h₀ : aeval ![D.linA x i t,D.linU x i t] (pderiv 0 (pairSum Polynomial.X q)) = 1 := by
      rw [pairSum_pderiv_zero,Polynomial.derivative_X,map_one]
    simpa only [M,w_one,add_zero] using DoubleSum.chronoAdd D.g O h htA htU
      h₀ (pairSum_pderiv_one Polynomial.X q _ _) one_ne_zero hdU.deriv_ne hdA.contact hdU.contact
  next hp =>
    simp only [hp,↓reduceIte] at h
    have h₁ : aeval ![D.linU x i t,D.linA x i t] (pderiv 1 (pairSum q Polynomial.X)) = 1 := by
      rw [pairSum_pderiv_one,Polynomial.derivative_X,map_one]
    simpa only [M,w_one,add_zero,zero_add,max_comm,sub_sub,add_comm] using DoubleSum.chronoAdd D.g O h htU htA
      (pairSum_pderiv_zero q Polynomial.X _ _) h₁ hdU.deriv_ne one_ne_zero hdU.contact hdA.contact

end ER.Alternating.Grid.Layout
