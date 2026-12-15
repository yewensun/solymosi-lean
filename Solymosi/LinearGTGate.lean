import Solymosi.LinearGTLoss

/-!
# Pole propagation for the linear summand

A common level may vanish. The positive parts of the weights on the two
sides still satisfy the four inequalities for an alternating gate.
-/

noncomputable section
namespace ER.Alternating.Grid.Layout

open Program DiscreteOrder MvPolynomial Solymosi Solymosi.AddWeights

variable {K L s a b m : ℕ} [NeZero s] (D : Layout K L s a b m)
  {k E : Type} [Field k] [Field E] [Algebra k E]
  {q : Polynomial k} {x : Vertex a b m → E}
  {O : ValuationSubring E} [IsDiscreteValuationRing O]

private theorem linMax (O : ValuationSubring E) [IsDiscreteValuationRing O]
    {A U B V : E} (he : A + U = B + V) :
    max (w O A) 0 ≤ max 0 (max (max (w O U) 0) (max (max (w O B) 0) (max (w O V) 0))) := by
  by_cases ha : A = 0
  · rw [ha,w_zero]; omega
  have hs := w_le_max_add O ha U
  rw [he] at hs
  by_cases hz : B + V = 0
  · rw [hz,w_zero] at hs
    omega
  have := w_add_le O hz
  omega

private theorem linFour (O : ValuationSubring E) [IsDiscreteValuationRing O]
    {A U B V : E} (he : A + U = B + V) :
    NoUniquePole (max (w O A) 0) (max (w O U) 0) (max (w O B) 0) (max (w O V) 0) :=
  ⟨linMax O he,linMax O ((add_comm _ _).trans he),
    linMax O he.symm,linMax O ((add_comm _ _).trans he.symm)⟩

private theorem linMaxA {z : E} (hd : Data O q z) :
    max (W O q z) 0 = max (w O z) 0 := by
  by_cases h : 0 < w O z
  · rw [W,ite_eq_left h]
  · rw [max_eq_right (hd.nonpos.mpr (not_lt.mp h)),max_eq_right (not_lt.mp h)]

private theorem linMaxU [IsAlgClosed k]
    (hk : ∀ c : k, algebraMap k E c ∈ O) (hq : 2 ≤ q.natDegree)
    {z : E} (ht : Transcendental k z) (hd : Data O q z) :
    (q.natDegree : ℤ) * max (W O q z) 0 = max (w O (Polynomial.aeval z q)) 0 := by
  have hq' : q ≠ 0 := by intro he; simp [he] at hq
  by_cases h : 0 < w O z
  · have h' := hd.poly_pole.mpr (hd.pole.mpr h)
    rw [linMaxA hd,max_eq_left h.le,max_eq_left h'.le,w_aeval_pole hk ht hq' h]
  · rw [linMaxA hd,max_eq_right (not_lt.mp h),mul_zero,
      max_eq_right (w_aeval_nonpos hk ht hq' (not_lt.mp h))]

theorem linGate [IsAlgClosed k]
    (hk : ∀ c : k, algebraMap k E c ∈ O) (hq : 2 ≤ q.natDegree)
    (hx : ∀ i, aeval x (D.g.vertexPoly (D.linearEq q) i) = 0)
    (ht : ∀ v, Transcendental k (x v)) (hd : ∀ v, Data O q (x v))
    (poles : Bool) (hb : poles = false → ∀ v, W O q (x v) ≤ 0) (g : Gate K L s) :
    let i := g.val.1.2
    let r := linExp q poles i
    let w' := D.linWeight O q x poles
    NoUniquePole (w' (left K g.val,i)) ((r:ℤ) * w' (left K g.val,i+1))
      (w' (right K g.val,i)) ((r:ℤ) * w' (right K g.val,i+1)) := by
  obtain ⟨j,rfl⟩ := D.e.surjective g
  dsimp only
  rw [show left K (D.e j).val = D.slotPath j true from rfl,
    show right K (D.e j).val = D.slotPath j false from rfl,
    linWeight_A,linWeight_A,linWeight_U,linWeight_U]
  cases poles
  · obtain ⟨ha,hu⟩ := D.linAt (P := fun z => W O q z ≤ 0) (hb rfl) j true
    obtain ⟨hb',hv⟩ := D.linAt (P := fun z => W O q z ≤ 0) (hb rfl) j false
    simp only [linMode,linExp,Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat,NoUniquePole]
    omega
  · obtain ⟨ha,hu⟩ := D.linAt hd j true
    obtain ⟨hb',hv⟩ := D.linAt hd j false
    simp only [linMode,linExp,↓reduceIte]
    rw [linMaxA ha, linMaxU hk hq (D.linAt ht j true).2 hu, linMaxA hb',
      linMaxU hk hq (D.linAt ht j false).2 hv]
    exact linFour O (D.linLevels hx j)

end ER.Alternating.Grid.Layout
