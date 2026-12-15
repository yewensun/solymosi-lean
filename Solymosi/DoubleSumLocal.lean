import Solymosi.DoubleSumChrono
import Solymosi.DoubleSumVariation
import Solymosi.LinearGTPoly
import Solymosi.LinearGTVertex
import Solymosi.AddWeights

/-! Local order bounds for two nonlinear summands. The multiplier is indexed
by vertices, so no square roots enter the bicanonical expression. -/
noncomputable section
namespace Solymosi.DoubleSum
open ER ER.Program ER.DiscreteOrder ER.Alternating ER.Alternating.Grid
open MvPolynomial IntermediateField Solymosi.AddWeights

variable {K L s a b m : ℕ} [NeZero s] {k E : Type}
  [Field k] [Field E] [Algebra k E]
  {O : ValuationSubring E} [IsDiscreteValuationRing O]

section Single
variable {p : Polynomial k} {x : E}

private theorem bounds (d : Data O p x) (hp : 2 ≤ p.natDegree) :
    (0 < M O p x ↔ 0 < W O p x) ∧
    (M O p x = 0 ↔ W O p x = 0) ∧
    (M O p x ≠ 0 → 2 ≤ |M O p x|) := by
  rcases lt_trichotomy (W O p x) 0 with h | h | h
  · have := d.neg h
    rw [abs_eq_max_neg]
    omega
  · have := d.M_zero h
    omega
  · have h1 : 2 ≤ M O p x := by
      rw [d.pole_eq h]
      simpa only [mul_one] using
        mul_le_mul (show (2 : ℤ) ≤ p.natDegree by omega)
          (show 1 ≤ W O p x by omega) (by decide) (by omega)
    rw [abs_eq_max_neg]
    omega
end Single

private theorem propagate (g : Program a b m) (O : ValuationSubring E)
    {T : Vertex a b m → ℤ} {f : Vertex a b m → E}
    (hT : ∀ j, 0 < T j ↔ f j ∉ O)
    (eq : ∀ i t u, f (sx g i t) + f (sy g i t) = f (sx g i u) + f (sy g i u))
    (i : Fin m) (hc : Crossing g (fun j => 0 < T j) i)
    (t : Bool) : 0 < T (sx g i t) ∨ 0 < T (sy g i t) := by
  obtain ⟨⟨u,hu⟩,hl⟩ := hc
  have fin (j) (h : ¬ 0 < T j) : f j ∈ O := not_not.mp (mt (hT j).mpr h)
  by_contra! hn
  have hh := add_mem (fin _ (not_lt.mpr hn.1)) (fin _ (not_lt.mpr hn.2))
  rw [eq i t u] at hh
  rcases hu with h|h
  · apply (hT _).mp h
    have hm := fin _ ((hl.resolve_left (fun hc => hc u h)) u)
    simpa only [add_sub_cancel_right] using sub_mem hh hm
  · apply (hT _).mp h
    have hm := fin _ ((hl.resolve_right (fun hc => hc u h)) u)
    simpa only [add_sub_cancel_left] using sub_mem hh hm

variable (D : Layout K L s a b m)

def summand (p q : Polynomial k) (j : Vertex a b m) : Polynomial k :=
  if pos D j % 2 = 0 then p else q

theorem summand_sx (p q : Polynomial k) (i : Fin m) (t : Bool) :
    summand D p q (sx D.g i t) = p := by
  rw [summand, pos_x]
  split_ifs <;> first | rfl | omega

theorem summand_sy (p q : Polynomial k) (i : Fin m) (t : Bool) :
    summand D p q (sy D.g i t) = q := by
  rw [summand, pos_y]
  split_ifs <;> first | rfl | omega

variable {p q : Polynomial k} {x : Vertex a b m → E}

def coeff (p q : Polynomial k) (x : Vertex a b m → E) (j : Vertex a b m) :=
  Polynomial.aeval (x j) (AddWeights.L (summand D p q j))

theorem summand_deg (hp : 2 ≤ p.natDegree) (hq : 2 ≤ q.natDegree) (j : Vertex a b m) :
    2 ≤ (summand D p q j).natDegree := by
  unfold summand
  split <;> assumption

theorem gate_eq (hx : ∀ i, aeval x (D.g.vertexPoly (fun _ => pairSum p q) i) = 0)
    (i : Fin m) (t u : Bool) :
    let f := fun j => Polynomial.aeval (x j) (summand D p q j)
    f (sx D.g i t) + f (sy D.g i t) = f (sx D.g i u) + f (sy D.g i u) := by
  have h := hx i
  rw [aeval_vertexPoly,sub_eq_zero,pairSum_aeval,pairSum_aeval] at h
  dsimp only
  rw [summand_sx,summand_sy,summand_sx,summand_sy]
  cases t <;> cases u
  · rfl
  · exact h.symm
  · exact h
  · rfl

private theorem slot_attained
    (ht : ∀ j, Transcendental k (x j))
    (hd : ∀ j, Data O (summand D p q j) (x j)) (i : Fin m) (t : Bool) :
    D.g.ChronoAttained (pairSum p q) (D.g.trajectory x) O t i
      (localWeight D.g (fun j => M O (summand D p q j) (x j))
        (fun j => W O (summand D p q j) (x j)) i t) := by
  have hx := hd (sx D.g i t)
  have hy := hd (sy D.g i t)
  rw [summand_sx] at hx
  rw [summand_sy] at hy
  rw [localWeight,summand_sx,summand_sy]
  have he : D.g.pairAt (D.g.trajectory x) i t = ![x (sx D.g i t),x (sy D.g i t)] := by
    rw [pairAt,value_trajectory]
    rfl
  exact chronoAdd D.g O he (ht _) (ht _) (pairSum_pderiv_zero p q _ _)
    (pairSum_pderiv_one p q _ _) hx.deriv_ne hy.deriv_ne hx.contact hy.contact

private theorem pin_contact (hb : OverPins k (D.g.trajectory x) O) (j) (a : k) :
    w O (x (D.g.pin j) - algebraMap k E a) = 0 := by
  have he : x (D.g.pin j) ∈ boundaryField k (D.g.trajectory x) := by
    rw [boundaryField_eq, D.g.boundary_trajectory]
    exact subset_adjoin k _ ⟨j,rfl⟩
  have hs := sub_mem he ((boundaryField k (D.g.trajectory x)).algebraMap_mem a)
  exact w_eq_zero_of_mem O (hb _ hs) (hb _ (inv_mem hs))

variable [CharZero k] [IsAlgClosed k]

/-- Total cost at every valuation of the vertex field over the pinned field.
The pins are included in the product since their factors are units. -/
theorem order_test (hp : 2 ≤ p.natDegree) (hq : 2 ≤ q.natDegree)
    (hx : ∀ i, aeval x (D.g.vertexPoly (fun _ => pairSum p q) i) = 0)
    (ht : ∀ j, Transcendental k (x j))
    (hb : OverPins k (D.g.trajectory x) O) :
    D.g.VertexNonpos (fun _ => pairSum p q) x O (∏ j, coeff D p q x j) := by
  have hk : ∀ c : k, algebraMap k E c ∈ O :=
    fun c => hb _ ((boundaryField k (D.g.trajectory x)).algebraMap_mem c)
  have hd (j) := data hk (summand_deg D hp hq j) (ht j)
  let T := fun j => M O (summand D p q j) (x j)
  let R := fun j => W O (summand D p q j) (x j)
  let Z := fun j => w O (coeff D p q x j)
  have hw : w O (∏ j, coeff D p q x j) = ∑ j, Z j :=
    w_prod O _ _ (fun j _ => (hd j).L_ne)
  have hbd (j) := bounds (hd j) (summand_deg D hp hq j)
  have hpin (j) : R (D.g.pin j) = 0 :=
    (hd _).boundary (pin_contact D hb j)
  have hpinT (j) : T (D.g.pin j) = 0 := (hd _).M_zero (hpin j)
  have hpinZ (j) : Z (D.g.pin j) = 0 := (hd _).L_zero (hpin j)
  have hgap : ∀ j, T j ≠ 0 → 2 ≤ |T j| := fun j => (hbd j).2.2
  by_cases hzero : ∀ j, T j = 0
  · right
    have hr (j) : R j = 0 := (hbd j).2.1.mp (hzero j)
    refine ⟨fun j => (hd j).nonpos.mp (hr j).le,?_,?_⟩
    · rw [hw]
      exact Finset.sum_eq_zero (fun j _ => (hd j).L_zero (hr j))
    · intro i
      rw [pairSum_pderiv_one]
      have h := (hd (outY i)).zero (hr _)
      have he : summand D p q (outY i) = q := summand_sy D p q i false
      rwa [he] at h
  left
  refine ⟨localWeight D.g T R,slot_attained D ht hd,?_⟩
  dsimp only
  rw [hw]
  have hbase := weight_le D.g T R Z hpinZ (fun j => (hd j).bound)
  constructor
  · have hn := change_nonzero D hpinT hgap (not_forall.mp hzero)
    omega
  rintro ⟨j,hj⟩
  have hpos : 0 < T j := (hbd j).1.mpr ((hd j).pole.mpr hj)
  have hf (v) : 0 < T v ↔ Polynomial.aeval (x v) (summand D p q v) ∉ O :=
    (hbd v).1.trans ((hd v).poly_pole.symm.trans (w_pos_iff O _))
  have hst := change_pole D hpinT hgap ⟨j,hpos⟩ (propagate D.g O hf (gate_eq D hx))
  omega

end Solymosi.DoubleSum
