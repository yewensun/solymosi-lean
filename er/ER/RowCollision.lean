import ER.RowInfinity
import ER.RowFinite
import ER.RowJetBridge
import ER.RowBasis
import ER.RowPoint

/-!
# A pluricanonical form on one component of a row collision

The interpolant needs to survive on only one component. The choice
of a point generic on such a component is made after interpolation.
-/
namespace ER.RowOrder
open Polynomial DiscreteOrder LogOrder RowFinite Separated IntermediateField
open UniformBombieriLang.BirationalTypes

variable {k E : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E]
variable {O : ValuationSubring E} [IsDiscreteValuationRing O] {x y : E}
variable {P Q : k[X]} {R : Biv k} {m : ℕ} {d : ℤ} {D : Fin 1 → Derivation k E E}

private theorem numeric {e f p q : ℕ} {A B : ℤ}
    (h : e*p = f*q) (ha : A ≤ -(m:ℤ)*((e:ℤ)*p-p-q+1))
    (hb : B = ((f:ℤ) - 1) * -(q:ℤ)) (hd : (p:ℤ) ≤ d+1) :
    A - (m:ℤ)*B ≤ (m:ℤ)*d := by
  have eq : (e:ℤ)*p = (f:ℤ)*q := by exact_mod_cast h
  rw [hb]
  linarith only [ha, congrArg ((m:ℤ) * ·) eq, mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg m)]

theorem finite (hk : ∀ c : k, algebraMap k E c ∈ O)
    (hx : x ∈ O) (hy : y ∈ O) (tx : Transcendental k x) (ty : Transcendental k y)
    (hp : P.natDegree ≠ 0) (hq : Q.natDegree ≠ 0)
    (he : aeval x P = aeval y Q)
    (hD : D 0 x = 1) (hd : Maximum O D d)
    (hdiv : P.natDegree.factorial ∣ m) (hj : RowJet.Jets P Q m R)
    (hr : MvPolynomial.aeval ![x,y] R ≠ 0) (hQ : aeval y Q.derivative ≠ 0) :
    w O (MvPolynomial.aeval ![x,y] R / (aeval y Q.derivative)^m) ≤ (m : ℤ) * d := by
  rw [w_div O hr (pow_ne_zero m hQ),w_pow]
  by_cases hneg : w O (aeval y Q.derivative) < 0
  · obtain ⟨b,hb,-⟩ := critical_of_negative hk hy ty hneg
    obtain ⟨a,ha,hab⟩ := pole_partner hk hx hy tx hq he hb
    let p := (-w O (x - algebraMap k E a)).toNat
    let q := (-w O (y - algebraMap k E b)).toNat
    have hp' : 0 < p := by unfold p; omega
    have hq' : 0 < q := by unfold q; omega
    have wx : w O (x - algebraMap k E a) = -(p:ℤ) := by unfold p; omega
    have wy : w O (y - algebraMap k E b) = -(q:ℤ) := by unfold q; omega
    have hbal : (P - C (P.eval a)).rootMultiplicity a * p =
        (Q - C (Q.eval b)).rootMultiplicity b * q := by
      have h₁ := weight_sub hk hx ha P
      have h₂ := weight_sub hk hy hb Q
      rw [he,wx,mul_neg] at h₁
      rw [wy,mul_neg,← hab] at h₂
      rw [← hab]
      exact_mod_cast neg_injective (h₁.symm.trans h₂)
    have h1 := hj.order O hk hx hy he hr hp hq hab hp' hq' hbal hdiv wx wy
    have h2 := weight_derivative_int hk hy hb hq
    rw [wy] at h2
    have h3 := log_bound_at hd hD a (by intro h; simp [h] at ha)
    exact numeric hbal h1 h2 (by omega)
  · have hn := nonnegative hd hD hx
    have h0 := (w_nonpos_iff O _).mpr hx
    have h1 := (w_nonpos_iff O _).mpr hy
    have h2 := w_aeval_le hk ![x,y] R
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,max_eq_right h0,
      max_eq_right h1,max_self,mul_zero] at h2
    exact (sub_nonpos.mpr (h2.trans (mul_nonneg (Int.natCast_nonneg m)
      (not_lt.mp hneg)))).trans (mul_nonneg (Int.natCast_nonneg m) hn)

theorem generalType (strict : StrictAbsoluteGT) (hp : P.natDegree ≠ 0)
    (hq : Q.natDegree = P.natDegree)
    (tx : Transcendental k x) (ty : Transcendental k y)
    (hg : adjoin k ({x,y} : Set E) = ⊤) (he : aeval x P = aeval y Q)
    (hm : 0 < m) (hdeg : R.totalDegree + 1 ≤ m * (P.natDegree-3))
    (hdiv : P.natDegree.factorial ∣ m) (hj : RowJet.Jets P Q m R)
    (hr : MvPolynomial.aeval ![x,y] R ≠ 0) : GeneralType k E := by
  have hq' := hq.trans_ne hp
  have hn : Q.derivative ≠ 0 := fun h => hq' (derivative_eq_zero.mp h)
  have hQ : aeval y Q.derivative ≠ 0 :=
    fun h => ty ⟨Q.derivative,hn,h⟩
  refine RowBasis.generalType strict (Nat.pos_of_ne_zero hq') he tx hg m _
    hm (div_ne_zero hr (pow_ne_zero m hQ)) ?_
  intro D hD O _ hk d hd
  by_cases hx : 0 < w O x
  · have hy := pole_pair hk (Nat.pos_of_ne_zero hp) rfl hq he hx
    have hs := infinity hk hq hdeg hD hd hx hy hr hQ
    exact ⟨hs.le, fun _ => hs⟩
  have hy : y ∈ O := by
    by_contra h
    have hy' := (w_pos_iff O y).mpr h
    exact hx ((pole_pair hk (Nat.pos_of_ne_zero hp) hq rfl he.symm hy').symm ▸ hy')
  exact ⟨finite hk ((w_nonpos_iff O _).mp (not_lt.mp hx)) hy tx ty hp hq' he hD hd
    hdiv hj hr hQ, fun h => (hx h).elim⟩

theorem exists_component (strict : StrictAbsoluteGT)
    (hq : Q.natDegree = P.natDegree)
    (h : collisionSum P Q deficit + 2*P.natDegree < P.natDegree*(P.natDegree-1)) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (z t : L), Transcendental k z ∧
      adjoin k ({z,t} : Set L) = ⊤ ∧ aeval z P = aeval t Q ∧ GeneralType k L := by
  have hp : P.natDegree ≠ 0 := by intro he; simp [he] at h
  obtain ⟨m,R,hm,hR,hx,hdeg,hdiv,hjet⟩ := RowJet.interpolate hp rfl hq h
  obtain ⟨L,_,_,z,t,hz,ht,hg,he,hr⟩ := row_point P Q rfl hq (Nat.pos_of_ne_zero hp) R hR hx
  exact ⟨L,inferInstance,inferInstance,z,t,hz,hg,he,
    generalType strict hp hq hz ht hg he hm hdeg hdiv hjet hr⟩

end ER.RowOrder
