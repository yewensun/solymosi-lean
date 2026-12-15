import ER.UnivariatePole

/-!
# Finite points of a row at a discrete valuation

The pole weight is negative on a nonzero element vanishing at the place.
At a finite parameter with residue a, factoring off the linear factor at a
computes the weight of a polynomial, the difference from its value at a,
and its derivative. This also identifies the matching point of a collision.
-/

namespace ER.RowFinite

open Polynomial DiscreteOrder SlotResidue IsLocalRing

variable {K E : Type} [Field K] [Field E] [Algebra K E]
  {O : ValuationSubring E} [IsDiscreteValuationRing O]
  {x y : E} {P Q : K[X]} {a b : K}

private theorem ne_of_negative {z : E} (hz : w O z < 0) : z ≠ 0 := by
  intro h
  simp [h] at hz

/-- A negative polynomial weight forces a root in the residue field.
Algebraic closedness places this root in the constant field itself. -/
theorem root_of_negative [IsAlgClosed K] (hk : ∀ c : K, algebraMap K E c ∈ O)
    (hx : x ∈ O) (ht : Transcendental K x) (hw : w O (aeval x P) < 0) :
    ∃ a : K, w O (x - algebraMap K E a) < 0 ∧ P.eval a = 0 := by
  let := constants hk
  let : IsScalarTower K O E := tower hk
  have hn := ne_of_negative hw
  have hz : aeval (red hx) P = 0 := by
    rw [poly_red hx P]
    exact (red_eq_zero_iff _ hn).mpr hw
  have ha : IsAlgebraic K (red hx) := by
    by_contra he
    exact hn (by rw [transcendental_iff.mp he P hz, map_zero])
  obtain ⟨a,ha⟩ := Separated.algebraic_iff_constant.mp ha
  have hne : x - algebraMap K E a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    exact ht (h.symm ▸ isAlgebraic_algebraMap a)
  refine ⟨a,?_,?_⟩
  · rw [← red_eq_zero_iff (sub_mem hx (hk a)) hne]
    change residue O ((⟨x,hx⟩ : O) - algebraMap K O a) = 0
    rw [map_sub, sub_eq_zero]
    exact ha.symm
  · rw [← ha, aeval_def, eval₂_at_apply] at hz
    exact (map_eq_zero_iff _ (algebraMap K (ResidueField O)).injective).mp hz

theorem critical_of_negative [IsAlgClosed K] (hk : ∀ c : K, algebraMap K E c ∈ O)
    (hx : x ∈ O) (ht : Transcendental K x) (hw : w O (aeval x P.derivative) < 0) :
    ∃ a : K, w O (x - algebraMap K E a) < 0 ∧ P.derivative.eval a = 0 :=
  root_of_negative hk hx ht hw

/-- The multiplicity of the linear factor at a measures the entire
vanishing of a polynomial at a parameter with residue a. -/
theorem weight_eval (hk : ∀ c : K, algebraMap K E c ∈ O) (hx : x ∈ O)
    (ha : w O (x - algebraMap K E a) < 0) (P : K[X]) :
    w O (aeval x P) = (P.rootMultiplicity a : ℤ) * w O (x - algebraMap K E a) := by
  let := constants hk
  let : IsScalarTower K O E := tower hk
  by_cases hp : P = 0
  · simp [hp]
  have hn := ne_of_negative ha
  have hre : red hx = algebraMap K (ResidueField O) a := by
    have h := (red_eq_zero_iff (sub_mem hx (hk a)) hn).mpr ha
    change residue O ((⟨x,hx⟩ : O) - algebraMap K O a) = 0 at h
    rw [map_sub, sub_eq_zero] at h
    exact h
  obtain ⟨R,hR,hr⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp a
  rw [dvd_iff_isRoot, IsRoot.def] at hr
  have hunit : aeval (red hx) R ≠ 0 := by
    rw [hre, aeval_def, eval₂_at_apply]
    exact (map_ne_zero_iff _ (algebraMap K (ResidueField O)).injective).mpr hr
  have hnr : aeval x R ≠ 0 := by
    rw [poly_red hx R] at hunit
    exact ne_zero_of_red _ hunit
  have hw := (poly_red_ne_zero_iff hx hnr).mp hunit
  conv_lhs => rw [hR]
  rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, w_mul O (pow_ne_zero _ hn) hnr,
    w_pow, hw, add_zero]

theorem weight_sub (hk : ∀ c : K, algebraMap K E c ∈ O) (hx : x ∈ O)
    (ha : w O (x - algebraMap K E a) < 0) (P : K[X]) :
    w O (aeval x P - algebraMap K E (P.eval a)) =
      ((P - C (P.eval a)).rootMultiplicity a : ℤ) * w O (x - algebraMap K E a) := by
  simpa only [map_sub, aeval_C] using weight_eval hk hx ha (P - C (P.eval a))

theorem weight_derivative [CharZero K] (hk : ∀ c : K, algebraMap K E c ∈ O)
    (hx : x ∈ O) (ha : w O (x - algebraMap K E a) < 0) (P : K[X]) :
    w O (aeval x P.derivative) =
      (((P - C (P.eval a)).rootMultiplicity a - 1 : ℕ) : ℤ) *
        w O (x - algebraMap K E a) := by
  have hr : (P - C (P.eval a)).IsRoot a := by rw [IsRoot.def, eval_sub, eval_C, sub_self]
  have he := derivative_rootMultiplicity_of_root hr
  rw [derivative_sub, derivative_C, sub_zero] at he
  rw [weight_eval hk hx ha, he]

theorem multiplicity_pos (hd : P.natDegree ≠ 0) (a : K) :
    0 < (P - C (P.eval a)).rootMultiplicity a := by
  have hne : P - C (P.eval a) ≠ 0 := by
    intro h
    apply hd
    rw [sub_eq_zero.mp h, natDegree_C]
  rw [rootMultiplicity_pos hne, IsRoot.def, eval_sub, eval_C, sub_self]

theorem weight_derivative_int [CharZero K] (hk : ∀ c : K, algebraMap K E c ∈ O)
    (hx : x ∈ O) (ha : w O (x - algebraMap K E a) < 0) (hd : P.natDegree ≠ 0) :
    w O (aeval x P.derivative) =
      (((P - C (P.eval a)).rootMultiplicity a : ℤ) - 1) * w O (x - algebraMap K E a) := by
  rw [weight_derivative hk hx ha, Nat.cast_sub (multiplicity_pos hd a), Nat.cast_one]

/-- The finite point on the second side of a collision determines a
constant fiber containing the first residue. -/
theorem pole_partner [IsAlgClosed K] (hk : ∀ c : K, algebraMap K E c ∈ O)
    (hx : x ∈ O) (hy : y ∈ O) (ht : Transcendental K x)
    (hq : Q.natDegree ≠ 0) (he : aeval x P = aeval y Q)
    (hb : w O (y - algebraMap K E b) < 0) :
    ∃ a : K, w O (x - algebraMap K E a) < 0 ∧ P.eval a = Q.eval b := by
  have hw : w O (aeval x (P - C (Q.eval b))) < 0 := by
    rw [map_sub, aeval_C, he, weight_sub hk hy hb]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast multiplicity_pos hq b) hb
  obtain ⟨a,ha,hz⟩ := root_of_negative hk hx ht hw
  rw [eval_sub, eval_C, sub_eq_zero] at hz
  exact ⟨a,ha,hz⟩

end ER.RowFinite
