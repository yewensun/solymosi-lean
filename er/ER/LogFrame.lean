import Statements.UniformBombieriLang

/-!
# A simple pole bound for logarithmic Jacobians

A local witness is exactly the conclusion of the released Regular
predicate at one valuation ring. Over a valuation ring any finite sum
of local witnesses can be reduced to one witness. A rank-one determinant
identity then shows that a single uniformizer clears all logarithmic
columns simultaneously, even in the presence of ordinary integral columns.
-/

noncomputable section

namespace ER.LogFrame

open Finset Matrix
open UniformBombieriLang.BirationalTypes

/-! ## A rank-one update without an invertibility assumption -/

section RankOne

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private def perturbed (A : Matrix ι ι R) (v c : ι → R) (s : Finset ι) : Matrix ι ι R :=
  Matrix.of fun i j => A i j + (if i ∈ s then c i else 0) * v j

private theorem det_perturbed (A : Matrix ι ι R) (v c : ι → R) (s : Finset ι) :
    (perturbed A v c s).det = A.det + ∑ i ∈ s, c i * (A.updateRow i v).det := by
  induction s using Finset.induction_on with
  | empty =>
    have h : perturbed A v c ∅ = A := by ext i j; simp [perturbed]
    rw [h,sum_empty,add_zero]
  | insert i s hi ih =>
    let M := perturbed A v c s
    have h : perturbed A v c (insert i s) = M.updateRow i (M i + c i • v) := by
      ext j k
      by_cases hji : j = i
      · subst j
        simp [M,perturbed,updateRow_apply,hi]
      · simp [M,perturbed,updateRow_apply,hji]
    have erase : (M.updateRow i v).det = (A.updateRow i v).det := by
      apply det_eq_of_forall_row_eq_smul_add_const (fun j => if j ∈ s then c j else 0) i
        (by simp [hi])
      intro j k
      by_cases hji : j = i
      · subst j
        simp [hi]
      · simp [M,perturbed,updateRow_ne hji]
    rw [h,det_updateRow_add,updateRow_eq_self,det_updateRow_smul,erase,sum_insert hi]
    change (perturbed A v c s).det + _ = _
    rw [ih]
    ring

/-- When a multiple of one fixed vector is added to each row, only the
constant and linear terms survive in the determinant. -/
theorem det_rank_one (A : Matrix ι ι R) (v c : ι → R) :
    (Matrix.of fun i j => A i j + c i * v j).det =
      A.det + ∑ i, c i * (A.updateRow i v).det := by
  simpa [perturbed] using det_perturbed A v c univ

end RankOne

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {n : ℕ}

/-- The local witness for a pluricanonical coefficient at O. -/
def LocalRegular (O : ValuationSubring K) (D : Fin n → Derivation k K K)
    (m : ℕ) (g : K) : Prop :=
  ∃ (a : O) (u : Fin n → O),
    g = (a : K) * (Matrix.of fun i j => D i (u j : K)).det ^ m

/-- Valuation ideals are linearly ordered. This formulation also covers
zero elements and avoids division by a vanishing determinant. -/
theorem comparable (O : ValuationSubring K) (x y : K) :
    (∃ a ∈ O, x = a*y) ∨ (∃ b ∈ O, y = b*x) := by
  by_cases hx : x = 0
  · exact Or.inl ⟨0,O.zero_mem,by simp [hx]⟩
  by_cases hy : y = 0
  · exact Or.inr ⟨0,O.zero_mem,by simp [hy]⟩
  rcases O.mem_or_inv_mem (x/y) with h | h
  · exact Or.inl ⟨x/y,h,(div_mul_cancel₀ _ hy).symm⟩
  · rw [inv_div] at h
    exact Or.inr ⟨y/x,h,(div_mul_cancel₀ _ hx).symm⟩

namespace LocalRegular

variable {O : ValuationSubring K} {D : Fin n → Derivation k K K}
variable {g h a : K} {m l : ℕ}

theorem zero (O : ValuationSubring K) (D : Fin n → Derivation k K K) (m : ℕ) :
    LocalRegular O D m 0 := by
  refine ⟨⟨0,O.zero_mem⟩,fun _ => 0,?_⟩
  exact (zero_mul _).symm

theorem mul_left (hg : LocalRegular O D m g) (ha : a ∈ O) :
    LocalRegular O D m (a*g) := by
  obtain ⟨b,u,rfl⟩ := hg
  exact ⟨⟨a*(b:K),O.mul_mem _ _ ha b.property⟩,u,(mul_assoc _ _ _).symm⟩

theorem mul_right (hg : LocalRegular O D m g) (ha : a ∈ O) :
    LocalRegular O D m (g*a) := by
  rw [mul_comm]
  exact hg.mul_left ha

theorem add (hg : LocalRegular O D m g) (hh : LocalRegular O D m h) :
    LocalRegular O D m (g+h) := by
  rcases comparable O g h with ⟨a,ha,hg'⟩ | ⟨a,ha,hh'⟩
  · rw [hg']
    simpa [add_mul] using hh.mul_left (O.add_mem _ _ ha O.one_mem)
  · rw [hh']
    simpa [add_mul] using hg.mul_left (O.add_mem _ _ O.one_mem ha)

theorem neg (hg : LocalRegular O D m g) : LocalRegular O D m (-g) := by
  simpa using hg.mul_left (O.neg_mem _ O.one_mem)

theorem sub (hg : LocalRegular O D m g) (hh : LocalRegular O D m h) :
    LocalRegular O D m (g-h) := by
  rw [sub_eq_add_neg]
  exact hg.add hh.neg

theorem sum {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, LocalRegular O D m (f i)) :
    LocalRegular O D m (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero _ _ _
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem pow (hg : LocalRegular O D m g) (l : ℕ) :
    LocalRegular O D (m*l) (g^l) := by
  obtain ⟨a,u,rfl⟩ := hg
  refine ⟨⟨(a:K)^l,O.pow_mem a.property l⟩,u,?_⟩
  rw [mul_pow,pow_mul]

theorem pow_one (hg : LocalRegular O D 1 g) (l : ℕ) :
    LocalRegular O D l (g^l) := by
  simpa using hg.pow l

/-- Tensor product, with reduction back to a single integral frame. -/
theorem mul (hg : LocalRegular O D m g) (hh : LocalRegular O D l h) :
    LocalRegular O D (m+l) (g*h) := by
  obtain ⟨a,u,rfl⟩ := hg
  obtain ⟨b,v,rfl⟩ := hh
  rcases comparable O (Matrix.of fun i j => D i (u j : K)).det
      (Matrix.of fun i j => D i (v j : K)).det with ⟨t,ht,hu⟩ | ⟨t,ht,hv⟩
  · refine ⟨⟨(a:K)*(b:K)*t^m,O.mul_mem _ _ (O.mul_mem _ _ a.property b.property) (O.pow_mem ht m)⟩,v,?_⟩
    rw [hu,mul_pow,pow_add]
    dsimp
    ring
  · refine ⟨⟨(a:K)*(b:K)*t^l,O.mul_mem _ _ (O.mul_mem _ _ a.property b.property) (O.pow_mem ht l)⟩,u,?_⟩
    rw [hv,mul_pow,pow_add]
    dsimp
    ring

end LocalRegular


/-! ## Integral and logarithmic differentials -/

/-- An integral multiple of the differential of one integral element.
Rows here are indexed by functions, so the Jacobian in Regular is the
transpose of the matrix of these rows. -/
def IntegralRow (O : ValuationSubring K) (D : Fin n → Derivation k K K)
    (v : Fin n → K) : Prop :=
  ∃ (a : K) (u : O), a ∈ O ∧ ∀ j, v j = a * D j (u : K)

/-- One integral differential and an integral multiple of dπ/π. -/
def LogRow (O : ValuationSubring K) (D : Fin n → Derivation k K K)
    (π : O) (v : Fin n → K) : Prop :=
  ∃ (w : Fin n → K) (b : K), IntegralRow O D w ∧ b ∈ O ∧
    ∀ j, v j = w j + (b/(π:K)) * D j (π:K)

variable (O : ValuationSubring K) (D : Fin n → Derivation k K K)

theorem integral_row {x : K} (hx : x ∈ O) :
    IntegralRow O D (fun j => D j x) :=
  ⟨1,⟨x,hx⟩,O.one_mem,fun _ => (one_mul _).symm⟩

theorem unit_row {x : K} (hx : x ∈ O) (hi : x⁻¹ ∈ O) :
    IntegralRow O D (fun j => D j x / x) :=
  ⟨x⁻¹,⟨x,hx⟩,hi,fun j => by simp [div_eq_mul_inv,mul_comm]⟩

theorem IntegralRow.toLog {O : ValuationSubring K} {D : Fin n → Derivation k K K}
    {v : Fin n → K} (h : IntegralRow O D v) (π : O) :
    LogRow O D π v :=
  ⟨v,0,h,O.zero_mem,fun _ => by simp⟩

theorem integral_rows (A : Matrix (Fin n) (Fin n) K)
    (h : ∀ i, IntegralRow O D (A i)) : LocalRegular O D 1 A.det := by
  unfold IntegralRow at h
  choose a u ha hu using h
  let J := Matrix.of fun i j => D i (u j : K)
  have eq : A = Matrix.of fun i j => a i * Jᵀ i j := by
    ext i j
    exact hu i j
  have mem : ∏ i, a i ∈ O := prod_mem (fun i _ => ha i)
  refine ⟨⟨_,mem⟩,u,?_⟩
  rw [eq,det_mul_column,det_transpose,pow_one]

/-- Abstract simple-pole lemma, valid for every valuation subring and
any nonzero common denominator π giving a decomposition into LogRow. -/
theorem log_rows (π : O) (hπ : (π:K) ≠ 0) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i, LogRow O D π (M i)) : LocalRegular O D 1 ((π:K) * M.det) := by
  unfold LogRow at h
  choose w b hw hb heq using h
  let A := Matrix.of w
  let v := fun j => D j (π:K)
  have eq : M = Matrix.of fun i j => A i j + (b i/(π:K)) * v j := by
    ext i j
    exact heq i j
  rw [eq,det_rank_one A v (fun i => b i/(π:K)),mul_add,Finset.mul_sum]
  refine ((integral_rows O D A hw).mul_left π.property).add ?_
  apply LocalRegular.sum
  intro i _
  have hr : ∀ k, IntegralRow O D (A.updateRow i v k) := by
    intro k
    by_cases hk : k = i
    · subst k
      rw [updateRow_self]
      exact integral_row O D π.property
    · rw [updateRow_ne hk]
      exact hw k
  rw [← mul_assoc,mul_div_cancel₀ _ hπ]
  exact (integral_rows O D (A.updateRow i v) hr).mul_left (hb i)

/-- Column form of the simple-pole lemma, in the orientation used by
UniformBombieriLang.BirationalTypes.Regular. -/
theorem log_columns (π : O) (hπ : (π:K) ≠ 0) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ j, LogRow O D π (fun i => M i j)) :
    LocalRegular O D 1 ((π:K) * M.det) := by
  rw [← det_transpose M]
  exact log_rows O D π hπ Mᵀ h

theorem log_deriv_unit_pow (d : Derivation k K K) {x y : K}
    (hx : x ≠ 0) (hy : y ≠ 0) (m : ℤ) :
    d (x * y^m) / (x * y^m) = d x / x + ((m:K) / y) * d y := by
  rw [d.leibniz,d.leibniz_zpow,zpow_sub_one₀ hy]
  simp only [smul_eq_mul,zsmul_eq_mul]
  have hn := zpow_ne_zero m hy
  field_simp
  ring

theorem logarithmic_row [IsDiscreteValuationRing O] {π : O}
    (hπ : Irreducible π) {x : K} (hx : x ≠ 0) :
    LogRow O D π (fun j => D j x / x) := by
  obtain ⟨m,u,hu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
  rw [Units.smul_def,Algebra.smul_def,O.algebraMap_apply,O.algebraMap_apply] at hu
  have hu₀ : ((u : O):K) ≠ 0 := fun h => u.ne_zero (Subtype.ext h)
  have hπ₀ : (π:K) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  have hi : (((u:O):K)⁻¹) ∈ O := by
    apply O.mem_of_valuation_le_one
    rw [map_inv₀, O.valuation_unit, inv_one]
  refine ⟨_,(m:K),unit_row O D (u:O).property hi,intCast_mem O m,?_⟩
  intro j
  rw [hu]
  exact log_deriv_unit_pow (D j) hu₀ hπ₀ m

/-- Coefficient of the wedge of dlog x_j in the coordinates dual to D. -/
def logDet (x : Fin n → K) : K :=
  (Matrix.of fun i j => D i (x j) / x j).det

/-- A single uniformizer clears the log determinant, independent of the
number of coordinates and of all their individual orders. -/
theorem simple_pole [IsDiscreteValuationRing O] (x : Fin n → K)
    (hx : ∀ j, x j ≠ 0) {π : O} (hπ : Irreducible π) :
    LocalRegular O D 1 ((π:K) * logDet D x) := by
  exact log_columns O D π (fun h => hπ.ne_zero (Subtype.ext h))
    (Matrix.of fun i j => D i (x j) / x j)
    (fun j => logarithmic_row O D hπ (hx j))

theorem all_units (x : Fin n → K) (hx : ∀ j, x j ∈ O) (hi : ∀ j, (x j)⁻¹ ∈ O) :
    LocalRegular O D 1 (logDet D x) := by
  unfold logDet
  rw [← det_transpose]
  exact integral_rows O D _ (fun j => unit_row O D (hx j) (hi j))


/-- Exact witness, without the exponent 1 in LocalRegular. -/
theorem simple_pole_witness [IsDiscreteValuationRing O] (x : Fin n → K)
    (hx : ∀ j, x j ≠ 0) {π : O} (hπ : Irreducible π) :
    ∃ (a : O) (u : Fin n → O),
      (π:K) * (Matrix.of fun i j => D i (x j) / x j).det =
        (a:K) * (Matrix.of fun i j => D i (u j : K)).det := by
  simpa only [LocalRegular,logDet,pow_one] using simple_pole O D x hx hπ

/-- Selected columns are logarithmic and the remaining ones are ordinary. -/
def mixedDet (s : Finset (Fin n)) (x : Fin n → K) : K :=
  (Matrix.of fun i j => if j ∈ s then D i (x j) / x j else D i (x j)).det

theorem mixed_simple_pole [IsDiscreteValuationRing O] (s : Finset (Fin n)) (x : Fin n → K)
    (hx : ∀ j ∈ s, x j ≠ 0) (hi : ∀ j ∉ s, x j ∈ O) {π : O} (hπ : Irreducible π) :
    LocalRegular O D 1 ((π:K) * mixedDet D s x) := by
  apply log_columns O D π (fun h => hπ.ne_zero (Subtype.ext h))
    (Matrix.of fun i j => if j ∈ s then D i (x j) / x j else D i (x j))
  intro j
  by_cases h : j ∈ s
  · simpa only [Matrix.of_apply,h,ite_true] using logarithmic_row O D hπ (hx j h)
  · simpa only [Matrix.of_apply,h,ite_false] using (integral_row O D (hi j h)).toLog π

/-- At a unit for each logarithmic column no uniformizer is needed. -/
theorem mixed_integral (s : Finset (Fin n)) (x : Fin n → K)
    (hx : ∀ j, x j ∈ O) (hi : ∀ j ∈ s, (x j)⁻¹ ∈ O) :
    LocalRegular O D 1 (mixedDet D s x) := by
  unfold mixedDet
  rw [← det_transpose]
  apply integral_rows O D
  intro j
  by_cases h : j ∈ s
  · convert unit_row O D (hx j) (hi j h) using 1
    funext i
    simp [h]
  · convert integral_row O D (hx j) using 1
    funext i
    simp [h]

/-! ## Passing to pluricanonical powers and the released predicate -/

theorem LocalRegular.clear_power
    {O : ValuationSubring K} {D : Fin n → Derivation k K K}
    {q f g : K} {m : ℕ} (h : LocalRegular O D 1 (q*f))
    (hq : q ≠ 0) (hg : g/q^m ∈ O) : LocalRegular O D m (g*f^m) := by
  have h₁ := (h.pow_one m).mul_left hg
  rwa [mul_pow,← mul_assoc,div_mul_cancel₀ g (pow_ne_zero m hq)] at h₁

theorem weighted_log [IsDiscreteValuationRing O] (x : Fin n → K)
    (hx : ∀ j, x j ≠ 0) {m : ℕ} {g : K} {π : O} (hπ : Irreducible π)
    (hg : g/(π:K)^m ∈ O) :
    LocalRegular O D m (g * (logDet D x)^m) :=
  (simple_pole O D x hx hπ).clear_power (fun h => hπ.ne_zero (Subtype.ext h)) hg

/-- If the compensating coefficient has at least a simple zero, no choice
of uniformizer is needed in the statement. -/
theorem weighted_log_of_nonunit [IsDiscreteValuationRing O] (x : Fin n → K)
    (hx : ∀ j, x j ≠ 0) {g : K} (hg : g ∈ O.nonunits) :
    LocalRegular O D 1 (g * logDet D x) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨hg',h⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp hg
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
    Ideal.mem_span_singleton] at h
  obtain ⟨a,ha⟩ := h
  have eq : g = (π:K) * (a:K) := congrArg Subtype.val ha
  rw [eq,mul_comm (π:K),mul_assoc]
  exact (simple_pole O D x hx hπ).mul_left a.property

section Released

/- The released Lean predicate uses Type rather than Type*. -/
variable {k₀ K₀ : Type} [Field k₀] [Field K₀] [Algebra k₀ K₀]
  (D₀ : Fin n → Derivation k₀ K₀ K₀)

theorem regular_iff (m : ℕ) (g : K₀) :
    Regular D₀ m g ↔
      ∀ A : ValuationSubring K₀, IsDiscreteValuationRing A →
        (∀ c : k₀, algebraMap k₀ K₀ c ∈ A) → LocalRegular A D₀ m g :=
  Iff.rfl

/-- It suffices, at every relevant DVR, either to have integral
coefficient and unit entries or to pay m powers of a uniformizer. -/
theorem regular_weighted_log (x : Fin n → K₀) (hx : ∀ j, x j ≠ 0)
    (m : ℕ) (g : K₀)
    (h : ∀ A : ValuationSubring K₀, IsDiscreteValuationRing A →
      (∀ c : k₀, algebraMap k₀ K₀ c ∈ A) →
      (g ∈ A ∧ ∀ j, x j ∈ A ∧ (x j)⁻¹ ∈ A) ∨
      (∃ π : A, Irreducible π ∧ g/(π:K₀)^m ∈ A)) :
    Regular D₀ m (g * (logDet D₀ x)^m) := by
  apply (regular_iff D₀ _ _).mpr
  intro A dvr hk
  rcases h A dvr hk with ⟨hg,hu⟩ | ⟨π,hπ,hg⟩
  · exact ((all_units A D₀ x (fun j => (hu j).1)
      (fun j => (hu j).2)).pow_one m).mul_left hg
  · exact weighted_log A D₀ x hx hπ hg

theorem regular_log_of_nonunit (x : Fin n → K₀) (hx : ∀ j, x j ≠ 0)
    (g : K₀)
    (h : ∀ A : ValuationSubring K₀, IsDiscreteValuationRing A →
      (∀ c : k₀, algebraMap k₀ K₀ c ∈ A) →
      (g ∈ A ∧ ∀ j, x j ∈ A ∧ (x j)⁻¹ ∈ A) ∨ g ∈ A.nonunits) :
    Regular D₀ 1 (g * logDet D₀ x) := by
  apply (regular_iff D₀ _ _).mpr
  intro A dvr hk
  rcases h A dvr hk with ⟨hg,hu⟩ | hg
  · exact (all_units A D₀ x (fun j => (hu j).1) (fun j => (hu j).2)).mul_left hg
  · exact weighted_log_of_nonunit A D₀ x hx hg

end Released

end ER.LogFrame


namespace ER.LogFrame

open Finset Matrix

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {n : ℕ}

/-- A finite sum, with one distinguished initial term, is an integral
multiple of one of its terms. The multiplier can be zero. -/
private theorem select_term (O : ValuationSubring K) {ι : Type*}
    (s : Finset ι) (b : K) (f : ι → K) :
    (∃ a ∈ O, b + ∑ i ∈ s, f i = a*b) ∨
      (∃ i ∈ s, ∃ a ∈ O, b + ∑ j ∈ s, f j = a*f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl ⟨1,O.one_mem,by simp⟩
  | insert i s hi ih =>
    rw [sum_insert hi,add_comm (f i),← add_assoc]
    rcases comparable O (b + ∑ j ∈ s, f j) (f i) with ⟨a,ha,h⟩ | ⟨a,ha,h⟩
    · exact Or.inr ⟨i,mem_insert_self _ _,a+1,add_mem ha O.one_mem,by rw [h,add_mul,one_mul]⟩
    · have eq : b + ∑ j ∈ s, f j + f i = (1+a) * (b + ∑ j ∈ s, f j) := by
        rw [h,add_mul,one_mul]
      rcases ih with ⟨t,ht,hh⟩ | ⟨j,hj,t,ht,hh⟩
      · exact Or.inl ⟨(1+a)*t,mul_mem (add_mem O.one_mem ha) ht,by rw [eq,hh,mul_assoc]⟩
      · exact Or.inr ⟨j,mem_insert_of_mem hj,(1+a)*t,mul_mem (add_mem O.one_mem ha) ht,
          by rw [eq,hh,mul_assoc]⟩

private theorem scaled_frame (O : ValuationSubring K) (D : Fin n → Derivation k K K)
    (u : Fin n → O) (a : Fin n → K) (ha : ∀ i, a i ∈ O)
    (M : Matrix (Fin n) (Fin n) K)
    (hm : ∀ i j, M i j = a i * D j (u i : K)) :
    ∃ b ∈ O, M.det = b * (Matrix.of fun i j => D i (u j : K)).det := by
  let J := Matrix.of fun i j => D i (u j : K)
  have eq : M = Matrix.of fun i j => a i * Jᵀ i j := by
    ext i j
    exact hm i j
  refine ⟨∏ i, a i, prod_mem (fun i _ => ha i),?_⟩
  rw [eq,det_mul_column,det_transpose]

/-- The integral tuple in the simple-pole witness can be chosen from
the actual unit factors of the input functions, with at most one of
those factors replaced by the uniformizer. The selected position is i. -/
theorem simple_pole_pivot (O : ValuationSubring K) (D : Fin n → Derivation k K K)
    [IsDiscreteValuationRing O] (hn : 0 < n) (x : Fin n → K)
    (hx : ∀ j, x j ≠ 0) {π : O} (hπ : Irreducible π) :
    ∃ (u : Fin n → O) (a : O) (i : Fin n) (z : Fin n → ℤ),
      (∀ j, IsUnit (u j) ∧ x j = (u j : K)*(π:K)^(z j)) ∧
      ((π:K) * logDet D x = (a:K) * (Matrix.of fun h j => D h (u j : K)).det ∨
       (π:K) * logDet D x = (a:K) *
         (Matrix.of fun h j => D h ((Function.update u i π j : O) : K)).det) := by
  choose z U hU using fun j =>
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ (hx j)
  simp only [Units.smul_def,Algebra.smul_def,O.algebraMap_apply] at hU
  let u : Fin n → O := fun i => U i
  have facts (j : Fin n) : IsUnit (u j) ∧ x j = (u j : K)*(π:K)^(z j) :=
    ⟨(U j).isUnit,hU j⟩
  have hp : (π:K) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  let a := fun i => (u i : K)⁻¹
  have ha (i : Fin n) : a i ∈ O := by
    apply O.mem_of_valuation_le_one
    unfold a u
    rw [map_inv₀,O.valuation_unit,inv_one]
  let A := Matrix.of fun i j => a i * D j (u i : K)
  let v := fun j => D j (π:K)
  let c := fun i => (z i:K)/(π:K)
  have expansion : (π:K) * logDet D x =
      (π:K)*A.det + ∑ i, (z i:K)*(A.updateRow i v).det := by
    have eq : (Matrix.of fun i j => D i (x j) / x j)ᵀ =
        Matrix.of fun i j => A i j + c i * v j := by
      ext i j
      have hu : (u i:K) ≠ 0 := fun h => (facts i).1.ne_zero (Subtype.ext h)
      change D j (x i) / x i = (u i:K)⁻¹ * D j (u i:K) + c i * v j
      rw [(facts i).2,log_deriv_unit_pow (D j) hu hp]
      simp [c,v,div_eq_mul_inv,mul_comm]
    unfold logDet
    rw [← det_transpose,eq,det_rank_one,mul_add,Finset.mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [← mul_assoc]
    unfold c
    rw [mul_div_cancel₀ _ hp]
  rcases select_term O univ ((π:K)*A.det) (fun i => (z i:K)*(A.updateRow i v).det) with
    ⟨t,ht,h⟩ | ⟨i,_,t,ht,h⟩
  · obtain ⟨b,hb,eq⟩ := scaled_frame O D u a ha A (fun _ _ => rfl)
    refine ⟨u,⟨t*((π:K)*b),mul_mem ht (mul_mem π.property hb)⟩,⟨0,hn⟩,z,facts,Or.inl ?_⟩
    rw [expansion,h,eq]
    dsimp
    ring
  · have ha' (j : Fin n) : Function.update a i 1 j ∈ O := by
      by_cases hji : j = i
      · simp [hji]
      · simpa [hji] using ha j
    obtain ⟨b,hb,eq⟩ := scaled_frame O D (Function.update u i π)
      (Function.update a i 1) ha' (A.updateRow i v) (by
        intro j l
        by_cases hji : j = i
        · simp [hji,v]
        · simp [hji,A])
    refine ⟨u,⟨t*((z i:K)*b),mul_mem ht (mul_mem (intCast_mem O _) hb)⟩,i,z,facts,Or.inr ?_⟩
    rw [expansion,h,eq]
    dsimp
    ring

end ER.LogFrame

