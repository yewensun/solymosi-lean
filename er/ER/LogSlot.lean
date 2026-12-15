import ER.LogFrame
import ER.SweepFrame

/-!
# Bivariate slot changes in a logarithmic Jacobian

A slot consists of a free coordinate and a partner already available at
that stage of a sweep. Only the differential of the partner needs to be
in the span of earlier differentials. The partner may therefore be an
implicitly solved output of an earlier polynomial equation.

The triangular change of variables is an identity over a field. The DVR
enters only when invoking the one-uniformizer bound in ER.LogFrame.
-/

noncomputable section

namespace ER.LogSlot

open Finset MvPolynomial
open ER.LogFrame

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}

/-- The bivariate chain rule in the function field. -/
theorem chain_rule (d : Derivation k K K) (x y : K) (P : MvPolynomial (Fin 2) k) :
    d (aeval ![x,y] P) =
      d x * aeval ![x,y] (pderiv 0 P) + d y * aeval ![x,y] (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [d.map_algebraMap]
  | add P Q hp hq =>
    simp only [map_add,hp,hq]
    ring
  | mul_X P j hp =>
    fin_cases j <;>
      simp [pderiv_X,d.leibniz,smul_eq_mul,hp] <;> ring

/-- The coefficient of dx in the logarithmic differential of P. -/
abbrev logPartial (P : MvPolynomial (Fin 2) k) (x y : K) : K :=
  aeval ![x,y] (pderiv 0 P) / aeval ![x,y] P

theorem log_chain_rule (d : Derivation k K K) (x y : K) (P : MvPolynomial (Fin 2) k) :
    d (aeval ![x,y] P) / aeval ![x,y] P =
      d x * logPartial P x y + d y * (aeval ![x,y] (pderiv 1 P) / aeval ![x,y] P) := by
  rw [chain_rule,add_div]
  simp only [logPartial,mul_div_assoc]

/-- Differential dependence, with all coefficients in K. This does not
require the indicated coordinates to form a transcendence basis. -/
def DifferentialSpan (D : Fin n → Derivation k K K) (f : Fin n → K)
    (s : Finset (Fin n)) (y : K) : Prop :=
  ∃ c : Fin n → K, (∀ t ∉ s, c t = 0) ∧ ∀ i, D i y = ∑ t, D i (f t) * c t

abbrev Earlier (D : Fin n → Derivation k K K) (f : Fin n → K) (j : Fin n) (y : K) :=
  DifferentialSpan D f (Iio j) y

namespace DifferentialSpan

variable {D : Fin n → Derivation k K K} {f : Fin n → K}
variable {s t : Finset (Fin n)} {x y u v : K}

theorem mono (h : DifferentialSpan D f s y) (hst : s ⊆ t) :
    DifferentialSpan D f t y := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨c,fun i hi => hc i (fun hi' => hi (hst hi')),he⟩

theorem of_constant (a : k) : DifferentialSpan D f s (algebraMap k K a) := by
  exact ⟨fun _ => 0,fun _ _ => rfl,fun i => by simp [(D i).map_algebraMap]⟩

theorem of_mem {j : Fin n} (hj : j ∈ s) : DifferentialSpan D f s (f j) := by
  refine ⟨fun t => if t = j then 1 else 0,?_,?_⟩
  · intro t ht
    simp [show t ≠ j from fun h => ht (h ▸ hj)]
  · intro i
    simp [mul_ite]

theorem earlier {j : Fin n}
    (h : (∃ a : k, y = algebraMap k K a) ∨ (∃ t < j, y = f t)) :
    Earlier D f j y := by
  rcases h with ⟨a,rfl⟩ | ⟨t,ht,rfl⟩
  · exact of_constant a
  · exact of_mem (mem_Iio.mpr ht)

theorem eval (hx : DifferentialSpan D f s x) (hy : DifferentialSpan D f s y)
    (P : MvPolynomial (Fin 2) k) : DifferentialSpan D f s (aeval ![x,y] P) := by
  obtain ⟨a,ha,ea⟩ := hx
  obtain ⟨b,hb,eb⟩ := hy
  refine ⟨fun t => a t * aeval ![x,y] (pderiv 0 P) + b t * aeval ![x,y] (pderiv 1 P),?_,?_⟩
  · intro t ht
    simp [ha t ht,hb t ht]
  · intro i
    rw [chain_rule,ea,eb,Finset.sum_mul,Finset.sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring

/-- Recover a partner from a noncritical equation P(x,y)=u without
selecting a rational branch of the algebraic function y. -/
theorem solve_right (hx : DifferentialSpan D f s x) (hu : DifferentialSpan D f s u)
    (P : MvPolynomial (Fin 2) k) (h : aeval ![x,y] P = u)
    (hne : aeval ![x,y] (pderiv 1 P) ≠ 0) :
    DifferentialSpan D f s y := by
  obtain ⟨a,ha,ea⟩ := hx
  obtain ⟨b,hb,eb⟩ := hu
  refine ⟨fun t => (b t - a t * aeval ![x,y] (pderiv 0 P)) /
    aeval ![x,y] (pderiv 1 P),?_,?_⟩
  · intro t ht
    simp [ha t ht,hb t ht]
  · intro i
    have rel := chain_rule (D i) x y P
    rw [h] at rel
    simp only [← mul_div_assoc,← Finset.sum_div,mul_sub,← mul_assoc,Finset.sum_sub_distrib,
      ← Finset.sum_mul,← ea,← eb]
    apply (eq_div_iff hne).mpr
    linear_combination -rel

theorem solve_left (hy : DifferentialSpan D f s y) (hu : DifferentialSpan D f s u)
    (P : MvPolynomial (Fin 2) k) (h : aeval ![x,y] P = u)
    (hne : aeval ![x,y] (pderiv 0 P) ≠ 0) :
    DifferentialSpan D f s x := by
  obtain ⟨a,ha,ea⟩ := hy
  obtain ⟨b,hb,eb⟩ := hu
  refine ⟨fun t => (b t - a t * aeval ![x,y] (pderiv 1 P)) /
    aeval ![x,y] (pderiv 0 P),?_,?_⟩
  · intro t ht
    simp [ha t ht,hb t ht]
  · intro i
    have rel := chain_rule (D i) x y P
    rw [h] at rel
    simp only [← mul_div_assoc,← Finset.sum_div,mul_sub,← mul_assoc,Finset.sum_sub_distrib,
      ← Finset.sum_mul,← ea,← eb]
    apply (eq_div_iff hne).mpr
    linear_combination -rel

/-- At a collision, three known differentials determine the fourth. -/
theorem collision (hx : DifferentialSpan D f s x) (hu : DifferentialSpan D f s u)
    (hv : DifferentialSpan D f s v) (P : MvPolynomial (Fin 2) k)
    (h : aeval ![x,y] P = aeval ![u,v] P) (hne : aeval ![x,y] (pderiv 1 P) ≠ 0) :
    DifferentialSpan D f s y :=
  hx.solve_right (hu.eval hv P) P h hne

end DifferentialSpan

/-- A triangular column replacement with an arbitrary leading coefficient
in every column. No nonsingularity assumption is necessary. -/
theorem triangular_det (A M : Matrix (Fin n) (Fin n) K) (a : Fin n → K)
    (h : ∀ j, ∃ c : Fin n → K, (∀ t, j ≤ t → c t = 0) ∧
      ∀ i, M i j = A i j * a j + ∑ t, A i t * c t) :
    M.det = A.det * ∏ i, a i := by
  choose c hc hm using h
  let T := Matrix.of fun i j => (if i = j then a j else 0) + c j i
  have upper : T.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    simp [T,hji.ne',hc j i hji.le]
  have he : M = A * T := by
    ext i j
    rw [Matrix.mul_apply,hm]
    simp [T,mul_add,mul_ite,sum_add_distrib]
  rw [he,Matrix.det_mul,Matrix.det_of_isUpperTriangular upper]
  congr 1
  apply prod_congr rfl
  intro i _
  simp [T,hc i i le_rfl]


variable (D : Fin n → Derivation k K K) (s : Finset (Fin n))
  (f y : Fin n → K) (R : Fin n → MvPolynomial (Fin 2) k)

/-- Replace a chosen coordinate by the value of its slot polynomial.
Coordinates outside s remain unchanged. -/
def transform (j : Fin n) : K :=
  if j ∈ s then aeval ![f j,y j] (R j) else f j

/-- The determinant of the resulting mixed differential form. In the
product only the derivative in the free variable survives. -/
theorem sweep_det_of_span (hprev : ∀ j ∈ s, Earlier D f j (y j)) :
    mixedDet D s (transform s f y R) =
      (Matrix.of fun i j => D i (f j)).det * ∏ j ∈ s, logPartial (R j) (f j) (y j) := by
  let a := fun j => if j ∈ s then logPartial (R j) (f j) (y j) else 1
  have ha : ∏ j, a j = ∏ j ∈ s, logPartial (R j) (f j) (y j) :=
    Finset.prod_ite_mem_eq _ _
  rw [← ha]
  unfold mixedDet
  apply triangular_det
  intro j
  by_cases hj : j ∈ s
  · obtain ⟨c,hc,eq⟩ := hprev j hj
    let b := aeval ![f j,y j] (pderiv 1 (R j)) / aeval ![f j,y j] (R j)
    refine ⟨fun t => c t * b,?_,?_⟩
    · intro t ht
      simp [hc t (by simpa using ht)]
    · intro i
      simp only [Matrix.of_apply,transform,a,hj,ite_true]
      rw [log_chain_rule,eq,Finset.sum_mul]
      congr 1
      apply sum_congr rfl
      intro t _
      exact mul_assoc _ _ _
  · exact ⟨fun _ => 0,fun _ _ => rfl,fun i => by simp [transform,a,hj]⟩

theorem sweep_det
    (hprev : ∀ j ∈ s, (∃ c : k, y j = algebraMap k K c) ∨ (∃ t < j, y j = f t)) :
    mixedDet D s (transform s f y R) =
      (Matrix.of fun i j => D i (f j)).det * ∏ j ∈ s, logPartial (R j) (f j) (y j) :=
  sweep_det_of_span D s f y R (fun j hj => DifferentialSpan.earlier (hprev j hj))

theorem sweep_ne_zero (hprev : ∀ j ∈ s, Earlier D f j (y j))
    (hdet : (Matrix.of fun i j => D i (f j)).det ≠ 0)
    (hder : ∀ j ∈ s, aeval ![f j,y j] (pderiv 0 (R j)) ≠ 0)
    (hval : ∀ j ∈ s, aeval ![f j,y j] (R j) ≠ 0) :
    mixedDet D s (transform s f y R) ≠ 0 := by
  rw [sweep_det_of_span D s f y R hprev]
  exact mul_ne_zero hdet (Finset.prod_ne_zero_iff.mpr fun j hj =>
    div_ne_zero (hder j hj) (hval j hj))

section DVR

variable (O : ValuationSubring K) [IsDiscreteValuationRing O]
  (δ : Fin n → Derivation k K K) (S : Finset (Fin n))
  (x p : Fin n → K) (P : Fin n → MvPolynomial (Fin 2) k)

/-- The logarithmic pole estimate for a sweep with differential dependence
on earlier coordinates. The unselected columns are ordinary differentials. -/
theorem sweep_of_span (hprev : ∀ j ∈ S, Earlier δ x j (p j))
    (hval : ∀ j ∈ S, aeval ![x j,p j] (P j) ≠ 0)
    (hrest : ∀ j ∉ S, x j ∈ O) {π : O} (hπ : Irreducible π) :
    LocalRegular O δ 1 ((π:K) * ((Matrix.of fun i j => δ i (x j)).det *
      ∏ j ∈ S, logPartial (P j) (x j) (p j))) := by
  rw [← sweep_det_of_span δ S x p P hprev]
  apply mixed_simple_pole O δ S _ _ _ hπ
  · intro j hj
    simpa [transform,hj] using hval j hj
  · intro j hj
    simpa [transform,hj] using hrest j hj

/-- A slot partner can be a constant or any earlier free coordinate. -/
theorem sweep
    (hprev : ∀ j ∈ S, (∃ c : k, p j = algebraMap k K c) ∨ (∃ t < j, p j = x t))
    (hval : ∀ j ∈ S, aeval ![x j,p j] (P j) ≠ 0)
    (hrest : ∀ j ∉ S, x j ∈ O) {π : O} (hπ : Irreducible π) :
    LocalRegular O δ 1 ((π:K) * ((Matrix.of fun i j => δ i (x j)).det *
      ∏ j ∈ S, logPartial (P j) (x j) (p j))) :=
  sweep_of_span O δ S x p P (fun j hj => DifferentialSpan.earlier (hprev j hj)) hval hrest hπ

theorem sweep_full_of_span (hprev : ∀ j, Earlier δ x j (p j))
    (hval : ∀ j, aeval ![x j,p j] (P j) ≠ 0) {π : O} (hπ : Irreducible π) :
    LocalRegular O δ 1 ((π:K) * ((Matrix.of fun i j => δ i (x j)).det *
      ∏ j, logPartial (P j) (x j) (p j))) :=
  sweep_of_span O δ univ x p P (fun j _ => hprev j) (fun j _ => hval j)
    (by simp) hπ

theorem sweep_full
    (hprev : ∀ j, (∃ c : k, p j = algebraMap k K c) ∨ (∃ t < j, p j = x t))
    (hval : ∀ j, aeval ![x j,p j] (P j) ≠ 0) {π : O} (hπ : Irreducible π) :
    LocalRegular O δ 1 ((π:K) * ((Matrix.of fun i j => δ i (x j)).det *
      ∏ j, logPartial (P j) (x j) (p j))) :=
  sweep_full_of_span O δ x p P (fun j => DifferentialSpan.earlier (hprev j)) hval hπ

/-- A distinguished slot, leaving every other coordinate unchanged. -/
theorem single (j : Fin n) (y : K) (R : MvPolynomial (Fin 2) k)
    (hprev : Earlier δ x j y) (hval : aeval ![x j,y] R ≠ 0)
    (hrest : ∀ t, t ≠ j → x t ∈ O) {π : O} (hπ : Irreducible π) :
    LocalRegular O δ 1 ((π:K) * ((Matrix.of fun i t => δ i (x t)).det *
      (aeval ![x j,y] (pderiv 0 R) / aeval ![x j,y] R))) := by
  simpa [logPartial] using sweep_of_span O δ {j} x (fun _ => y) (fun _ => R)
    (by simpa using hprev) (by simpa using hval) (by simpa using hrest) hπ

end DVR


section Integral

variable (O : ValuationSubring K) (δ : Fin n → Derivation k K K)

/-- The ordinary Jacobian frame has integral determinant on every
integral tuple. It suffices that each derivation preserve the ring. -/
def IntegralFrame : Prop :=
  ∀ u : Fin n → O, (Matrix.of fun i j => δ i (u j : K)).det ∈ O

theorem integralFrame_of_maps (hm : ∀ i, ∀ a ∈ O, δ i a ∈ O) :
    IntegralFrame O δ := by
  intro u
  let A := Matrix.of fun i j => (⟨δ i (u j : K), hm i (u j) (u j).property⟩ : O)
  have h : (O.subtype.mapMatrix A).det ∈ O := by
    rw [← RingHom.map_det]
    exact A.det.property
  exact h

/-- A local witness can be read in any frame, after dividing by the
corresponding power of a bound on the integral determinants. -/
theorem local_quotient {q g : K} {m : ℕ}
    (hframe : ∀ u : Fin n → O, (Matrix.of fun i j => δ i (u j : K)).det / q ∈ O)
    (hg : LocalRegular O δ m g) : g / q^m ∈ O := by
  obtain ⟨a,u,rfl⟩ := hg
  rw [mul_div_assoc,← div_pow]
  exact mul_mem a.property (pow_mem (hframe u) m)

theorem local_mem (hframe : IntegralFrame O δ) {g : K} {m : ℕ}
    (hg : LocalRegular O δ m g) : g ∈ O := by
  obtain ⟨a,u,rfl⟩ := hg
  exact mul_mem a.property (pow_mem (hframe u) m)

variable (S : Finset (Fin n)) (x p : Fin n → K) (P : Fin n → MvPolynomial (Fin 2) k)

/-- When each selected value is a unit the determinant requires no
uniformizer. -/
theorem sweep_units (hprev : ∀ j ∈ S, Earlier δ x j (p j))
    (hval : ∀ j ∈ S, aeval ![x j,p j] (P j) ∈ O ∧ (aeval ![x j,p j] (P j))⁻¹ ∈ O)
    (hrest : ∀ j ∉ S, x j ∈ O) :
    LocalRegular O δ 1 ((Matrix.of fun i j => δ i (x j)).det *
      ∏ j ∈ S, logPartial (P j) (x j) (p j)) := by
  rw [← sweep_det_of_span δ S x p P hprev]
  apply mixed_integral O δ S
  · intro j
    by_cases hj : j ∈ S
    · simpa [transform,hj] using (hval j hj).1
    · simpa [transform,hj] using hrest j hj
  · intro j hj
    simpa [transform,hj] using (hval j hj).2

variable [IsDiscreteValuationRing O]

/-- Literal membership in the valuation ring for an integral frame. -/
theorem sweep_mem (hframe : IntegralFrame O δ)
    (hprev : ∀ j ∈ S, Earlier δ x j (p j))
    (hval : ∀ j ∈ S, aeval ![x j,p j] (P j) ≠ 0)
    (hrest : ∀ j ∉ S, x j ∈ O) {π : O} (hπ : Irreducible π) :
    (π:K) * (Matrix.of fun i j => δ i (x j)).det *
      (∏ j ∈ S, aeval ![x j,p j] (pderiv 0 (P j)) / aeval ![x j,p j] (P j)) ∈ O := by
  rw [mul_assoc]
  exact local_mem O δ hframe (sweep_of_span O δ S x p P hprev hval hrest hπ)

/-- For unselected coordinates that may have poles, use their logarithmic
differentials. No condition on their valuations is needed. -/
theorem sweep_log_rest (hprev : ∀ j ∈ S, Earlier δ x j (p j))
    (hval : ∀ j ∈ S, aeval ![x j,p j] (P j) ≠ 0)
    (hrest : ∀ j ∉ S, x j ≠ 0) {π : O} (hπ : Irreducible π) :
    LocalRegular O δ 1 ((π:K) * ((Matrix.of fun i j => δ i (x j)).det *
      ∏ j, if j ∈ S then logPartial (P j) (x j) (p j) else (x j)⁻¹)) := by
  let Q := fun j => if j ∈ S then P j else X (0 : Fin 2)
  let y := fun j => if j ∈ S then p j else algebraMap k K 0
  have eq (j : Fin n) : logPartial (Q j) (x j) (y j) =
      if j ∈ S then logPartial (P j) (x j) (p j) else (x j)⁻¹ := by
    by_cases hj : j ∈ S <;> simp [Q,y,hj,logPartial]
  have hy (j : Fin n) : Earlier δ x j (y j) := by
    unfold y
    split
    · exact hprev j ‹_›
    · exact DifferentialSpan.of_constant _
  have hv (j : Fin n) : aeval ![x j,y j] (Q j) ≠ 0 := by
    by_cases hj : j ∈ S
    · simpa [Q,y,hj] using hval j hj
    · simpa [Q,y,hj] using hrest j hj
  simpa only [eq] using sweep_full_of_span O δ x y Q hy hv hπ

end Integral


/-! ## Algebraic partners

Cramer's formula recovers the coordinates of the differential. An
algebraic function of the preceding entries has zero cofactor at every
other position, by ER.SweepFrame.Fixed.zero. -/

section Algebraic

open ER.FormFrame ER.SweepFrame

variable {F L : Type} [Field F] [Field L] [Algebra F L] [CharZero F]
  {δ : Fin n → Derivation F L L} {x : Fin n → L}
  {S : Finset (Fin n)} {p : L}

theorem DifferentialSpan.of_fixed (hdet : (jacobian δ x).det ≠ 0)
    (hfixed : ∀ j ∉ S, Fixed F x j p) : DifferentialSpan δ x S p := by
  let A := jacobian δ x
  let v := fun i => δ i p
  have hA : A.det ≠ 0 := hdet
  refine ⟨fun j => A.cramer v j / A.det,?_,?_⟩
  · intro j hj
    have eq : A.cramer v j = cofactor δ x j p := by
      rw [Matrix.cramer_apply,cofactor_apply]
      congr 1
      ext i t
      by_cases ht : t = j <;> simp [A,v,jacobian,ht]
    simp [eq,(hfixed j hj).zero δ]
  · intro i
    have rel := congrFun (A.mulVec_cramer v) i
    change (∑ j, δ i (x j) * A.cramer v j) = A.det * δ i p at rel
    simp only [← mul_div_assoc,← Finset.sum_div,rel]
    exact (mul_div_cancel_left₀ _ hA).symm

theorem DifferentialSpan.of_isAlgebraic (hdet : (jacobian δ x).det ≠ 0)
    (halg : IsAlgebraic (IntermediateField.adjoin F (x '' (S : Set (Fin n)))) p) :
    DifferentialSpan δ x S p := by
  apply DifferentialSpan.of_fixed hdet
  intro j hj
  let A := IntermediateField.adjoin F (x '' (S : Set (Fin n)))
  let B := IntermediateField.adjoin F (x '' {j}ᶜ)
  have le : A ≤ B := by
    apply IntermediateField.adjoin.mono
    apply Set.image_mono
    intro i hi
    change i ≠ j
    exact fun h => hj (h ▸ hi)
  let : Algebra A B := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change IsAlgebraic A p at halg
  exact halg.tower_top B

theorem sweep_algebraic (O : ValuationSubring L) [IsDiscreteValuationRing O]
    (D : Fin n → Derivation F L L) (s : Finset (Fin n))
    (f y : Fin n → L) (R : Fin n → MvPolynomial (Fin 2) F)
    (hdet : (jacobian D f).det ≠ 0)
    (hprev : ∀ j ∈ s,
      IsAlgebraic (IntermediateField.adjoin F (f '' (Iio j : Finset (Fin n)))) (y j))
    (hval : ∀ j ∈ s, aeval ![f j,y j] (R j) ≠ 0)
    (hrest : ∀ j ∉ s, f j ∈ O) {π : O} (hπ : Irreducible π) :
    LocalRegular O D 1 ((π:L) * ((jacobian D f).det *
      ∏ j ∈ s, logPartial (R j) (f j) (y j))) :=
  sweep_of_span O D s f y R
    (fun j hj => DifferentialSpan.of_isAlgebraic hdet (hprev j hj)) hval hrest hπ

end Algebraic

end ER.LogSlot

