import Solymosi.Descent

/-!
# Rational coefficients and sums and differences of squares

These deductions separate the two expansion inputs. The Ruzsa estimate
uses only the bound for the sum of two nonlinear polynomials.
-/

namespace Solymosi

open Finset ER.NF
open scoped Pointwise
universe u

/-- Uniform expansion with both coefficients and inputs in the number field. -/
def DiagonalOver : Prop :=
  ∀ d l : ℕ, 0 < d → 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ (K : Type u) [Field K] [NumberField K] [DecidableEq K], Module.finrank ℚ K ≤ l →
    ∀ F : MvPolynomial (Fin 2) K, F.totalDegree ≤ d → ¬ ExceptionalOver F →
    ∀ A : Finset K, 0 < A.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A ×ˢ A).image (fun z => MvPolynomial.eval ![z.1,z.2] F)).card : ℝ)

/-- The single-set estimate for polynomials and sets over the rationals. -/
def RationalDiagonal : Prop :=
  ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ F : MvPolynomial (Fin 2) ℚ, F.totalDegree ≤ d → ¬ ExceptionalOver F →
    ∀ A : Finset ℚ, 0 < A.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A ×ˢ A).image (fun z => MvPolynomial.eval ![z.1,z.2] F)).card : ℝ)

/-- Ruzsa's sumset bound and its difference-set companion, uniformly over
number fields of bounded degree. -/
def Ruzsa : Prop :=
  ∀ l : ℕ, 0 < l → ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ (K : Type u) [Field K] [NumberField K] [DecidableEq K], Module.finrank ℚ K ≤ l →
    ∀ E : Finset K, 0 < E.card → (∀ x ∈ E, IsSquare x) →
      c * (E.card : ℝ) ^ (2 - ε) ≤ ((E + E).card : ℝ) ∧
      c * (E.card : ℝ) ^ (2 - ε) ≤ ((E - E).card : ℝ)

/-- Ruzsa's conjecture for integer squares, with both signs. -/
def IntegerRuzsa : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ E : Finset ℤ, 0 < E.card → (∀ x ∈ E, IsSquare x) →
      c * (E.card : ℝ) ^ (2 - ε) ≤ ((E + E).card : ℝ) ∧
      c * (E.card : ℝ) ^ (2 - ε) ≤ ((E - E).card : ℝ)

namespace Corollaries
variable {K : Type u} [Field K] [NumberField K]

/-- An arbitrary number field is realized as a subfield of the complex numbers
without changing the degree. -/
theorem inputs {l : ℕ} (hl : Module.finrank ℚ K ≤ l) (f : K →ₐ[ℚ] ℂ)
    (A : Finset K) : Inputs l (A.image f) (A.image f) := by
  let e : K ≃ₗ[ℚ] f.fieldRange := (AlgEquiv.ofInjectiveField f).toLinearEquiv
  have ha (x : ℂ) (hx : x ∈ A.image f) : x ∈ f.fieldRange := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact AlgHom.mem_fieldRange.mpr ⟨a,rfl⟩
  exact ⟨f.fieldRange,e.finiteDimensional,e.finrank_eq ▸ hl,ha,ha⟩

/-- The image of the complex grid is contained in the embedded value set. -/
theorem compare [DecidableEq K] (f : K →ₐ[ℚ] ℂ) (A : Finset K)
    (F : MvPolynomial (Fin 2) K) :
    imageSize (MvPolynomial.map f.toRingHom F) (A.image f) (A.image f) ≤
      ((A ×ˢ A).image (fun z => MvPolynomial.eval ![z.1,z.2] F)).card := by
  let _ : Algebra K ℂ := f.toRingHom.toAlgebra
  let S := (A ×ˢ A).image (fun z => MvPolynomial.eval ![z.1,z.2] F)
  refine le_trans ?_ (card_image_le (s := S) (f := f))
  apply card_le_card
  intro t ht
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨_, mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩, rfl⟩,
    (Descent.map_value F a b).symm⟩

omit [NumberField K] in
/-- A single root per square, including zero when it occurs. -/
theorem representatives [DecidableEq K] (E : Finset K) (h : ∀ x ∈ E, IsSquare x) :
    ∃ A : Finset K, A.card = E.card ∧ ∀ x ∈ A, x^2 ∈ E := by
  choose r hr using fun x : E => IsSquare.exists_sq x.val (h x x.property)
  have hi : Function.Injective r := by
    intro x y hxy
    exact Subtype.ext (by rw [hr x,hr y,hxy])
  refine ⟨E.attach.image r, by rw [card_image_of_injective _ hi, card_attach], ?_⟩
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  rw [← hr]
  exact a.property

end Corollaries

theorem Diagonal.over (h : Diagonal) : DiagonalOver.{u} := by
  intro d l hd hl ε hε
  obtain ⟨c,hc,hb⟩ := h d l hd hl ε hε
  refine ⟨c,hc,?_⟩
  intro K _ _ _ hK F hdF hn A ha
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let _ : Algebra K ℂ := f.toRingHom.toAlgebra
  have he : (A.image f).card = A.card := card_image_of_injective _ f.injective
  have hd' : (MvPolynomial.map (algebraMap K ℂ) F).totalDegree ≤ d := by
    unfold MvPolynomial.totalDegree
    rw [MvPolynomial.support_map_of_injective F (algebraMap K ℂ).injective]
    exact hdF
  have hb' := hb _ hd' (mt (exceptional_map_iff F).mp hn) _ (Corollaries.inputs hK f A)
    (by rwa [he])
  rw [he] at hb'
  exact hb'.trans (Nat.cast_le.mpr (Corollaries.compare f A F))

theorem Diagonal.rational (h : Diagonal) : RationalDiagonal := by
  intro d hd ε hε
  obtain ⟨c,hc,hb⟩ := h.over d 1 hd (by decide) ε hε
  exact ⟨c,hc,hb ℚ (by simp)⟩

/-- Take the two nonlinear summands to be T² and ±T². -/
theorem NonlinearSum.ruzsa (h : NonlinearSum) : Ruzsa.{u} := by
  intro l hl ε hε
  obtain ⟨c,hc,hb⟩ := h 2 l (by decide) hl ε hε
  refine ⟨c,hc,?_⟩
  intro K _ _ _ hK E he hs
  obtain ⟨A,ha,hmem⟩ := Corollaries.representatives E hs
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hi := Corollaries.inputs hK f A
  have hcard : (A.image f).card = E.card := (card_image_of_injective _ f.injective).trans ha
  let P := (Polynomial.X : Polynomial ℂ)^2
  have dp : P.natDegree = 2 := Polynomial.natDegree_X_pow _
  have dn : (-P).natDegree = 2 := by rw [Polynomial.natDegree_neg,dp]
  have bound (Q : Polynomial ℂ) (hq : Q.natDegree = 2) (S : Finset K)
      (hm : ∀ x ∈ A, ∀ y ∈ A, P.eval (f x) + Q.eval (f y) ∈ S.image f) :
      c * (E.card : ℝ) ^ (2 - ε) ≤ (S.card : ℝ) := by
    have h₀ := hb P Q dp.le hq.le dp.ge hq.ge _ _ hi (by rwa [hcard]) rfl
    rw [hcard] at h₀
    refine h₀.trans (Nat.cast_le.mpr ((card_le_card ?_).trans
      (card_image_le (s := S) (f := f))))
    intro z hz
    obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact hm x hx y hy
  constructor
  · apply bound P dp
    intro x hx y hy
    exact mem_image.mpr ⟨x^2 + y^2, mem_add.mpr ⟨_,hmem x hx,_,hmem y hy,rfl⟩,
      by simp [P]⟩
  · apply bound (-P) dn
    intro x hx y hy
    exact mem_image.mpr ⟨x^2 - y^2, mem_sub.mpr ⟨_,hmem x hx,_,hmem y hy,rfl⟩,
      by simp [P, sub_eq_add_neg]⟩

/-- Integer squares are rational squares, with the same sum and difference
cardinalities after embedding. -/
theorem Ruzsa.integer (h : Ruzsa.{0}) : IntegerRuzsa := by
  intro ε hε
  obtain ⟨c,hc,hb⟩ := h 1 (by decide) ε hε
  refine ⟨c,hc,?_⟩
  intro E he hs
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hcard : (E.image f).card = E.card := card_image_of_injective _ Int.cast_injective
  have hs' : ∀ x ∈ E.image f, IsSquare x := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact IsSquare.map f (hs a ha)
  have ht := hb ℚ (by simp) _ (by rwa [hcard]) hs'
  rw [hcard] at ht
  constructor
  · refine ht.1.trans (Nat.cast_le.mpr ?_)
    rw [← image_add f]
    exact card_image_le
  · refine ht.2.trans (Nat.cast_le.mpr ((card_le_card ?_).trans
      (card_image_le (s := E - E) (f := f))))
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨a - b,mem_sub.mpr ⟨a,ha,b,hb,rfl⟩,map_sub f a b⟩

theorem NonlinearSum.integerRuzsa (h : NonlinearSum) : IntegerRuzsa :=
  h.ruzsa.integer

end Solymosi
