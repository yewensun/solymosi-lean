import ER.VertexSystem
import ER.SmoothPerturb

/-!
# Perturbing a nonsingular vertex assignment

Extend the field of a given solution by an independent tuple before
applying the formal implicit lifting theorem. Every nonvanishing test
on the original solution is preserved, including the chosen minor.
The complementary vertices supply the expected transcendence degree
and include every pinned coordinate.
-/

noncomputable section

namespace ER.SeriesLift

open MvPolynomial IntermediateField

variable {ι σ k S : Type} [Field k] [Field S] [Algebra k S]
variable [Fintype σ] [DecidableEq σ]

/-- The determinant test is one polynomial in the coordinates. -/
def jacobianMinor (P : σ → MvPolynomial ι k) (f : σ → ι) : MvPolynomial ι k :=
  (Matrix.of fun i j => pderiv (f j) (P i)).det

theorem aeval_jacobianMinor (P : σ → MvPolynomial ι k) (f : σ → ι) (x : ι → S) :
    aeval x (jacobianMinor P f) = (Matrix.of fun i j => aeval x (pderiv (f j) (P i))).det :=
  (aeval x : MvPolynomial ι k →ₐ[k] S).toRingHom.map_det
    (Matrix.of fun i j => pderiv (f j) (P i))

/-- A version of perturbation that does not require independent parameters
in the field of the initial solution. -/
theorem perturb_field_of_point (P : σ → MvPolynomial ι k) (f : σ ↪ ι) (x : ι → S)
    (hx : ∀ i, aeval x (P i) = 0) (hdet : aeval x (jacobianMinor P f) ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (w : ι → E),
      (∀ i, aeval w (P i) = 0) ∧
      (∀ Q : MvPolynomial ι k, aeval x Q ≠ 0 → aeval w Q ≠ 0) ∧
      AlgebraicIndependent k (w ∘ (Subtype.val : {i // i ∉ Set.range f} → ι)) ∧
      adjoin k (Set.range w) = ⊤ := by
  obtain ⟨L,fL,aL,y,hy⟩ := independent_field S ι
  let _ : Algebra k L := ((algebraMap S L).comp (algebraMap k S)).toAlgebra
  let _ : IsScalarTower k S L := .of_algebraMap_eq fun _ => rfl
  let j := IsScalarTower.toAlgHom k S L
  have hi : AlgebraicIndependent k y := hy.restrictScalars (algebraMap k S).injective
  have he (Q : MvPolynomial ι k) : aeval (j ∘ x) Q = j (aeval x Q) :=
    (comp_aeval_apply x j Q).symm
  have hn (Q : MvPolynomial ι k) (hq : aeval x Q ≠ 0) : aeval (j ∘ x) Q ≠ 0 := by
    rw [he]
    exact (map_ne_zero_iff j j.injective).mpr hq
  have hz (i : σ) : aeval (j ∘ x) (P i) = 0 := by rw [he,hx,map_zero]
  have hd := hn _ hdet
  rw [aeval_jacobianMinor] at hd
  obtain ⟨E,fE,aE,w,hw,ho,ha,hg⟩ := perturb_field P f (j ∘ x) y hz hi hd
  exact ⟨E,fE,aE,w,hw,fun Q hq => ho Q (hn Q hq),ha,hg⟩

end ER.SeriesLift

namespace ER.Program

open MvPolynomial IntermediateField

variable {a b m : ℕ} {k E : Type} [Field k] [Field E] [Algebra k E]

/-- One deleted vertex per gate leaves the dimension of the program. -/
theorem vertex_complement_trdeg (p : Fin m ↪ Vertex a b m) (w : Vertex a b m → E)
    (hi : AlgebraicIndependent k (w ∘ (Subtype.val :
      {i // i ∉ Set.range p} → Vertex a b m))) : ↑(dim a b m) ≤ Algebra.trdeg k E := by
  classical
  have h : Cardinal.mk ↥(Set.range p)ᶜ ≤ Algebra.trdeg k E := hi.cardinalMk_le_trdeg
  have hd : Fintype.card (Vertex a b m) - Fintype.card (Fin m) = dim a b m := by
    simp only [Vertex,Fintype.card_sum,Fintype.card_fin,dim]
    omega
  rwa [Cardinal.mk_fintype,Fintype.card_compl_set,Fintype.card_range p,hd] at h

variable (g : Program a b m)

theorem vertex_independent_pins (p : Fin m ↪ Vertex a b m) (w : Vertex a b m → E)
    (hpin : Function.Injective g.pin) (hp : ∀ i j, p i ≠ g.pin j)
    (hi : AlgebraicIndependent k (w ∘ (Subtype.val :
      {i // i ∉ Set.range p} → Vertex a b m))) : AlgebraicIndependent k (w ∘ g.pin) := by
  let f : Fin (width a b) ⊕ Fin (width a b) → {i // i ∉ Set.range p} :=
    fun j => ⟨g.pin j,fun ⟨i,h⟩ => hp i j h⟩
  have hf : Function.Injective f := fun _ _ he => hpin (congrArg Subtype.val he)
  exact hi.comp f hf

theorem vertexMinor_eval (F : Fin m → MvPolynomial (Fin 2) k) (x : Vertex a b m → E)
    (p : Fin m → Vertex a b m) :
    aeval x (SeriesLift.jacobianMinor (g.vertexPoly F) p) =
      ((g.vertexJacobian F x).submatrix id p).det :=
  SeriesLift.aeval_jacobianMinor _ _ _


/-- The minor itself proves injectivity of the chosen columns. The
complement is free under perturbation and contains all pins. -/
theorem perturb_vertex_open (F : Fin m → MvPolynomial (Fin 2) k)
    (x : Vertex a b m → E) (p : Fin m → Vertex a b m)
    (hpin : Function.Injective g.pin) (hp : ∀ i j, p i ≠ g.pin j)
    (hx : ∀ i, aeval x (g.vertexPoly F i) = 0)
    (hdet : ((g.vertexJacobian F x).submatrix id p).det ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (w : Vertex a b m → L),
      (∀ i, aeval w (g.vertexPoly F i) = 0) ∧
      (∀ Q : MvPolynomial (Vertex a b m) k, aeval x Q ≠ 0 → aeval w Q ≠ 0) ∧
      ((g.vertexJacobian F w).submatrix id p).det ≠ 0 ∧
      AlgebraicIndependent k (w ∘ g.pin) ∧ adjoin k (Set.range w) = ⊤ ∧
      ↑(dim a b m) ≤ Algebra.trdeg k L := by
  have hj : Function.Injective p := by
    intro i j he
    by_contra hn
    apply hdet
    apply Matrix.det_zero_of_column_eq hn
    intro r
    rw [Matrix.submatrix_apply,Matrix.submatrix_apply,he]
  let f : Fin m ↪ Vertex a b m := ⟨p,hj⟩
  rw [← vertexMinor_eval] at hdet
  obtain ⟨L,fL,aL,w,hw,ho,hi,hg⟩ :=
    SeriesLift.perturb_field_of_point (g.vertexPoly F) f x hx hdet
  refine ⟨L,fL,aL,w,hw,ho,?_,g.vertex_independent_pins f w hpin hp hi,hg,
    vertex_complement_trdeg f w hi⟩
  rw [← vertexMinor_eval]
  exact ho _ hdet

/-- The perturbed solution has nonzero coordinates and nonzero
outgoing Y partials, as required for the projection argument. -/
theorem perturb_vertex (F : Fin m → MvPolynomial (Fin 2) k)
    (x : Vertex a b m → E) (p : Fin m → Vertex a b m)
    (hpin : Function.Injective g.pin) (hp : ∀ i j, p i ≠ g.pin j)
    (hx : ∀ i, aeval x (g.vertexPoly F i) = 0) (hn : ∀ i, x i ≠ 0)
    (hy : ∀ i, aeval ![x (outX i),x (outY i)] (pderiv 1 (F i)) ≠ 0)
    (hdet : ((g.vertexJacobian F x).submatrix id p).det ≠ 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (w : Vertex a b m → L),
      (∀ i, aeval w (g.vertexPoly F i) = 0) ∧
      (∀ i, w i ≠ 0) ∧
      (∀ i, aeval ![w (outX i),w (outY i)] (pderiv 1 (F i)) ≠ 0) ∧
      ((g.vertexJacobian F w).submatrix id p).det ≠ 0 ∧
      AlgebraicIndependent k (w ∘ g.pin) ∧ adjoin k (Set.range w) = ⊤ ∧
      ↑(dim a b m) ≤ Algebra.trdeg k L := by
  obtain ⟨L,fL,aL,w,hw,ho,hr⟩ := g.perturb_vertex_open F x p hpin hp hx hdet
  refine ⟨L,fL,aL,w,hw,?_,?_,hr⟩
  · intro i
    simpa using ho (X i) (by rw [aeval_X]; exact hn i)
  · intro i
    rw [← aeval_vertexPair]
    apply ho
    rw [aeval_vertexPair]
    exact hy i

end ER.Program
