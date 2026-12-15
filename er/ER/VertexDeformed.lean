import ER.VertexSystem
import ER.SeriesLift

/-!
# Deformation of a pinned replacement program

The parameter is the variable `none`. Every vertex not on either boundary
has its own internal variable. All other vertex coordinates are fixed at
their given values. The Jacobian after this substitution is the restriction
of the original vertex Jacobian to the internal columns.
-/

noncomputable section

namespace ER.Program

open MvPolynomial (aeval pderiv C eval₂Hom)

variable {a b m : ℕ} (g : Program a b m) {k T S : Type}

/-- A vertex that is neither a starting vertex nor a final vertex. -/
abbrev Internal := {i : Vertex a b m // ∀ j, i ≠ g.pin j}

section
variable [CommRing T] [CommRing S] [Algebra T S]

/-- Fill the nonboundary vertices by `x` and read the others from `pin`. -/
def fillVertex (pin : Vertex a b m → T) (x : g.Internal → S) : Vertex a b m → S :=
  fun i => if h : ∀ j, i ≠ g.pin j then x ⟨i,h⟩ else algebraMap T S (pin i)

@[simp] theorem fillVertex_internal (pin : Vertex a b m → T) (x : g.Internal → S)
    (i : g.Internal) : g.fillVertex pin x i.val = x i := by
  rw [fillVertex, dite_eq_left i.property]

@[simp] theorem fillVertex_pin (pin : Vertex a b m → T) (x : g.Internal → S)
    (j : Fin (width a b) ⊕ Fin (width a b)) :
    g.fillVertex pin x (g.pin j) = algebraMap T S (pin (g.pin j)) := by
  rw [fillVertex, dite_eq_right (fun h => h j rfl)]

theorem fillVertex_restrict (pin : Vertex a b m → T) (w : Vertex a b m → S)
    (hw : ∀ j, w (g.pin j) = algebraMap T S (pin (g.pin j))) :
    g.fillVertex pin (w ∘ Subtype.val) = w := by
  funext i
  by_cases h : ∀ j, i ≠ g.pin j
  · exact g.fillVertex_internal pin _ ⟨i,h⟩
  · push Not at h
    obtain ⟨j,rfl⟩ := h
    rw [fillVertex_pin, hw]

end

section

variable [CommRing k] [CommRing T] [Algebra k T]

private def variableAt (pin : Vertex a b m → T) (e : Vertex a b m) :
    MvPolynomial (Option g.Internal) T :=
  if h : ∀ j, e ≠ g.pin j then MvPolynomial.X (some ⟨e,h⟩) else C (pin e)

private def convertVertex (pin : Vertex a b m → T) :
    MvPolynomial (Vertex a b m) (Polynomial k) →+* MvPolynomial (Option g.Internal) T :=
  eval₂Hom (Polynomial.aeval (MvPolynomial.X none)).toRingHom (g.variableAt pin)

/-- A separate polynomial with a common coefficient parameter at each gate. -/
def deformedVertex (P : Fin m → MvPolynomial (Fin 2) (Polynomial k))
    (pin : Vertex a b m → T) (i : Fin m) : MvPolynomial (Option g.Internal) T :=
  g.convertVertex pin (g.vertexPoly P i)

private theorem variableAt_partial (pin : Vertex a b m → T) (e : Vertex a b m) (q : g.Internal) :
    pderiv (some q) (g.variableAt pin e) = if e = q.val then 1 else 0 := by
  by_cases h : e = q.val
  · subst e
    rw [variableAt, dite_eq_left q.property, ite_eq_left rfl]
    simp
  rw [ite_eq_right h, variableAt]
  split
  · exact MvPolynomial.pderiv_X_of_ne (fun he => h (congrArg Subtype.val (Option.some.inj he)))
  · exact MvPolynomial.pderiv_C

private theorem vertexCoefficient_partial (q : g.Internal) (c : Polynomial k) :
    pderiv (some q) (Polynomial.aeval (MvPolynomial.X none) c :
      MvPolynomial (Option g.Internal) T) = 0 := by
  induction c using Polynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [map_add,map_add,hp,hr,add_zero]
  | monomial m a ih =>
    rw [pow_succ,← mul_assoc,map_mul,MvPolynomial.pderiv_mul,ih,Polynomial.aeval_X]
    simp

private theorem convertVertex_partial (pin : Vertex a b m → T)
    (P : MvPolynomial (Vertex a b m) (Polynomial k)) (q : g.Internal) :
    pderiv (some q) (g.convertVertex pin P) = g.convertVertex pin (pderiv q.val P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [convertVertex,MvPolynomial.eval₂Hom_C,MvPolynomial.pderiv_C,map_zero]
    exact g.vertexCoefficient_partial q c
  | add P Q hP hQ => rw [map_add,map_add,map_add,map_add,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul,hP,map_add,map_mul,map_mul]
    have he : g.convertVertex (k := k) pin (MvPolynomial.X i) = g.variableAt pin i :=
      MvPolynomial.eval₂Hom_X' _ _ _
    rw [he,variableAt_partial]
    by_cases h : i = q.val
    · simp [h]
    · simp [h,MvPolynomial.pderiv_X_of_ne h]

variable [CommRing S] [Algebra k S] [Algebra T S] [IsScalarTower k T S]

private theorem convertVertex_eval {R : Type} [CommRing R] [Algebra R S]
    (pin : Vertex a b m → T) (t : S) (x : g.Internal → S) (φ : Polynomial k →+* R)
    (hC : ∀ a, algebraMap R S (φ (Polynomial.C a)) = algebraMap k S a)
    (hX : algebraMap R S (φ Polynomial.X) = t) (P : MvPolynomial (Vertex a b m) (Polynomial k)) :
    aeval (fun j => Option.elim j t x) (g.convertVertex pin P) =
      aeval (g.fillVertex pin x) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    rw [convertVertex,MvPolynomial.eval₂Hom_C,MvPolynomial.map_C,MvPolynomial.aeval_C]
    apply RingHom.congr_fun (f := (aeval (fun j => Option.elim j t x)).toRingHom.comp
      (Polynomial.aeval (MvPolynomial.X none : MvPolynomial (Option g.Internal) T)).toRingHom)
      (g := (algebraMap R S).comp φ)
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        Polynomial.aeval_C,hC]
      rw [IsScalarTower.algebraMap_apply k T S]
      exact MvPolynomial.aeval_C _ _
    · simp [hX]
  | add P Q hP hQ => rw [map_add,map_add,map_add,map_add,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,map_mul,map_mul,map_mul,hP,MvPolynomial.map_X,MvPolynomial.aeval_X,
      convertVertex,MvPolynomial.eval₂Hom_X',variableAt,fillVertex]
    split <;> simp

end

section

open MvPolynomial

private theorem vertexPair_rename {R : Type} [CommRing R] (P : MvPolynomial (Fin 2) R)
    (i j : Vertex a b m) :
    aeval ![(X i : MvPolynomial (Vertex a b m) R), X j] P = rename ![i,j] P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, rename_C]; rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p l hp =>
    rw [map_mul, map_mul, hp, aeval_X, rename_X]
    fin_cases l <;> rfl

theorem vertexPoly_map {R L : Type} [CommRing R] [CommRing L]
    (φ : R →+* L) (P : Fin m → MvPolynomial (Fin 2) R) (i : Fin m) :
    MvPolynomial.map φ (g.vertexPoly P i) = g.vertexPoly (fun i => MvPolynomial.map φ (P i)) i := by
  simp only [vertexPoly, vertexPair_rename, map_sub, MvPolynomial.map_rename]

end

section

variable [CommRing k] [CommRing T] [CommRing S] [Algebra k T] [Algebra k S] [Algebra T S]
  [IsScalarTower k T S]

theorem deformedVertex_eval (P : Fin m → MvPolynomial (Fin 2) (Polynomial k))
    (pin : Vertex a b m → T) (t : S) (x : g.Internal → S) (i : Fin m) :
    aeval (fun j => Option.elim j t x) (g.deformedVertex P pin i) =
      aeval (g.fillVertex pin x)
        (g.vertexPoly (fun j => MvPolynomial.map (Polynomial.aeval t).toRingHom (P j)) i) := by
  rw [deformedVertex, g.convertVertex_eval pin t x
    (Polynomial.aeval t : Polynomial k →ₐ[k] S).toRingHom (by intro a; simp) (by simp),
    g.vertexPoly_map]

theorem deformedVertex_zero (P : Fin m → MvPolynomial (Fin 2) (Polynomial k))
    (pin : Vertex a b m → T) (x : g.Internal → S) (i : Fin m) :
    aeval (fun j => Option.elim j 0 x) (g.deformedVertex P pin i) =
      aeval (g.fillVertex pin x)
        (g.vertexPoly (fun j => MvPolynomial.map (Polynomial.evalRingHom (0 : k)) (P j)) i) := by
  rw [deformedVertex, g.convertVertex_eval pin 0 x
    (Polynomial.evalRingHom (0 : k)) (by intro a; simp) (by simp), g.vertexPoly_map]

/-- The zero-parameter Jacobian keeps precisely the columns off the two boundaries. -/
theorem deformedVertex_jacobian (P : Fin m → MvPolynomial (Fin 2) (Polynomial k))
    (pin : Vertex a b m → T) (x : g.Internal → S) :
    SeriesLift.jacobian (g.deformedVertex P pin) x =
      (g.vertexJacobian (fun j => MvPolynomial.map (Polynomial.evalRingHom (0 : k)) (P j))
        (g.fillVertex pin x)).submatrix id Subtype.val := by
  ext i q
  rw [SeriesLift.jacobian_apply, deformedVertex, convertVertex_partial,
    g.convertVertex_eval pin 0 x (Polynomial.evalRingHom (0 : k)) (by intro a; simp) (by simp),
    ← MvPolynomial.pderiv_map, g.vertexPoly_map]
  rfl

end

end ER.Program
