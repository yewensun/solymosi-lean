import ER.RectLocator
import ER.SeriesLift

/-!
# A deformation with fixed pins

The coefficient parameter is converted into the extra variable `none`.
Internal edges become variables `some i`, while the exterior edges are
specialized at the pins. At parameter zero the Jacobian is exactly the
internal Jacobian computed on the special fiber.
-/

noncomputable section
namespace ER.Rect

open MvPolynomial (aeval pderiv C eval₂Hom)
open Program

variable {n : ℕ} {k T S : Type}

section
variable [CommRing k] [CommRing T] [Algebra k T]

private def indet (pin : Edge n → T) (e : Edge n) : MvPolynomial (Option (Interior n)) T :=
  Sum.elim C (fun i => MvPolynomial.X (some i)) (locator pin e)

private def convertEdge (pin : Edge n → T) :
    MvPolynomial (Edge n) (Polynomial k) →+* MvPolynomial (Option (Interior n)) T :=
  eval₂Hom (Polynomial.aeval (MvPolynomial.X none)).toRingHom (indet pin)

def deformed (H : MvPolynomial (Fin 2) (Polynomial k)) (pin : Edge n → T)
    (p : Gate n) : MvPolynomial (Option (Interior n)) T :=
  convertEdge pin (gatePoly H p)

private theorem indet_partial (pin : Edge n → T) (e : Edge n) (q : Interior n) :
    pderiv (some q) (indet pin e) = if e = interior q then 1 else 0 := by
  by_cases h : e = interior q
  · simp [h,indet]
  rw [ite_eq_right h,indet]
  have hh := mt (locator_inr_iff pin e q).mp h
  cases he : locator pin e with
  | inl t => simp
  | inr i =>
    have hn : some i ≠ some q := fun h => hh (he.trans (congrArg Sum.inr (Option.some.inj h)))
    exact MvPolynomial.pderiv_X_of_ne hn

private theorem coefficient_partial (q : Interior n) (c : Polynomial k) :
    pderiv (some q) (Polynomial.aeval (MvPolynomial.X none) c :
      MvPolynomial (Option (Interior n)) T) = 0 := by
  induction c using Polynomial.induction_on with
  | C a => simp
  | add p r hp hr => rw [map_add,map_add,hp,hr,add_zero]
  | monomial m a ih =>
    rw [pow_succ,← mul_assoc,map_mul,MvPolynomial.pderiv_mul,ih,Polynomial.aeval_X]
    simp

private theorem convert_partial (pin : Edge n → T)
    (P : MvPolynomial (Edge n) (Polynomial k)) (q : Interior n) :
    pderiv (some q) (convertEdge pin P) = convertEdge pin (pderiv (interior q) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [convertEdge,MvPolynomial.eval₂Hom_C,MvPolynomial.pderiv_C,map_zero]
    exact coefficient_partial q c
  | add P Q hP hQ => rw [map_add,map_add,map_add,map_add,hP,hQ]
  | mul_X P i hP =>
    rw [map_mul,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul,hP,map_add,map_mul,map_mul]
    have he : convertEdge (k := k) pin (MvPolynomial.X i) = indet pin i :=
      MvPolynomial.eval₂Hom_X' _ _ _
    rw [he,indet_partial]
    by_cases h : i = interior q
    · simp [h]
    · simp [h,MvPolynomial.pderiv_X_of_ne h]

variable [CommRing S] [Algebra k S] [Algebra T S] [IsScalarTower k T S]

private theorem convert_eval {R : Type} [CommRing R] [Algebra R S]
    (pin : Edge n → T) (t : S) (x : Interior n → S) (φ : Polynomial k →+* R)
    (hC : ∀ a, algebraMap R S (φ (Polynomial.C a)) = algebraMap k S a)
    (hX : algebraMap R S (φ Polynomial.X) = t) (P : MvPolynomial (Edge n) (Polynomial k)) :
    aeval (fun j => Option.elim j t x) (convertEdge pin P) =
      aeval (extend pin x) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    rw [convertEdge,MvPolynomial.eval₂Hom_C,MvPolynomial.map_C,MvPolynomial.aeval_C]
    apply RingHom.congr_fun (f := (aeval (fun j => Option.elim j t x)).toRingHom.comp
      (Polynomial.aeval (MvPolynomial.X none : MvPolynomial (Option (Interior n)) T)).toRingHom)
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
      convertEdge,MvPolynomial.eval₂Hom_X',indet,extend_eq]
    cases locator pin i <;> simp

theorem deformed_eval (H : MvPolynomial (Fin 2) (Polynomial k))
    (pin : Edge n → T) (t : S) (x : Interior n → S) (p : Gate n) :
    aeval (fun j => Option.elim j t x) (deformed H pin p) =
      aeval (extend pin x) (gatePoly (MvPolynomial.map (Polynomial.aeval t).toRingHom H) p) := by
  rw [deformed,convert_eval pin t x (Polynomial.aeval t : Polynomial k →ₐ[k] S).toRingHom
    (by intro a; simp) (by simp)]
  simp only [gatePoly,map_sub,MvPolynomial.map_rename]

theorem deformed_zero (H : MvPolynomial (Fin 2) (Polynomial k))
    (pin : Edge n → T) (x : Interior n → S) (p : Gate n) :
    aeval (fun j => Option.elim j 0 x) (deformed H pin p) =
      aeval (extend pin x) (gatePoly (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) H) p) := by
  rw [deformed,convert_eval pin 0 x (Polynomial.evalRingHom (0 : k)) (by intro a; simp) (by simp)]
  simp only [gatePoly,map_sub,MvPolynomial.map_rename]

end

variable [Field k] [Field T] [Field S] [Algebra k T] [Algebra k S] [Algebra T S]
  [IsScalarTower k T S]

theorem deformed_jacobian (H : MvPolynomial (Fin 2) (Polynomial k))
    (pin : Edge n → T) (x : Interior n → S) :
    SeriesLift.jacobian (deformed H pin) x =
      gateJac (MvPolynomial.map (Polynomial.evalRingHom (0 : k)) H) (extend pin x) := by
  ext p q
  rw [SeriesLift.jacobian_apply,deformed,convert_partial,
    convert_eval pin 0 x (Polynomial.evalRingHom (0 : k)) (by intro a; simp) (by simp)]
  simp only [gateJac,Matrix.of_apply,← MvPolynomial.pderiv_map,gatePoly,map_sub,
    MvPolynomial.map_rename]

end ER.Rect
