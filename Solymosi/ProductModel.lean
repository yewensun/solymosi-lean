import Solymosi.Models
import Solymosi.Statement
import ER.NF.GeometricModel

/-!
# Separated products over the geometric coefficient field

The rank-one identity, two distinct vertical zero lines and one horizontal
zero line pass to the ultrapower without choosing normalized factors.
A nonzero slice in each direction then recovers the two factors over the
algebraically closed coefficient field itself.
-/

namespace Solymosi

open Polynomial Filter ER.JointlyGeneric ER.NF

namespace ProductModel

variable {k L : Type} [Field k] [Field L]

private noncomputable def val (f : MvPolynomial (Fin 2) k) (x y : k) : k :=
  MvPolynomial.eval ![x,y] f

private structure Shape (f : MvPolynomial (Fin 2) k) : Prop where
  separated : ∀ x y a b, val f x y * val f a b = val f x b * val f a y
  nonzero : ∃ a b, val f a b ≠ 0
  vertical : ∃ r s, r ≠ s ∧ ∀ y, val f r y = 0 ∧ val f s y = 0
  horizontal : ∃ t, ∀ x, val f x t = 0

private theorem eval_outer (p : Polynomial k) (z : MvPolynomial (Fin 2) k)
    (v : Fin 2 → k) :
    MvPolynomial.eval v (aeval z p) = p.eval (MvPolynomial.eval v z) := by
  induction p using Polynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [hp,hq]
  | monomial _ _ _ => simp

private theorem eval_mul (u v : Polynomial k) (x y : k) :
    val (mulPoly u v) x y = u.eval x * v.eval y := by
  simp [val, mulPoly, eval_outer]

private theorem map_val (i : k →+* L) (f : MvPolynomial (Fin 2) k) (x y : k) :
    i (val f x y) = val (MvPolynomial.map i f) (i x) (i y) := by
  have hv : i ∘ ![x, y] = ![i x, i y] := by
    funext j
    fin_cases j <;> rfl
  rw [val, MvPolynomial.map_eval, hv, val]

private theorem map_mul_poly (i : k →+* L) (u v : Polynomial k) :
    MvPolynomial.map i (mulPoly u v) = mulPoly (u.map i) (v.map i) := by
  have he (j : Fin 2) (p : Polynomial k) :
      MvPolynomial.map i (aeval (MvPolynomial.X j : MvPolynomial (Fin 2) k) p) =
        aeval (MvPolynomial.X j : MvPolynomial (Fin 2) L) (p.map i) := by
    induction p using Polynomial.induction_on with
    | C _ => simp
    | add _ _ hp hq => simp [hp,hq]
    | monomial _ _ _ => simp
  rw [mulPoly, mulPoly, map_mul, he, he]

private theorem slice (f : MvPolynomial (Fin 2) k) (v : Fin 2 → Polynomial k) (x : k) :
    (MvPolynomial.aeval v f).eval x = MvPolynomial.eval (fun i => (v i).eval x) f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp [Polynomial.algebraMap_eq]
  | add _ _ hp hq => simp [hp,hq]
  | mul_X _ _ hp => simp [hp]

private theorem factors [Infinite k] {f : MvPolynomial (Fin 2) k} (i : k →+* L)
    (h : Shape (MvPolynomial.map i f)) :
    ∃ u v : Polynomial k, u ≠ 0 ∧ v ≠ 0 ∧ f = mulPoly u v := by
  obtain ⟨a, b, hab⟩ : ∃ a b, val f a b ≠ 0 := by
    by_contra! hz
    have he : f = 0 := by
      apply MvPolynomial.funext
      intro v
      have hv : v = ![v 0, v 1] := by funext j; fin_cases j <;> rfl
      rw [map_zero, hv]
      exact hz _ _
    obtain ⟨x,y,hxy⟩ := h.nonzero
    simp [he,val] at hxy
  let u := MvPolynomial.aeval ![X,C b] f
  let v := C (val f a b)⁻¹ * MvPolynomial.aeval ![C a,X] f
  have hu (x : k) : u.eval x = val f x b := by
    have he : (fun j => ((![X,C b] : Fin 2 → Polynomial k) j).eval x) = ![x,b] := by
      funext j; fin_cases j <;> simp
    rw [show u = MvPolynomial.aeval ![X,C b] f from rfl, slice, he, val]
  have hv (y : k) : v.eval y = (val f a b)⁻¹ * val f a y := by
    have he : (fun j => ((![C a,X] : Fin 2 → Polynomial k) j).eval y) = ![a,y] := by
      funext j; fin_cases j <;> simp
    unfold v
    rw [Polynomial.eval_mul, eval_C, slice, he, val, val]
  refine ⟨u, v, ?_, ?_, ?_⟩
  · intro hzero
    have he := hu a
    rw [hzero, eval_zero] at he
    exact hab he.symm
  · intro hzero
    have he := hv b
    rw [hzero, eval_zero, inv_mul_cancel₀ hab] at he
    exact zero_ne_one he
  · apply MvPolynomial.funext
    intro w
    have hw : w = ![w 0, w 1] := by funext j; fin_cases j <;> rfl
    rw [hw]
    change val f (w 0) (w 1) = val (mulPoly u v) (w 0) (w 1)
    rw [eval_mul, hu, hv]
    have cross : val f (w 0) (w 1) * val f a b = val f (w 0) b * val f a (w 1) := by
      apply i.injective
      simp only [map_mul, map_val]
      exact h.separated _ _ _ _
    field_simp
    exact cross

private theorem root_descent [IsAlgClosed k] {u : Polynomial k} (i : k →+* L)
    (hu : u ≠ 0) {x : L} (hx : (u.map i).eval x = 0) :
    ∃ a : k, i a = x ∧ u.eval a = 0 := by
  obtain ⟨a, rfl⟩ := (IsAlgClosed.splits u).mem_range_of_isRoot hu (i := i) (x := x) hx
  rw [eval_map_apply] at hx
  exact ⟨a,rfl,(map_eq_zero_iff i i.injective).mp hx⟩

private theorem pos_of_root {u : Polynomial k} (hu : u ≠ 0) (a : k) (ha : u.eval a = 0) :
    0 < u.natDegree := by
  by_contra! hd
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
  rw [he, eval_C] at ha
  exact hu (he.trans (by rw [ha, map_zero]))

private theorem descend [Infinite k] [IsAlgClosed k] {f : MvPolynomial (Fin 2) k}
    (i : k →+* L) (h : Shape (MvPolynomial.map i f)) :
    ∃ u v : Polynomial k, 0 < u.natDegree ∧ 0 < v.natDegree ∧
      (∃ a b, a ≠ b ∧ u.eval a = 0 ∧ u.eval b = 0) ∧ f = mulPoly u v := by
  obtain ⟨u,v,hu,hv,he⟩ := factors i h
  rw [he, map_mul_poly] at h
  obtain ⟨x,y,hxy⟩ := h.nonzero
  obtain ⟨r,s,hrs,hz⟩ := h.vertical
  obtain ⟨t,ht⟩ := h.horizontal
  rw [eval_mul, mul_ne_zero_iff] at hxy
  have hr := (hz y).1
  have hs := (hz y).2
  have hh := ht x
  rw [eval_mul] at hr hs hh
  obtain ⟨a, ha, h₁⟩ := root_descent i hu ((mul_eq_zero.mp hr).resolve_right hxy.2)
  obtain ⟨b, hb, h₂⟩ := root_descent i hu ((mul_eq_zero.mp hs).resolve_right hxy.2)
  obtain ⟨c, _, h₃⟩ := root_descent i hv ((mul_eq_zero.mp hh).resolve_left hxy.1)
  have hab : a ≠ b := fun e => hrs (ha.symm.trans ((congrArg i e).trans hb))
  exact ⟨u,v,pos_of_root hu a h₁,pos_of_root hv c h₃,⟨a,b,hab,h₁,h₂⟩,he⟩

private theorem has_nonzero_value (p : Polynomial ℂ) (hp : 0 < p.natDegree) :
    ∃ x : ℂ, p.eval x ≠ 0 := by
  by_contra! h
  have he : p = 0 := Polynomial.funext fun x => by simp [h]
  simp [he] at hp

private theorem product_shape {u v : Polynomial ℂ} (hu : 0 < u.natDegree)
    (hv : 0 < v.natDegree) (hr : TwoRoots u) : Shape (mulPoly u v) := by
  obtain ⟨x,hx⟩ := has_nonzero_value u hu
  obtain ⟨y,hy⟩ := has_nonzero_value v hv
  obtain ⟨a,b,hab,ha,hb⟩ := hr
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_root v (natDegree_pos_iff_degree_pos.mp hv).ne'
  refine ⟨?_, ⟨x,y,by rw [eval_mul]; exact mul_ne_zero hx hy⟩,
    ⟨a,b,hab,?_⟩, ⟨c,?_⟩⟩
  · intro w z m n
    simp only [eval_mul]
    ring
  · intro z
    simp [eval_mul,ha,hb]
  · intro z
    rw [eval_mul, show v.eval c = 0 from hc, mul_zero]

variable {d : ℕ} {G : ℕ → ER.NF.Poly} {σ : Type}

private theorem ultra_shape (U : Ultrafilter (Index σ))
    (hd : ∀ n, (G n).totalDegree ≤ d) (h : ∀ n, Shape (G n)) :
    Shape (ultraPoly d G U) := by
  have ev (x y : Index σ → ℂ) :
      val (ultraPoly d G U) (Germ.ofFun x) (Germ.ofFun y) =
        Germ.ofFun (fun p => val (G p.1) (x p) (y p)) :=
    ultraPoly_eval U hd x y
  constructor
  · intro x y a b
    induction x, y using Germ.inductionOn₂ with
    | _ x y =>
      induction a, b using Germ.inductionOn₂ with
      | _ a b =>
        rw [ev, ev, ev, ev, ← Germ.coe_mul, ← Germ.coe_mul]
        apply Germ.coe_eq.mpr
        exact Eventually.of_forall fun p => (h p.1).separated (x p) (y p) (a p) (b p)
  · choose a b hab using fun n => (h n).nonzero
    refine ⟨Germ.ofFun (fun p : Index σ => a p.1), Germ.ofFun (fun p : Index σ => b p.1), ?_⟩
    rw [ev]
    intro hz
    obtain ⟨p, hp⟩ := (Germ.coe_eq.mp hz).exists
    exact hab p.1 hp
  · choose a b hab hz using fun n => (h n).vertical
    refine ⟨Germ.ofFun (fun p : Index σ => a p.1), Germ.ofFun (fun p : Index σ => b p.1), ?_, ?_⟩
    · intro he
      obtain ⟨p,hp⟩ := (Germ.coe_eq.mp he).exists
      exact hab p.1 hp
    intro y
    induction y using Germ.inductionOn with
    | _ y =>
      rw [ev, ev]
      constructor
      · exact Germ.coe_eq.mpr (Eventually.of_forall fun p => (hz p.1 (y p)).1)
      · exact Germ.coe_eq.mpr (Eventually.of_forall fun p => (hz p.1 (y p)).2)
  · choose t ht using fun n => (h n).horizontal
    refine ⟨Germ.ofFun (fun p : Index σ => t p.1), ?_⟩
    intro x
    induction x using Germ.inductionOn with
    | _ x =>
      rw [ev]
      exact Germ.coe_eq.mpr (Eventually.of_forall fun p => ht p.1 (x p))

end ProductModel

open ProductModel

/-- Each member of the family is a separated product with two distinct
roots in the first factor. This property holds over the fixed geometric
coefficient field, independently of any auxiliary filter. -/
theorem geometricModel_product {d : ℕ} {G : ℕ → ER.NF.Poly} (hg : GenericFamily d G)
    (hd : ∀ i, (G i).totalDegree ≤ d)
    (h : ∀ i, ∃ u v : Polynomial ℂ, 0 < u.natDegree ∧ 0 < v.natDegree ∧
      TwoRoots u ∧ G i = mulPoly u v) :
    ∃ u v : Polynomial (geometricCoefficientField hg), 0 < u.natDegree ∧ 0 < v.natDegree ∧
      (∃ a b, a ≠ b ∧ u.eval a = 0 ∧ u.eval b = 0) ∧ geometricModel hg false = mulPoly u v := by
  let U : Ultrafilter (Index Empty) := Ultrafilter.map (fun n : ℕ => (n,0)) (Ultrafilter.of atTop)
  have hU : Tendsto Prod.fst (U : Filter (Index Empty)) atTop := by
    unfold U
    rw [Ultrafilter.coe_map]
    exact tendsto_map' (tendsto_id'.mpr (Ultrafilter.of_le _))
  apply descend (geometricEmbedding hg hU).toRingHom
  rw [map_geometricModel hg hU false hd]
  change Shape (ultraPoly d G U)
  apply ultra_shape U hd
  intro i
  obtain ⟨u,v,hu,hv,hr,he⟩ := h i
  rw [he]
  exact product_shape hu hv hr

end Solymosi
