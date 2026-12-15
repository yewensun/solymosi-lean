import ER.SeparatedReduction
import ER.SmallDegrees

/-!
# Exclusion of the quartic profile

Translate the marked critical point to zero and normalize the two constant
critical values to zero and one. The square of the centered polynomial
descends to the parameter ring even when the scalar of the extracted row
has a quadratic ambiguity. The two-pole obstruction then forces the marked
critical value itself to be constant.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {x : L} {F : Biv K} {v w γ : K}

private noncomputable def normalizedQuartic (H : L[X]) (v w γ : L) : L[X] :=
  C (w - v)⁻¹ * (H.comp (X + C γ) - C v)

private theorem centered_square (e : Extraction F x) (hne : v ≠ w) (γ : K)
    (hk : e.k = 1 ∨ (e.k = 2 ∧ v + w = 0)) :
    ∃ R : K[X][X], R.map (aeval x).toRingHom =
      (2 * normalizedQuartic e.H (algebraMap K L v) (algebraMap K L w) (algebraMap K L γ) - 1)^2 := by
  let R := (row (flip F) - C (C e.c)).comp (X + C (C γ))
  let φ := (aeval x : K[X] →ₐ[K] L).toRingHom
  let j := algebraMap K L
  have hc (u : K) : φ (C u) = j u := aeval_C _ _
  have hr : R.map φ = (e.H.comp (X + C (j γ))) ^ e.k := by
    rw [show R = _ from rfl, Polynomial.map_comp, Polynomial.map_sub, map_C,
      Polynomial.map_add, map_X, map_C, hc, hc]
    change (specializeY F x - C (algebraMap K L e.c)).comp _ = _
    rw [e.outer, pow_comp]
  let t := C (C (w - v)⁻¹)
  have ht : t.map φ = C (j w - j v)⁻¹ := by
    rw [show t = _ from rfl, map_C, hc, map_inv₀, map_sub]
  change ∃ T : K[X][X], T.map φ = (2 * (C (j w - j v)⁻¹ *
    (e.H.comp (X + C (j γ)) - C (j v))) - 1)^2
  rcases hk with h | ⟨h,hs⟩
  · refine ⟨(2 * (t * (R - C (C v))) - 1)^2, ?_⟩
    rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_mul, ht, Polynomial.map_sub, hr, h, pow_one, map_C, hc]
  · have hnv : j w - j v ≠ 0 := sub_ne_zero.mpr (j.injective.ne hne.symm)
    have hs' : (2 : L) * (j w - j v)⁻¹ * j v + 1 = 0 := by
      have hz := congrArg j hs
      rw [map_add, map_zero] at hz
      field_simp
      linear_combination hz
    have hq := congrArg (C : L →+* L[X]) hs'
    simp only [map_add, map_mul, _root_.map_ofNat, map_one, map_zero] at hq
    refine ⟨(2*t)^2 * R, ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_ofNat,
      ht, hr, h, ← mul_pow]
    congr 1
    linear_combination hq

variable [CharZero K] [IsAlgClosed K] [CharZero L] [Algebra (RatFunc K) L]
  [IsScalarTower K (RatFunc K) L] [IsGalois (RatFunc K) L] {a b : L}

/-- A degree-four extracted row cannot have two distinct fixed critical
values and a moving value at a fixed critical point in either allowed
extraction case. -/
theorem exclude_quartic (e : Extraction F x)
    (hX : x = algebraMap (RatFunc K) L RatFunc.X) (hd : e.H.natDegree = 4)
    (hne : v ≠ w) (hva : e.H.eval a = algebraMap K L v)
    (hwb : e.H.eval b = algebraMap K L w)
    (hda : e.H.derivative.eval a = 0) (hdb : e.H.derivative.eval b = 0)
    (hdy : e.H.derivative.eval (algebraMap K L γ) = 0)
    (hm : e.H.eval (algebraMap K L γ) ∉ Set.range (algebraMap K L))
    (hk : e.k = 1 ∨ (e.k = 2 ∧ v + w = 0)) : False := by
  let j := algebraMap K L
  let y := j γ
  let f := normalizedQuartic e.H (j v) (j w) y
  have hnv : j w - j v ≠ 0 := sub_ne_zero.mpr (j.injective.ne hne.symm)
  have hf : f.natDegree ≤ 4 := by
    unfold f normalizedQuartic
    rw [natDegree_C_mul (inv_ne_zero hnv),
      natDegree_sub_C, natDegree_comp, natDegree_X_add_C, hd, mul_one]
  have ha : a - y ≠ 0 := sub_ne_zero.mpr fun h => hm ⟨v, hva.symm.trans (congrArg (fun z => e.H.eval z) h)⟩
  have hb : b - y ≠ 0 := sub_ne_zero.mpr fun h => hm ⟨w, hwb.symm.trans (congrArg (fun z => e.H.eval z) h)⟩
  have hfval (z : L) : f.eval (z-y) = (j w - j v)⁻¹ * (e.H.eval z - j v) := by
    simp [f, normalizedQuartic, eval_comp]
  have hfa : f.eval (a-y) = 0 := by rw [hfval, hva, sub_self, mul_zero]
  have hfb : f.eval (b-y) = 1 := by rw [hfval, hwb, inv_mul_cancel₀ hnv]
  have hfder (z : L) (hz : e.H.derivative.eval z = 0) : f.derivative.eval (z-y) = 0 := by
    simp [f, normalizedQuartic, derivative_comp, eval_comp, hz]
  have hf0 : f.derivative.eval 0 = 0 := by simpa using hfder y hdy
  obtain ⟨R, hR⟩ := centered_square e hne γ hk
  let P := R.map (algebraMap K[X] (RatFunc K))
  let U := R.eval 0
  have hmap : (algebraMap (RatFunc K) L).comp (algebraMap K[X] (RatFunc K)) =
      (aeval x : K[X] →ₐ[K] L).toRingHom := by
    apply RingHom.ext
    intro p
    change algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) p) = aeval x p
    rw [hX, aeval_algebraMap_apply, RatFunc.aeval_X_left_eq_algebraMap]
  have hP : P.map (algebraMap (RatFunc K) L) = (2*f-1)^2 := by
    rw [show P = _ from rfl, map_map, hmap]
    exact hR
  have hU : P.eval 0 = algebraMap K[X] (RatFunc K) U := by
    simpa [P,U] using eval_map_apply (p := R) (algebraMap K[X] (RatFunc K)) 0
  have du := ER.SmallDegrees.quartic_square_from_critical hf ha hb hfa hfb hf0
    (hfder a hda) (hfder b hdb) hP hU
  obtain ⟨u,hu⟩ := natDegree_eq_zero.mp du
  have hsq : (2 * f.eval 0 - 1)^2 = j u := by
    have he := congrArg (eval (0 : L)) hR
    change (R.map (aeval x).toRingHom).eval 0 = ((2*f-1)^2).eval 0 at he
    rw [eval_pow, eval_sub, eval_mul, eval_ofNat, eval_one] at he
    rw [← he, ← map_zero (aeval x : K[X] →ₐ[K] L).toRingHom, eval_map_apply]
    change aeval x U = algebraMap K L u
    rw [← hu, aeval_C]
  have hconst : IsAlgebraic K (2 * f.eval 0 - 1) :=
    .of_pow (n := 2) (by decide) (algebraic_iff_constant.mpr ⟨u,hsq.symm⟩)
  obtain ⟨c,hc⟩ := algebraic_iff_constant.mp hconst
  have he : f.eval 0 = (j w - j v)⁻¹ * (e.H.eval y - j v) := by simpa using hfval y
  change j c = _ at hc
  rw [he] at hc
  apply hm
  refine ⟨(c + 1) / 2 * (w - v) + v, ?_⟩
  change j _ = e.H.eval y
  rw [map_add, map_mul, map_div₀, map_add, map_one, _root_.map_ofNat, map_sub, hc]
  field_simp
  ring

end ER.Separated
