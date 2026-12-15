import ER.SeparatedReduction
import ER.SmallDegrees

/-!
# Excluding the degree-five fixed-critical profile

The unique simple root over the first fixed value descends to the rational
function field. Translating by that root and normalizing the two fixed
values gives the quintic with two poles from ER.SmallDegrees. At the
original constant critical point the normalized value is still polynomial
in the parameter.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field K] [Field L]

private theorem distinguished_root_descends [Algebra K L] [IsGalois K L]
    {P : K[X]} {F : L[X]} {l : L} (hP : P.map (algebraMap K L) = F)
    (hl : ∀ z : L, rootMultiplicity z F = 1 → z = l)
    (hlm : rootMultiplicity l F = 1) :
    l ∈ Set.range (algebraMap K L) := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed l).mpr
  intro σ
  let τ : L →+* L := σ.toRingEquiv.toRingHom
  have ht : τ.comp (algebraMap K L) = algebraMap K L := RingHom.ext fun c => σ.commutes c
  have hf : F.map τ = F := by
    rw [← hP, Polynomial.map_map, ht]
  apply hl
  change rootMultiplicity (τ l) F = 1
  have he := eq_rootMultiplicity_map (p := F) τ.injective l
  rw [hf, hlm] at he
  exact he.symm

variable [Algebra K L] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
variable [CharZero K] [CharZero L] [IsAlgClosed K] [IsGalois (RatFunc K) L]
variable {x : L} {H : Biv K} {v w γ : K} {a b l c : L}

theorem exclude_quintic (hX : x = algebraMap (RatFunc K) L RatFunc.X)
    (hd : (specializeY H x).natDegree = 5) (hne : v ≠ w)
    (hab : a ≠ b) (hal : a ≠ l) (hbl : b ≠ l)
    (hva : (specializeY H x).eval a = algebraMap K L v)
    (hvb : (specializeY H x).eval b = algebraMap K L v)
    (hvl : (specializeY H x).eval l = algebraMap K L v)
    (hwc : (specializeY H x).eval c = algebraMap K L w)
    (hda : (derivative (specializeY H x)).eval a = 0)
    (hdb : (derivative (specializeY H x)).eval b = 0)
    (hdc : (derivative (specializeY H x)).eval c = 0)
    (hdy : (derivative (specializeY H x)).eval (algebraMap K L γ) = 0)
    (hm : (specializeY H x).eval (algebraMap K L γ) ∉ Set.range (algebraMap K L))
    (hl : ∀ z : L, rootMultiplicity z (specializeY H x - C (algebraMap K L v)) = 1 → z = l)
    (hlm : rootMultiplicity l (specializeY H x - C (algebraMap K L v)) = 1) : False := by
  let j := algebraMap (RatFunc K) L
  let r := algebraMap K[X] (RatFunc K)
  let ρ := j.comp r
  have hconst (t : K) : j (algebraMap K (RatFunc K) t) = algebraMap K L t :=
    (IsScalarTower.algebraMap_apply K (RatFunc K) L t).symm
  have hC (t : K) : ρ (C t) = algebraMap K L t := by
    change j (algebraMap K[X] (RatFunc K) (C t)) = _
    rw [RatFunc.algebraMap_C]
    exact hconst t
  have hρ : ρ = (aeval x).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro t
      exact (hC t).trans (aeval_C x t).symm
    · change j (algebraMap K[X] (RatFunc K) X) = aeval x X
      rw [RatFunc.algebraMap_X, aeval_X, hX]
  let R := row (flip H)
  have hR : R.map ρ = specializeY H x := by rw [hρ]; rfl
  have hP : (R.map r).map j = specializeY H x := by
    rw [Polynomial.map_map]; exact hR
  have hs : (R.map r - C (algebraMap K (RatFunc K) v)).map j =
      specializeY H x - C (algebraMap K L v) := by
    rw [Polynomial.map_sub, Polynomial.map_C, hP, hconst]
  obtain ⟨l',hl'⟩ := distinguished_root_descends hs hl hlm
  let m := (w-v)⁻¹
  let P := C (algebraMap K (RatFunc K) m) *
    ((R.map r).comp (X + C l') - C (algebraMap K (RatFunc K) v))
  let F := C (algebraMap K L m) *
    ((specializeY H x).comp (X + C l) - C (algebraMap K L v))
  have hPF : P.map j = F := by
    unfold P F
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_comp,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
      hconst, hconst, hP, show j l' = l from hl']
  have hdeg : F.natDegree ≤ 5 := by
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_sub_C, natDegree_comp, natDegree_X_add_C, hd]
  have hval (t : L) : F.eval (t - l) =
      algebraMap K L m * ((specializeY H x).eval t - algebraMap K L v) := by
    simp [F, eval_comp]
  have hder (t : L) (hh : (derivative (specializeY H x)).eval t = 0) :
      (derivative F).eval (t-l) = 0 := by
    simp [F, derivative_comp, eval_comp, hh]
  have h0 : F.eval 0 = 0 := by
    simpa only [sub_self, hvl, mul_zero] using hval l
  have ha : F.eval (a-l) = 0 := by rw [hval, hva, sub_self, mul_zero]
  have hb : F.eval (b-l) = 0 := by rw [hval, hvb, sub_self, mul_zero]
  have hc : F.eval (c-l) = 1 := by
    rw [hval, hwc, ← map_sub, ← map_mul, show m * (w-v) = 1 from
      inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), map_one]
  let U := C m * (R.eval (C γ) - C v)
  have hU : F.eval (algebraMap K L γ - l) = j (r U) := by
    change _ = ρ U
    unfold U
    rw [hval, _root_.map_mul, _root_.map_sub, hC, hC, ← eval_map_apply, hR, hC]
  have hdU : U.natDegree = 0 :=
    SmallDegrees.quintic_from_galois hdeg (sub_ne_zero.mpr hal) (sub_ne_zero.mpr hbl)
      (fun eq => hab (sub_left_injective eq)) h0 ha hb (hder a hda) (hder b hdb)
      hc (hder c hdc) (hder _ hdy) hPF hU
  obtain ⟨t,ht⟩ := natDegree_eq_zero.mp hdU
  rw [← ht] at hU
  change _ = ρ (C t) at hU
  rw [hC, hval] at hU
  apply hm
  refine ⟨(w-v)*t+v, ?_⟩
  rw [_root_.map_add, _root_.map_mul, ← hU, ← mul_assoc, ← _root_.map_mul,
    show (w-v) * m = 1 from mul_inv_cancel₀ (sub_ne_zero.mpr hne.symm),
    _root_.map_one, one_mul, sub_add_cancel]

end ER.Separated
