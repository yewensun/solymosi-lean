import ER.SeparatedQuartic
import ER.SeparatedQuintic
import ER.SeparatedGalois
import ER.SeparatedPair
import ER.SeparatedSmallProfile

/-!
# Excluding the two exceptional pairs of profiles

The scalar action on a pair of values is trivial or a transposition. In
degree four this bounds the cyclic exponent by two. In degree five the
profiles distinguish the values by their numbers of critical points,
so the scalar is rational and the exponent is one. The low-degree
two-pole identities then exclude both cases.
-/

namespace ER.Separated

open Polynomial

variable {K L : Type} [Field L] [CharZero L]

omit [CharZero L] in
theorem Profile2111.sole {H : L[X]} {w c z : L}
    (h : Profile2111 H w c) (hd : H.natDegree ≠ 0)
    (hz : H.derivative.eval z = 0) (hv : H.eval z = w) : z = c := by
  have hp : 1 < (H - C w).rootMultiplicity z := by
    apply (one_lt_rootMultiplicity_iff_isRoot (sub_C_nonzero hd w)).mpr
    rw [IsRoot.def,eval_sub,eval_C,hv,sub_self,derivative_sub,derivative_C,sub_zero]
    exact ⟨rfl,hz⟩
  have hh := h.perm.mem_iff.mp (mem_profile.mpr ⟨z,(mem_fiber hd).mpr hv,rfl⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  exact h.unique z (by omega)

variable [Field K] [CharZero K] [IsAlgClosed K] [Algebra K L]
  [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L] [IsGalois (RatFunc K) L]
  {F : Biv K} {x a b l c : L} {v w γ : K}

theorem Extraction.quartic_impossible (e : Extraction F x)
    (hi : ER.IndecompOver F) (hx : Transcendental K x)
    (hX : x = algebraMap (RatFunc K) L RatFunc.X)
    (hd : e.H.natDegree = 4) (hne : v ≠ w)
    (hs : ∀ z ∈ fixedValues e.H (Set.range (algebraMap K L)),
      z = algebraMap K L v ∨ z = algebraMap K L w)
    (ha : Profile211 e.H (algebraMap K L v) a)
    (hb : Profile211 e.H (algebraMap K L w) b)
    (hy : e.H.derivative.eval (algebraMap K L γ) = 0)
    (hv : e.H.eval (algebraMap K L γ) ∉ Set.range (algebraMap K L)) : False := by
  have h (σ : L ≃ₐ[RatFunc K] L) := e.conjugate_pair σ hX hne hs
    ha.critical ha.value hb.critical hb.value
  apply exclude_quartic e hX hd hne ha.value hb.value ha.critical hb.critical hy hv
  by_cases hz : v+w = 0
  · have hsq (σ : L ≃ₐ[RatFunc K] L) : σ (e.a ^ 2) = e.a ^ 2 := by
      rw [map_pow]
      rcases h σ with h' | ⟨h',_⟩
      · rw [h']
      · rw [h',neg_sq]
    exact (e.one_or_two_of_square_fixed hi hx hX hsq).imp_right (fun h => ⟨h,hz⟩)
  · exact Or.inl (e.one_of_scalar_fixed hi hx hX
      (fun σ => (h σ).resolve_right (fun h => hz h.2.1)))

theorem Extraction.quintic_impossible (e : Extraction F x)
    (hi : ER.IndecompOver F) (hx : Transcendental K x)
    (hX : x = algebraMap (RatFunc K) L RatFunc.X)
    (hd : e.H.natDegree = 5) (hne : v ≠ w)
    (hs : ∀ z ∈ fixedValues e.H (Set.range (algebraMap K L)),
      z = algebraMap K L v ∨ z = algebraMap K L w)
    (ha : Profile221 e.H (algebraMap K L v) a b l)
    (hc : Profile2111 e.H (algebraMap K L w) c)
    (hy : e.H.derivative.eval (algebraMap K L γ) = 0)
    (hv : e.H.eval (algebraMap K L γ) ∉ Set.range (algebraMap K L)) : False := by
  have hk : e.k = 1 := by
    apply e.one_of_scalar_fixed hi hx hX
    intro σ
    by_contra hn
    have h₁ := (e.conjugate_pair σ hX hne hs ha.criticalA ha.valueA
      hc.critical hc.value).resolve_left hn
    have h₂ := (e.conjugate_pair σ hX hne hs ha.criticalB ha.valueB
      hc.critical hc.value).resolve_left hn
    have ha' := (e.conjugate_point σ hX ha.criticalA ha.valueA ⟨v,rfl⟩).1
    have hb' := (e.conjugate_point σ hX ha.criticalB ha.valueB ⟨v,rfl⟩).1
    exact ha.neAB (σ.injective ((hc.sole e.nonconstant ha' h₁.2.2.1).trans
      (hc.sole e.nonconstant hb' h₂.2.2.1).symm))
  have he : e.H = specializeY e.Q x := by rw [e.inner,e.scalar_eq_one hk,map_one,one_mul]
  rw [he] at hd ha hc hy hv
  exact exclude_quintic hX hd hne ha.neAB ha.neAL ha.neBL ha.valueA ha.valueB
    ha.valueL hc.value ha.criticalA ha.criticalB hc.critical hy hv ha.unique ha.multL

end ER.Separated
