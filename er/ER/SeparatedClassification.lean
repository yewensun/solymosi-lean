import ER.SeparatedFormII
import ER.SeparatedLift
import ER.SeparatedSmallCases
import ER.SeparatedSmallTransfer

/-!
# Polynomial forms from the ramification alternatives

The auxiliary Galois calculation can be carried out over the algebraic
closure of the rational function field, independently of the ambient
field of the row. The moving critical point is fixed and hence belongs
to this smaller field. This excludes both exceptional profiles in the
original family.
-/

namespace ER.Separated

open Polynomial
open MvPolynomial (pderiv)

variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K]
  [Field L] [Algebra K L] [IsAlgClosed L] {F : Biv K} {x y : L}

/-- The possible polynomial identities over the original coefficients. -/
def RowShape (F : Biv K) : Prop :=
  FormI F 1 ∨ FormI F 2 ∨ FormI F 3 ∨ FormII F

theorem Extraction.small_impossible (e : Extraction F x) (hi : ER.IndecompOver F)
    (hx : Transcendental K x) {γ : K}
    (hy : e.H.derivative.eval (algebraMap K L γ) = 0)
    (hv : e.H.eval (algebraMap K L γ) ∉ Set.range (algebraMap K L))
    {p q : List ℕ}
    (hp : profiles e.H (Set.range (algebraMap K L)) = [p,q])
    (hq : ER.Ramification.QuarticOrQuintic e.H.natDegree p q) : False := by
  have : CharZero L := Algebra.charZero_of_charZero K L
  obtain ⟨M,_,_,_,_,_,_,_,u,t,σ,hu,hX,hc,he⟩ := e.lift_galois hx
  have hyt : t.H.derivative.eval (algebraMap K M γ) = 0 := by
    apply σ.injective
    rw [← eval_map_apply, ← derivative_map,he,hc,hy,map_zero]
  have hvt : t.H.eval (algebraMap K M γ) ∉ Set.range (algebraMap K M) := by
    rintro ⟨r,hr⟩
    apply hv
    refine ⟨r,?_⟩
    rw [← he,← hc γ,eval_map_apply,← hr,hc]
  obtain ⟨v,w,hne,hs,hcase⟩ := small_transfer hc he hp hq
  rcases hcase with ⟨hd,a,b,ha,hb⟩ | ⟨hd,a,b,l,c,ha,hc'⟩
  · exact t.quartic_impossible hi hu hX hd hne (fun z => (hs z).mp) ha hb hyt hvt
  · exact t.quintic_impossible hi hu hX hd hne (fun z => (hs z).mp) ha hc' hyt hvt

theorem Extraction.shape_of_alternatives (e : Extraction F x) (hi : ER.IndecompOver F)
    (hx : Transcendental K x) (hd : pderiv 1 F ≠ 0) (hm : ¬ MovingFactor F)
    (hy : (derivative (specializeY F x)).IsRoot y)
    (hv : (specializeY F x).eval y ∉ Set.range (algebraMap K L))
    (h : ER.Ramification.Alternatives e.H.natDegree
      (movingRam e.H (Set.range (algebraMap K L)))
      (profiles e.H (Set.range (algebraMap K L)))) : RowShape F := by
  rcases h with ⟨hp,hdeg⟩ | ⟨_,a,b,hp,ha,hb,hab,_,hcop⟩ | ⟨_,p,q,hp,hq⟩
  · have hI := e.formI_of_empty hx hd hm hp
    rcases hdeg with ⟨h₂,_⟩ | ⟨h₃,_⟩
    · exact Or.inr (Or.inl (h₂ ▸ hI))
    · exact Or.inr (Or.inr (Or.inl (h₃ ▸ hI)))
  · exact Or.inr (Or.inr (Or.inr (e.formII hi hx hd hm hy hv hp ha hb hab hcop)))
  · obtain ⟨hz,hw⟩ := (moving_power_iff e.positive e.outer y).mp ⟨hy,hv⟩
    obtain ⟨γ,rfl⟩ := e.fixed_points hx hd hm y hz hw
    exact (e.small_impossible hi hx hz hw hp hq).elim

end ER.Separated
