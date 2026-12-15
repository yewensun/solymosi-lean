import Geometry
/-!
Descent of failure of general type to a generic point over the ultrapower.
The inputs from project 04 are a finite-dimensional certificate for general
type and its deformation argument. GeoLift and GeoLimit generalize that
argument from the hyperfilter on the naturals to an arbitrary ultrafilter.
-/
namespace ER.Project04
open w803620.w301416 MvPolynomial Set Filter IntermediateField
open UniformBombieriLang.DynamicalSetting UniformBombieriLang.UniformBounds.GeneralPosition
open UniformBombieriLang.BirationalTypes

variable {I : Type} (U : Ultrafilter I) {N B : ℕ}

private theorem germProjection : w977758 (𝒰 := U)
    (A := fun _ => ℂ) (Germ.coeRingHom (U : Filter I)) := by
  constructor
  · intro x
    induction x using Germ.inductionOn with
    | _ f => exact ⟨f, rfl⟩
  · exact fun _ => Germ.coe_eq

private def sys (N B : ℕ) := Set.range (universalEquation N B)

/-- Give a point generating the entire function field. -/
private theorem failureModel {Z : Set (Fin N → ℂ)}
    (bad : (∃ X, Irred X Z) ∧ CutOutInWeight B Z ∧ ¬ HasCoordinateForms Z) :
    ∃ c : EquationSlot N B → ℂ,
      Z = {x | ∀ A ∈ sys N B, aeval (Sum.elim c x) A = 0} ∧
      w063846 (v034202 c '' sys N B) False := by
  obtain ⟨⟨X,hi⟩,hd,hf⟩ := bad
  obtain ⟨c,hc⟩ := exists_equation_parameters hd
  obtain ⟨K,_,_,ξ,hξ⟩ := exists_coordinate_generic hi
  have hc' : Z = {x | ∀ A ∈ sys N B, aeval (Sum.elim c x) A = 0} := by
    simpa only [sys, Set.forall_mem_range, aeval_eq_eval] using hc
  refine ⟨c,hc',?_⟩
  have hgp : w997872 (v034202 c '' sys N B) ξ := by
    intro P
    rw [hξ, hc']
    simp only [mem_ofPred_eq, forall_mem_image, w902159]
    simp only [aeval_eq_eval]
  exact hgp.v409239 ⟨fun h => hf ⟨K, inferInstance, inferInstance, ξ, hξ, h.2⟩, False.elim⟩

private theorem all_bad (Z : I → Set (Fin N → ℂ))
    (h : ∀ i, (∃ X, Irred X (Z i)) ∧ CutOutInWeight B (Z i) ∧
      ¬ HasCoordinateForms (Z i)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (Germ (U : Filter I) ℂ) E)
      (ξ : Fin N → E), adjoin (Germ (U : Filter I) ℂ) (Set.range ξ) = ⊤ ∧
      LimitGeneric U Z ξ ∧ ¬ GeneralType (Germ (U : Filter I) ℂ) E := by
  classical
  choose c hc b using fun i => failureModel (h i)
  choose K kf ka ξ top gp ng using b
  let F := Germ (U : Filter I) ℂ
  let π : (I → ℂ) →+* F := Germ.coeRingHom (U : Filter I)
  let : Algebra ℂ F := (π.comp (Pi.constRingHom I ℂ)).toAlgebra
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have l : w977758 (𝒰 := U) (A := fun _ => ℂ) π := germProjection U
  obtain ⟨G, _, ϖ, l'⟩ := w302246 (𝒰 := U) K
  obtain ⟨β, hβ⟩ := l.map l' fun i => algebraMap ℂ (K i)
  obtain ⟨E, _, _, ρ, y, ht, hy, hρ⟩ := w287822 β fun i => ϖ fun n => ξ n i
  have ho : ∀ f, ρ (algebraMap F E (π f)) = ϖ fun i => algebraMap ℂ (K i) (f i) :=
    fun f => (hρ _).trans (hβ f)
  have hu : ∀ r, algebraMap ℂ F r = π fun _ => algebraMap ℂ ℂ r := fun _ => rfl
  obtain ⟨p, pt⟩ := w457789 l l' ρ ho hu hy gp
  refine ⟨E, inferInstance, inferInstance, y, ht, ?_, ?_⟩
  · intro P
    have rel (x : I → Fin N → ℂ) :
        (∀ A ∈ v034202 (fun i => π fun n => c n i) '' sys N B,
          aeval (fun j => π fun n => x n j) A = 0) ↔
          ∀ᶠ n in (U : Filter I), x n ∈ Z n := by
      let u := fun i => π fun n => c n i
      let w := fun i => π fun n => x n i
      have he (A : MvPolynomial (EquationSlot N B ⊕ Fin N) ℂ) :
          aeval (Sum.elim u w) A = 0 ↔
            ∀ᶠ n in (U : Filter I), aeval (Sum.elim (c n) (x n)) A = 0 :=
        l.w418405 (RingHom.id F) (γ := algebraMap ℂ F)
          (g := fun _ => algebraMap ℂ ℂ) hu (z := fun n => Sum.elim (c n) (x n))
          (y := Sum.elim u w) (fun j => by cases j <;> rfl) A
      simp only [forall_mem_image, w902159, hc, mem_ofPred_eq, sys, Set.forall_mem_range,
        eventually_all]
      exact forall_congr' fun j => he _
    rw [p]
    constructor
    · intro hP x hx
      have h₀ := hP _ ((rel x).mpr hx)
      rw [aeval_eq_eval] at h₀
      exact h₀
    · intro hP x hx
      choose z hz using fun i => l.w069986 (x i)
      let x' : I → Fin N → ℂ := fun i j => z j i
      have ex : (fun j => π fun i => x' i j) = x := funext hz
      have m := (rel x').mp (ex.symm ▸ hx)
      rw [aeval_eq_eval, ← ex]
      exact hP x' m
  · intro gt
    obtain ⟨κ, _, e, -, b'⟩ := w909611 ht
    have tb := w045520 l l' ρ ho hy top pt b'
    obtain ⟨i, gi⟩ := low w803620.Top.w018664 w803620.Top.w903139 w803620.Top.w485931
      l l' ρ ho hy top b' tb gt
    exact (ng i).mp gi

theorem limitGT : LimitGT := by
  classical
  intro I U N B Z h
  let bad := fun i => (∃ X, Irred X (Z i)) ∧ CutOutInWeight B (Z i) ∧ ¬ HasCoordinateForms (Z i)
  obtain ⟨i₀, h₀⟩ := h.exists
  let r := fun i => if bad i then i else i₀
  have hr (i) : bad (r i) := by unfold r; split <;> assumption
  obtain ⟨E,_,_,ξ,top,hξ,ng⟩ := all_bad U (Z ∘ r) hr
  refine ⟨E, inferInstance, inferInstance, ξ, top, ?_, ng⟩
  have eq (x : I → Fin N → ℂ) :
      (∀ᶠ i in (U : Filter I), x i ∈ (Z ∘ r) i) ↔ ∀ᶠ i in (U : Filter I), x i ∈ Z i := by
    apply Filter.eventually_congr
    filter_upwards [h] with i hi
    simp only [Function.comp_apply, r, show bad i from hi, ↓reduceIte]
  intro P
  rw [hξ P]
  exact forall_congr' fun x => imp_congr (eq x) Iff.rfl

end ER.Project04
