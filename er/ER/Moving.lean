import ER.ProgramChart
import ER.RowForms
import ER.UniformAvoid
import ER.Families
import ER.Descent

/-!
A qualitative formulation of what the remaining geometry has to prove.
Neither a uniform bound on the degree of the exceptional locus nor an
arithmetic estimate is requested here. Ultrafilters handle the uniformity
when the coefficients of the original polynomial vary.
-/

namespace ER

open Filter MvPolynomial
open UniformBombieriLang.DynamicalSetting
open UniformBombieriLang.UniformBounds.GeneralPosition

variable {d a b m : ℕ} {F : ℕ → Poly}

def AtGeneric {σ : Type} (d : ℕ) (F : ℕ → Poly) (good : ℕ → (σ → ℂ) → Prop) : Prop :=
  ∀ U : Ultrafilter (ℕ × (σ → ℂ)), JointlyGeneric (coefficients d ∘ F) U →
    ∃ᶠ t in (U : Filter (ℕ × (σ → ℂ))), good t.1 t.2

/-- Uniform polynomial bounds follow from a qualitative generic-point test. -/
theorem AtGeneric.cut {σ : Type} {good : ℕ → (σ → ℂ) → Prop}
    (hg : GenericFamily d F) (h : AtGeneric d F good) :
    ∃ D : ℕ, ∀ᶠ i in atTop, ∃ P : MvPolynomial σ ℂ, P ≠ 0 ∧ P.totalDegree ≤ D ∧
      ∀ v, eval v P ≠ 0 → good i v := by
  obtain ⟨D,hD⟩ := uniform_avoid (coefficients d ∘ F) hg.2
    (fun i => {v | ¬good i v}) (fun U hu => h U hu)
  refine ⟨D,hD.mono ?_⟩
  rintro i ⟨P,hp,hd,hv⟩
  exact ⟨P,hp,hd,fun v hne => by_contra fun hn => hne (hv v hn)⟩

def RowFormsAt (G : Poly) (v : Fin 2 → ℂ) : Prop :=
  ∀ x y : ℤ, ![(x : ℂ),(y : ℂ)] = v →
    ∀ P, Irreducible P → P ∣ rowCollisionEquation G x y →
      HasCoordinateForms {z : Fin 2 → ℂ | eval z P = 0}

def Program.FormsAt (g : Program a b m) (G : Poly) (B : ℕ)
    (v : Fin (Program.width a b) ⊕ Fin m → ℂ) : Prop :=
  ∀ l r Z, Irred (g.fiber G l r) Z → CutOutInWeight B Z → Z.Nontrivial →
    ∀ z ∈ Z, g.project z = v → HasCoordinateForms Z

theorem row_of_generic (hg : GenericFamily d F) {G : ℕ → Poly}
    (hd : ∀ i, (G i).totalDegree ≤ d) (hs : ∀ i, ¬Special (G i))
    (h : AtGeneric d F (fun i => RowFormsAt (G i))) :
    ∃ C, ∀ᶠ i in atTop, RowGeometry (G i) C (d+2) := by
  obtain ⟨C,hC⟩ := h.cut hg
  refine ⟨C+d,hC.mono ?_⟩
  rintro i ⟨P,hp,hdeg,hv⟩
  apply rowGeometry_of_nonspecial_factor_forms (G i) (hs i) (hd i) P hp hdeg
  exact fun x y he => hv _ he x y rfl

theorem Program.exceptional_of_generic (g : Program a b m) (hg : GenericFamily d F)
    {G : ℕ → Poly} {σ : ℕ}
    (h : AtGeneric d F (fun i => g.FormsAt (G i) (ack 23 (σ+1)))) :
    ∃ D, ∀ᶠ i in atTop, g.Exceptional (G i) D σ := by
  obtain ⟨D,hD⟩ := h.cut hg
  refine ⟨D,hD.mono ?_⟩
  rintro i ⟨P,hp,hdeg,hv⟩
  refine ⟨P,hp,hdeg,?_⟩
  intro l r Z hi hw hz hn z hmem
  by_contra he
  exact hn _ ((hv _ he l r Z hi hw hz z hmem rfl).dominates hz)

noncomputable def orientation (transpose : Bool) (G : Poly) := if transpose then swapPoly G else G

def MovingRows (d : ℕ) (F : ℕ → Poly) : Prop :=
  ∃ t : Bool, AtGeneric d F (fun i => RowFormsAt (orientation t (F i)))

/-- The schedule only has to depend on the generic family and the chosen size. -/
def MovingGrid (d : ℕ) (F : ℕ → Poly) (p m : ℕ) : Prop :=
  ∃ (a b : ℕ) (_ : Program.width a b = p) (g : Program a b m) (t : Bool),
    ∀ B : ℕ, AtGeneric d F (fun i => g.FormsAt (orientation t (F i)) B)

/-- Outstanding geometric assertion. This is a proposition, with no proof
asserted in this file. It contains no bound on integer points or image sizes. -/
def MovingInput : Prop :=
  ∀ d : ℕ, ∀ F : ℕ → Poly, GenericFamily d F →
    (∀ i, (complexify (F i)).totalDegree ≤ d ∧
      ¬ ComplexSpecial (complexify (F i)) ∧ ComplexIndecomp (complexify (F i))) →
    MovingRows d F ∨
    (∀ k : ℕ, 3 ≤ k → MovingGrid d F (2*k) (k^2)) ∨
    (∀ k : ℕ, 3 ≤ k → MovingGrid d F (altP k) (altM k))

private theorem orient_degree (t : Bool) (G : Poly) :
    (orientation t G).totalDegree = G.totalDegree := by
  cases t <;> simp [orientation, degree_swap]

theorem MovingGrid.eventually (hg : GenericFamily d F)
    (hd : ∀ i, (F i).totalDegree ≤ d) {p m : ℕ} (h : MovingGrid d F p m) :
    ∃ D σ, ∀ᶠ i in atTop, GridCase (F i) ⟨p,m,D,σ⟩ := by
  obtain ⟨a,b,rfl,g,t,hg'⟩ := h
  let σ := 1 + d + Program.size a b m
  obtain ⟨D,hD⟩ := g.exceptional_of_generic hg (σ:=σ) (hg' _)
  refine ⟨D,σ,hD.mono ?_⟩
  intro i hi A B ha he _ _
  have hdeg : (orientation t (F i)).totalDegree ≤ σ := by
    rw [orient_degree]
    exact (hd i).trans (by unfold σ; omega)
  have hchart := g.chart _ (by unfold σ; omega) (by unfold σ; omega) hdeg hi ha he
  cases t
  · exact Or.inl hchart
  · have hchart' := g.chart _ (by unfold σ; omega) (by unfold σ; omega)
      hdeg hi (he ▸ ha : 0 < B.card) he.symm
    exact Or.inr hchart'

theorem familyInput_of_moving (input : MovingInput) : FamilyInput := by
  intro d F hg hf
  have hd := fun i => (hf i).1
  have non := fun i => (hf i).2.1
  have hc := fun i => And.intro ((totalDegree_complexify (F i)).le.trans (hd i))
    (And.intro (nonspecial_complexify (non i)) (hf i).2.2.complexify)
  rcases input d F hg hc with ⟨t,hr⟩ | rect | alt
  · have hd' : ∀ i, (orientation t (F i)).totalDegree ≤ d := fun i =>
      (orient_degree t _).le.trans (hd i)
    have hn : ∀ i, ¬Special (orientation t (F i)) := by
      cases t <;> simpa [orientation, special_swap] using non
    obtain ⟨C,hC⟩ := row_of_generic hg hd' hn hr
    left
    refine ⟨C,hC.mono ?_⟩
    intro i hi
    cases t
    · exact Or.inl hi
    · exact Or.inr hi
  · exact .inr (.inl (fun k hk => (rect k hk).eventually hg hd))
  · exact .inr (.inr (fun k hk => (alt k hk).eventually hg hd))

theorem integerER_of_moving (u : UniformBombieriLang.Statement) (input : MovingInput) :
    IntegerER := integerER_of_families u (familyInput_of_moving input)

end ER
