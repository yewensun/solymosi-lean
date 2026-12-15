import ER.AltLayout
import Solymosi.Uniform
import Solymosi.ModelBounds
import Solymosi.Statement
import Solymosi.SumModel
import Solymosi.ProductModel
import Solymosi.DoubleSum
import Solymosi.ProductGT
import Solymosi.Layers
import Solymosi.VertexBoundary

/-!
# The two expansion estimates with independent inputs

In both arguments the sampling coordinates are elements of the original
input sets. This preserves the bound on the number field even for arbitrary
complex coefficients.
-/
namespace Solymosi
open ER.NF

private theorem additive_network {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (strict : ER.StrictAbsoluteGT) (δ : ℝ) (hp : 0 < δ)
    (u v : Polynomial k) (hu : 2 ≤ u.natDegree) (hv : 2 ≤ v.natDegree) :
    Efficient (addPoly u v) δ := by
  obtain ⟨n,hn,hn'⟩ := ER.Alternating.Grid.parameter_choice (half_pos hp)
  obtain ⟨a,b,hw,⟨D⟩⟩ := ER.Alternating.Grid.exists_layout
    (K := 2*n) (L := 2*n) (s := 2*n+1) (m := ER.altM n) (by omega) (by omega) rfl
  refine ⟨a,b,_,D.g,?_,DoubleSum.boundaryGT strict D hu hv⟩
  rw [hw]
  change (ER.altP n : ℝ) < δ / 2 * (ER.altM n : ℝ) at hn'
  change 2 * (ER.altP n : ℝ) < (ER.altM n : ℝ) * δ
  linarith

private theorem multiplicative_network {k : Type} [Field k] [CharZero k]
    (strict : ER.StrictAbsoluteGT) (restrict : ER.RestrictGT) (δ : ℝ) (hp : 0 < δ)
    (u v : Polynomial k) (hu : 0 < u.natDegree) (hv : 0 < v.natDegree)
    (hr : ∃ a b, a ≠ b ∧ u.eval a = 0 ∧ u.eval b = 0) :
    Efficient (mulPoly u v) δ := by
  obtain ⟨α,β,hne,ha,hb⟩ := hr
  obtain ⟨n,hn⟩ := exists_nat_gt (4 / δ)
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  have : NeZero n := ⟨Nat.ne_of_gt (by exact_mod_cast hn')⟩
  refine ⟨_,_,_,Layers.program n,?_,?_⟩
  · change 2 * (Layers.Width n : ℝ) < ↑(n^3) * δ
    rw [Layers.width_eq]
    push_cast
    have h := mul_lt_mul_of_pos_left ((div_lt_iff₀ hp).mp hn)
      (pow_pos hn' 2)
    linarith
  · apply boundary_of_vertices _ restrict (mulPoly_vertical hu hv)
    intro E _ _ x hx ht gen hi
    exact productGT strict (Layers.program n) (Layers.two_poles n) hu hv ha hb hne hx ht gen hi

theorem nonlinearSum_of_geometry (ubl : UniformBombieriLang.Statement)
    (lim : ER.LimitGT) (restrict : ER.RestrictGT) (strict : ER.StrictAbsoluteGT) :
    NonlinearSum := by
  intro d l _ _ ε hε
  let P := fun F : Poly => ∃ u v : Polynomial ℂ,
    2 ≤ u.natDegree ∧ 2 ≤ v.natDegree ∧ F = addPoly u v
  have varies : ∀ F, P F → Varies F := by
    rintro _ ⟨u,v,_,hv,rfl⟩
    exact varies_addPoly u v (by omega)
  have geom : ∀ (δ : ℝ), 0 < δ → ∀ (G : ℕ → Poly) (hg : GenericFamily d G),
      (∀ i, (G i).totalDegree ≤ d) → (∀ i, P (G i)) →
      Efficient (geometricModel hg false) δ := by
    intro δ hp G hg hd h
    obtain ⟨u,v,hu,hv,he⟩ := geometricModel_add hg hd h
    rw [he]
    exact additive_network strict δ hp u v hu hv
  obtain ⟨c,hc,h⟩ := expansion ubl lim restrict d l ε hε P varies geom
  refine ⟨c,hc,?_⟩
  intro u v du dv hu hv A B hK ha hab
  simpa only [imageSize, table, eval_addPoly] using
    h (addPoly u v) (addPoly_degree du dv (by omega) (by omega)) ⟨u,v,hu,hv,rfl⟩ A B hK ha hab

theorem product_of_geometry (ubl : UniformBombieriLang.Statement)
    (lim : ER.LimitGT) (restrict : ER.RestrictGT) (strict : ER.StrictAbsoluteGT) :
    Product := by
  intro d l _ _ ε hε
  let P := fun F : Poly => ∃ u v : Polynomial ℂ,
    0 < u.natDegree ∧ 0 < v.natDegree ∧ TwoRoots u ∧ F = mulPoly u v
  have varies : ∀ F, P F → Varies F := by
    rintro _ ⟨u,v,hu,hv,_,rfl⟩
    exact varies_mulPoly u v hu hv
  have geom : ∀ (δ : ℝ), 0 < δ → ∀ (G : ℕ → Poly) (hg : GenericFamily (d+d) G),
      (∀ i, (G i).totalDegree ≤ d+d) → (∀ i, P (G i)) →
      Efficient (geometricModel hg false) δ := by
    intro δ hp G hg hd h
    obtain ⟨u,v,hu,hv,hr,he⟩ := geometricModel_product hg hd h
    rw [he]
    exact multiplicative_network strict restrict δ hp u v hu hv hr
  obtain ⟨c,hc,h⟩ := expansion ubl lim restrict (d+d) l ε hε P varies geom
  refine ⟨c,hc,?_⟩
  intro u v du dv hu hv hr A B hK ha hab
  simpa only [imageSize, table, eval_mulPoly] using
    h (mulPoly u v) (mulPoly_degree du dv hu hv) ⟨u,v,hu,hv,hr,rfl⟩ A B hK ha hab

/-- The hypothesis on distinct roots may be imposed on either factor. -/
theorem Product.either_factor (h : Product) (d l : ℕ) (hd : 0 < d) (hl : 0 < l)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ u v : Polynomial ℂ, u.natDegree ≤ d → v.natDegree ≤ d →
    0 < u.natDegree → 0 < v.natDegree → TwoRoots u ∨ TwoRoots v →
    ∀ A B : Finset ℂ, Inputs l A B → 0 < A.card → A.card = B.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤
        (((A ×ˢ B).image (fun z => u.eval z.1 * v.eval z.2)).card : ℝ) := by
  obtain ⟨c,hc,good⟩ := h d l hd hl ε hε
  refine ⟨c,hc,?_⟩
  intro u v du dv hu hv hr A B hK ha he
  rcases hr with h₁ | h₂
  · exact good u v du dv hu hv h₁ A B hK ha he
  have hg := good v u dv du hv hu h₂ B A hK.swap (he ▸ ha) he.symm
  rw [← he, ← Finset.image_swap_product B A, Finset.image_image] at hg
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, mul_comm (v.eval _) (u.eval _)] using hg

end Solymosi
