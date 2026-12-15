import ER.NF.Reduction
import ER.NF.Generic

/-!
# Uniformity over complex coefficient families

The field degree bound `l` is fixed when passing to a generic subsequence.
The common number field can vary among all fields of degree at most `l`.
-/
namespace ER.NF
open Finset Filter

def GridCase (l : ℕ) (F : Poly) (z : Shape) : Prop :=
  ∀ A B : Finset ℂ, Inputs l A B → 0 < A.card → A.card = B.card →
    Clean F A B → Clean (swapPoly F) B A →
    Nonempty (Chart F A B z.p z.m z.D z.σ) ∨
      Nonempty (Chart (swapPoly F) B A z.p z.m z.D z.σ)

/-- On each generic family, either the row collision curves suffice or
one of the two network constructions gives charts for every grid size. -/
def FamilyInput (l : ℕ) : Prop :=
  ∀ d : ℕ, ∀ F : ℕ → Poly, GenericFamily d F →
    (∀ i, (F i).totalDegree ≤ d ∧ ¬ Special (F i) ∧ Indecomp (F i)) →
    (∃ C, ∀ᶠ i in atTop,
      RowGeometry (F i) C (d+2+l) ∨ RowGeometry (swapPoly (F i)) C (d+2+l)) ∨
    (∀ k : ℕ, 3 ≤ k → ∃ D σ, ∀ᶠ i in atTop, GridCase l (F i) ⟨2*k,k^2,D,σ⟩) ∨
    (∀ k : ℕ, 3 ≤ k → ∃ D σ, ∀ᶠ i in atTop, GridCase l (F i) ⟨altP k,altM k,D,σ⟩)

private lemma row_mono {F : Poly} {C C' σ : ℕ} (h : RowGeometry F C σ)
    (hle : C ≤ C') : RowGeometry F C' σ := by
  obtain ⟨q, hn, hd, hσ, hg⟩ := h
  exact ⟨q, hn, hd.trans hle, hσ, hg⟩

private noncomputable def box (C : ℕ) (δ : ℝ) : Finset Shape := by
  classical
  let r := range (C+1)
  exact ((r ×ˢ r ×ˢ r ×ˢ r).image
    (fun t => Shape.mk t.1 t.2.1 t.2.2.1 t.2.2.2)).filter (fun z => 2 * (z.p : ℝ) < z.m * δ)

private theorem in_box (z : Shape) (δ : ℝ) (hz : 2 * (z.p : ℝ) < z.m * δ)
    (C : ℕ) (hc : z.p + z.m + z.D + z.σ ≤ C) : z ∈ box C δ := by
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(z.p,z.m,z.D,z.σ), ?_, rfl⟩, hz⟩
  simp only [mem_product,mem_range]
  omega

/-- Uniformity follows from the generic-family assertion, by a Noetherian
subsequence argument even when the polynomial varies with the input size. -/
theorem dichotomy_of_families {l : ℕ} (input : FamilyInput l) : GeometricDichotomy l := by
  intro d δ hp _
  let good (G : Poly) (C : ℕ) := RowGeometry G C (d+2+l) ∨
    RowGeometry (swapPoly G) C (d+2+l) ∨ ∃ z ∈ box C δ, GridCase l G z
  suffices ∃ C, ∀ G : Poly, G.totalDegree ≤ d → ¬ Special G → Indecomp G → good G C by
    obtain ⟨C,h⟩ := this
    refine ⟨C,box C δ,fun _ hz => (mem_filter.mp hz).2,?_⟩
    intro F hd hf hi
    rcases h F hd hf hi with h | h | ⟨z,hz,h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (fun A B hK hn he ca cb => ⟨z,hz,h A B hK hn he ca cb⟩))
  by_contra! hn
  choose F hd hf hi bad using hn
  obtain ⟨φ, hφ, prime, generic⟩ := generic_subsequence_prime (coefficients d ∘ F)
  have base : GenericFamily d (F ∘ φ) := ⟨prime, generic⟩
  have exclude (z : Shape) (hz : 2 * (z.p : ℝ) < z.m * δ)
      (ev : ∀ᶠ i in atTop, GridCase l (F (φ i)) z) : False := by
    obtain ⟨i, hi', he⟩ := (ev.and (eventually_ge_atTop (z.p+z.m+z.D+z.σ))).exists
    exact bad (φ i) (.inr (.inr ⟨z,in_box z δ hz (φ i) (he.trans (hφ.id_le i)),hi'⟩))
  rcases input d (F ∘ φ) base (fun i => ⟨hd _,hf _,hi _⟩) with ⟨C,hr⟩ | rect | alt
  · obtain ⟨i,hi',he⟩ := (hr.and (eventually_ge_atTop C)).exists
    have hc : C ≤ φ i := he.trans (hφ.id_le i)
    exact bad (φ i) (hi'.elim (fun h => .inl (row_mono h hc))
      (fun h => .inr (.inl (row_mono h hc))))
  · obtain ⟨k,hk⟩ := exists_nat_gt (max (3 : ℝ) (4 / δ))
    have hk3 : 3 ≤ k := by exact_mod_cast ((le_max_left _ _).trans hk.le)
    obtain ⟨D,σ,he⟩ := rect k hk3
    apply exclude ⟨2*k,k^2,D,σ⟩ _ he
    have hc := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hk)
    have ht := mul_lt_mul_of_pos_left hc (show (0 : ℝ) < k by exact_mod_cast (by omega : 0 < k))
    dsimp
    push_cast
    linarith
  · obtain ⟨k,hk,hk'⟩ := Alternating.Grid.parameter_choice (half_pos hp)
    obtain ⟨D,σ,he⟩ := alt k hk
    apply exclude ⟨altP k,altM k,D,σ⟩ _ he
    change 2 * ((altP k : ℕ) : ℝ) < (altM k : ℝ) * δ
    change (altP k : ℝ) < δ / 2 * (altM k : ℝ) at hk'
    linarith

theorem numberFieldER_of_families (u : UniformBombieriLang.Statement)
    (h : ∀ l, FamilyInput l) : ER.NumberFieldER :=
  numberFieldER_of_geometry u (fun l => dichotomy_of_families (h l))

end ER.NF
