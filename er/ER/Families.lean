import ER.Reduction
import ER.Generic
import ER.Alternating

/-!
Pass from a geometric assertion about a single generic coefficient family to
uniform constants in all degrees. The missing input is displayed as 'FamilyInput'.
The rectangular and alternating networks have different numbers of vertices.
-/
namespace ER
open Finset Filter

abbrev Exponents (d : ℕ) := Fin 2 → Fin (d+1)

noncomputable def coefficients (d : ℕ) (F : Poly) (a : Exponents d) : ℂ :=
  (F.coeff (Finsupp.equivFunOnFinite.symm fun j => (a j).val) : ℂ)

lemma coefficients_injective {d : ℕ} {F G : Poly} (hF : F.totalDegree ≤ d)
    (hG : G.totalDegree ≤ d) (he : coefficients d F = coefficients d G) : F = G := by
  apply MvPolynomial.ext
  intro s
  by_cases hs : ∀ j, s j ≤ d
  · let a : Exponents d := fun j => ⟨s j, Nat.lt_succ_of_le (hs j)⟩
    have h := congrFun he a
    have hv : Finsupp.equivFunOnFinite.symm (fun j => (a j).val) = s := by
      apply Finsupp.equivFunOnFinite.injective
      rw [Equiv.apply_symm_apply]
      rfl
    unfold coefficients at h
    rw [hv] at h
    exact Complex.ofReal_injective h
  push Not at hs
  obtain ⟨j, hj⟩ := hs
  have hz (P : Poly) (hP : P.totalDegree ≤ d) : P.coeff s = 0 := by
    by_contra h
    have hmem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr h
    exact (not_le.mpr hj) ((MvPolynomial.le_degreeOf_of_mem_support j hmem).trans
      ((MvPolynomial.degreeOf_le_totalDegree P j).trans hP))
  rw [hz F hF, hz G hG]

/-- A subsequence dense in an irreducible coefficient locus and eventually
outside each fixed proper algebraic exception in it. -/
def GenericFamily (d : ℕ) (F : ℕ → Poly) : Prop :=
  (MvPolynomial.vanishingIdeal ℂ (Set.range (coefficients d ∘ F))).IsPrime ∧
  ∀ P : MvPolynomial (Exponents d) ℂ,
    (∀ i, MvPolynomial.eval (coefficients d (F i)) P = 0) ∨
      ∀ᶠ i in atTop, MvPolynomial.eval (coefficients d (F i)) P ≠ 0

def GridCase (F : Poly) (z : Shape) : Prop :=
  ∀ A B : Finset ℤ, 0 < A.card → A.card = B.card →
    Clean F A B → Clean (swapPoly F) B A →
    Nonempty (Chart F A B z.p z.m z.D z.σ) ∨
      Nonempty (Chart (swapPoly F) B A z.p z.m z.D z.σ)

def altP (k : ℕ) := (Alternating.Grid.paths (2*k) (2*k) (2*k+1)).card
def altM (k : ℕ) := (Alternating.Grid.gates (2*k) (2*k) (2*k+1)).card

/-- No image-size conclusion occurs in this geometric input. It asks for the
row-curve alternative or charts on generic coefficient families for each of the
two grid sizes. In an application the constant σ for a plane curve is d+2. -/
def FamilyInput : Prop :=
  ∀ d : ℕ, ∀ F : ℕ → Poly, GenericFamily d F →
    (∀ i, (F i).totalDegree ≤ d ∧ ¬ Special (F i) ∧ Indecomp (F i)) →
    (∃ C, ∀ᶠ i in atTop,
      RowGeometry (F i) C (d+2) ∨ RowGeometry (swapPoly (F i)) C (d+2)) ∨
    (∀ k : ℕ, 3 ≤ k → ∃ D σ, ∀ᶠ i in atTop, GridCase (F i) ⟨2*k,k^2,D,σ⟩) ∨
    (∀ k : ℕ, 3 ≤ k → ∃ D σ, ∀ᶠ i in atTop, GridCase (F i) ⟨altP k,altM k,D,σ⟩)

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
theorem dichotomy_of_families (input : FamilyInput) : GeometricDichotomy := by
  intro d δ hp _
  let good (G : Poly) (C : ℕ) := RowGeometry G C (d+2) ∨
    RowGeometry (swapPoly G) C (d+2) ∨ ∃ z ∈ box C δ, GridCase G z
  suffices ∃ C, ∀ G : Poly, G.totalDegree ≤ d → ¬ Special G → Indecomp G → good G C by
    obtain ⟨C,h⟩ := this
    refine ⟨C,d+2,box C δ,fun _ hz => (mem_filter.mp hz).2,?_⟩
    intro F hd hf hi
    rcases h F hd hf hi with h | h | ⟨z,hz,h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (fun A B hn he ca cb => ⟨z,hz,h A B hn he ca cb⟩))
  by_contra! hn
  choose F hd hf hi bad using hn
  obtain ⟨φ, hφ, prime, generic⟩ := generic_subsequence_prime (coefficients d ∘ F)
  have base : GenericFamily d (F ∘ φ) := ⟨prime, generic⟩
  have exclude (z : Shape) (hz : 2 * (z.p : ℝ) < z.m * δ)
      (ev : ∀ᶠ i in atTop, GridCase (F (φ i)) z) : False := by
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

theorem integerER_of_families (u : UniformBombieriLang.Statement)
    (input : FamilyInput) : IntegerER :=
  integerER_of_geometry u (dichotomy_of_families input)

end ER
