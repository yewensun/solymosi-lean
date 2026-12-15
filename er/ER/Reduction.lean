import ER.Chart
import ER.RowLang

/-!
# The integer statement and a conditional reduction

'IntegerER' is the target with exactly the classical alternatives. This file
proves it from two explicit hypotheses. 'GeometricDichotomy' is a substantial
open obligation in this formalization. Neither premise is declared as an axiom.
-/

namespace ER
open Finset

def IntegerER : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ F : Poly, F.totalDegree ≤ d → ¬ Special F →
      ∀ A B : Finset ℤ, 0 < A.card → A.card = B.card →
        c * (A.card : ℝ) ^ (2 - ε) ≤
          (((A ×ˢ B).image (fun z => table F z.1 z.2)).card : ℝ)

structure Shape where
  p : ℕ
  m : ℕ
  D : ℕ
  σ : ℕ
  deriving DecidableEq

/-- Remaining dichotomy. A finite list of shapes allows different networks on
different coefficient strata. Each chart must exhibit a nonzero polynomial
and prove the full exceptional-locus property for every indicated fiber. -/
def GeometricDichotomy : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
    ∃ (C σ : ℕ) (shapes : Finset Shape),
      (∀ z ∈ shapes, 2 * (z.p : ℝ) < z.m * δ) ∧
      ∀ F : Poly, F.totalDegree ≤ d → ¬ Special F → Indecomp F →
        RowGeometry F C σ ∨ RowGeometry (swapPoly F) C σ ∨
          ∀ A B : Finset ℤ, 0 < A.card → A.card = B.card →
            Clean F A B → Clean (swapPoly F) B A →
            ∃ z ∈ shapes, Nonempty (Chart F A B z.p z.m z.D z.σ) ∨
              Nonempty (Chart (swapPoly F) B A z.p z.m z.D z.σ)

private lemma uniform_threshold (u : UniformBombieriLang.Statement)
    (d : ℕ) (δ : ℝ) (hp : 0 < δ) (shapes : Finset Shape)
    (h : ∀ z ∈ shapes, 2 * (z.p : ℝ) < z.m * δ) :
    ∃ N : ℕ, ∀ z ∈ shapes, ∀ F : Poly, F.totalDegree ≤ d → ∀ A B : Finset ℤ,
      N ≤ A.card → 0 < A.card → A.card = B.card → Clean F A B →
      Chart F A B z.p z.m z.D z.σ →
      (A.card : ℝ) ^ (2 - δ) ≤ (imageSize F A B : ℝ) := by
  have each (z : Shape) (hz : z ∈ shapes) :=
    network_threshold u δ hp z.p z.m ((d+1)*z.D) z.σ (h z hz)
  choose! cut good using each
  refine ⟨shapes.sup cut, ?_⟩
  intro z hz F hd A B hn ha hb hc g
  obtain ⟨r⟩ := g.network ha hc hd
  exact good z hz F A B ((Finset.le_sup hz).trans hn) hb r

private lemma power_sq (n : ℕ) (hn : 0 < n) (δ : ℝ) (hp : 0 < δ) :
    (n : ℝ) ^ (2 - δ) ≤ (n : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simpa using Real.rpow_le_rpow_of_exponent_le h1
    (show (2 : ℝ) - δ ≤ 2 from sub_le_self _ hp.le)

private lemma row_bound (u : UniformBombieriLang.Statement)
    (d C σ : ℕ) (F : Poly) (hd : F.totalDegree ≤ d) (hf : ¬ Special F)
    (A B : Finset ℤ) (hn : 0 < A.card) (hAB : A.card = B.card)
    (hbig : 2 * d ≤ A.card) (hg : RowGeometry F C σ) :
    (A.card : ℝ) ^ 2 ≤ ((4 * (C * d + ack 23 (σ+1)) : ℕ) : ℝ) * imageSize F A B := by
  have h : A.card ^ 2 ≤ 4 * (C * d + ack 23 (σ+1)) * imageSize F A B :=
    (row_quadratic u F hf C σ hg A B hAB hn (by omega)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)))
  exact_mod_cast h

set_option maxHeartbeats 600000 in
private theorem inner_bound (u : UniformBombieriLang.Statement) (G : GeometricDichotomy)
    (d : ℕ) (δ : ℝ) (hp : 0 < δ) (hle : δ ≤ 1) :
    ∃ K : ℕ, ∀ F : Poly, F.totalDegree ≤ d → ¬ Special F → Indecomp F →
      ∀ A B : Finset ℤ, 0 < A.card → A.card = B.card →
      (A.card : ℝ) ^ (2 - δ) ≤ (K : ℝ) * imageSize F A B := by
  obtain ⟨C,σ,shapes,hs,hg⟩ := G d δ hp hle
  obtain ⟨N, step⟩ := uniform_threshold u d δ hp shapes hs
  let T := 2 * (d + N + 1)
  let R := 4 * (C * d + ack 23 (σ+1))
  let K := T^2 + R + 4
  refine ⟨K, ?_⟩
  intro F hd hf hi A B hn hAB
  have hpow := power_sq A.card hn δ hp
  have hR : (R : ℝ) ≤ K := by exact_mod_cast (show R ≤ K by unfold K; omega)
  have hfour : (4 : ℝ) ≤ K := by exact_mod_cast (show 4 ≤ K by unfold K; omega)
  have hpos : 0 < B.card := hAB ▸ hn
  by_cases ht : A.card < T
  · have hI : 0 < imageSize F A B := by
      exact Finset.card_pos.mpr (((Finset.card_pos.mp hn).product
        (Finset.card_pos.mp hpos)).image _)
    have hnat : A.card^2 ≤ K * imageSize F A B := by
      calc
        _ ≤ T^2 := Nat.pow_le_pow_left ht.le _
        _ ≤ K := by unfold K; omega
        _ ≤ _ := Nat.le_mul_of_pos_right _ hI
    exact hpow.trans (by exact_mod_cast hnat)
  have big : 2*d ≤ A.card := by unfold T at ht; omega
  rcases hg F hd hf hi with reg | reg | graphs
  · exact hpow.trans ((row_bound u d C σ F hd hf A B hn hAB big reg).trans
      (mul_le_mul_of_nonneg_right hR (by positivity)))
  · have h := row_bound u d C σ (swapPoly F) (by rwa [degree_swap])
      (mt (special_swap F).mp hf) B A hpos hAB.symm (hAB ▸ big) reg
    rw [imageSize_swap, ← hAB] at h
    exact hpow.trans (h.trans (mul_le_mul_of_nonneg_right hR (by positivity)))
  · obtain ⟨a,b,hab,hhalf,hc,hc',hl⟩ := clean_subset_both F hf A B hAB (by omega)
    have ha : 0 < a.card := by omega
    have hN : N ≤ a.card := by unfold T at ht; omega
    obtain ⟨z,hz,choice⟩ := graphs a b ha hab hc hc'
    have hsmall : (a.card : ℝ) ^ (2 - δ) ≤ (imageSize F a b : ℝ) := by
      rcases choice with g | g
      · exact step z hz F hd a b hN ha hab hc (Classical.choice g)
      · have h := step z hz (swapPoly F) (by rwa [degree_swap]) b a
          (hab ▸ hN) (hab ▸ ha) hab.symm hc' (Classical.choice g)
        rwa [imageSize_swap, ← hab] at h
    have h2 : (2 : ℝ) ^ (2 - δ) ≤ 4 := by
      have h := power_sq 2 (by decide) δ hp
      norm_num at h
      exact h
    calc
      _ ≤ (2 * (a.card : ℝ)) ^ (2 - δ) := Real.rpow_le_rpow
        (by positivity) (by exact_mod_cast hhalf) (by linarith)
      _ = _ := Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : (0 : ℝ) ≤ a.card)
      _ ≤ (K : ℝ) * (imageSize F A B : ℝ) :=
        mul_le_mul (h2.trans hfour) (hsmall.trans (by exact_mod_cast hl))
          (by positivity) (by positivity)

/-- End-to-end reduction, with both outstanding hypotheses visible. -/
theorem integerER_of_geometry (u : UniformBombieriLang.Statement)
    (geometry : GeometricDichotomy) : IntegerER := by
  intro d ε hε
  let δ := min ε 1
  have hp : 0 < δ := lt_min hε zero_lt_one
  obtain ⟨K,hK⟩ := inner_bound u geometry d δ hp (min_le_right _ _)
  let M := K*d + 1
  have hm : 0 < (M : ℝ) := by unfold M; positivity
  refine ⟨1/(M : ℝ), by positivity, ?_⟩
  intro F hd hf A B hn hAB
  obtain ⟨G,hg,hi,hdeg,hl⟩ := peel F hf
  have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hn
  have hcmp := Real.rpow_le_rpow_of_exponent_le h1
    (sub_le_sub_left (min_le_left ε 1) (2 : ℝ))
  have hi' := hK G (hdeg.trans hd) hg hi A B hn hAB
  have loss : K * imageSize G A B ≤ M * imageSize F A B := by
    calc
      _ ≤ K * (d * imageSize F A B) := Nat.mul_le_mul_left _
        ((hl A B).trans (Nat.mul_le_mul_right _ hd))
      _ = K * d * imageSize F A B := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  change 1 / (M : ℝ) * _ ≤ (imageSize F A B : ℝ)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm, mul_comm _ (M : ℝ)]
  exact hcmp.trans (hi'.trans (by exact_mod_cast loss))

end ER
