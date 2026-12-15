import ER.NF.MovingGridGT
import ER.NF.Uniform
import Solymosi.Clean

/-!
# From generic boundary geometry to uniform expansion

We pass to a generic subsequence after fixing the exponent and the degree
of the input field. The class of allowed complex polynomials is arbitrary.
-/
namespace Solymosi
open ER.NF Filter

def Efficient {k : Type} [Field k] (H : MvPolynomial (Fin 2) k) (δ : ℝ) : Prop :=
  ∃ (a b m : ℕ) (g : ER.Program a b m),
    2 * (ER.Program.width a b : ℝ) < m * δ ∧ g.BoundaryGT H

theorem clean_threshold (ubl : UniformBombieriLang.Statement)
    (lim : ER.LimitGT) (restrict : ER.RestrictGT)
    (d l : ℕ) (δ : ℝ) (hp : 0 < δ) (P : Poly → Prop)
    (geom : ∀ (G : ℕ → Poly) (hg : GenericFamily d G),
      (∀ i, (G i).totalDegree ≤ d) → (∀ i, P (G i)) →
      Efficient (geometricModel hg false) δ) :
    ∃ N : ℕ, ∀ F : Poly, F.totalDegree ≤ d → P F →
      ∀ A B : Finset ℂ, Inputs l A B → N ≤ A.card → 0 < A.card → A.card = B.card →
      Clean F A B → (A.card : ℝ) ^ (2 - δ) ≤ (imageSize F A B : ℝ) := by
  by_contra! hbad
  choose F hd hF A B hK hn ha he hc bad using hbad
  obtain ⟨φ, hφ, prime, generic⟩ := ER.generic_subsequence_prime (coefficients d ∘ F)
  have base : GenericFamily d (F ∘ φ) := ⟨prime, generic⟩
  have deg : ∀ i, ((F ∘ φ) i).totalDegree ≤ d := fun i => hd _
  obtain ⟨a,b,m,g,eff,hg⟩ := geom _ base deg (fun i => hF _)
  let prog := Program.ofER g
  let σ := 1 + d + l + Program.size a b m
  obtain ⟨D,ev⟩ := prog.exceptional_of_generic base (σ := σ)
    (prog.formsAt_of_boundaryGT lim restrict base deg false hg _)
  obtain ⟨N,step⟩ := network_threshold ubl δ hp (Program.width a b) m ((d+1)*D) σ eff
  obtain ⟨i,hi,hN⟩ := (ev.and (eventually_ge_atTop N)).exists
  have hle : (F (φ i)).totalDegree ≤ σ := (hd _).trans (by unfold σ; omega)
  obtain ⟨chart⟩ := prog.chart (F (φ i)) (by unfold σ; omega) (by unfold σ; omega)
    hle hi (ha _) (he _) ((hK (φ i)).mono (by unfold σ; omega))
  obtain ⟨net⟩ := chart.network (ha _) (hc _) (hd _)
  exact (bad (φ i)).not_ge (step _ _ _ ((hN.trans (hφ.id_le i)).trans (hn _)) (he _) net)
private lemma power_sq (n : ℕ) (hn : 0 < n) (δ : ℝ) (hp : 0 < δ) :
    (n : ℝ) ^ (2 - δ) ≤ (n : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simpa using Real.rpow_le_rpow_of_exponent_le h1
    (show (2 : ℝ) - δ ≤ 2 from sub_le_self _ hp.le)


/-- Removing exceptional rows and treating the finite initial range loses
only a uniform factor. The program may depend on the coefficient family. -/
theorem expansion (ubl : UniformBombieriLang.Statement)
    (lim : ER.LimitGT) (restrict : ER.RestrictGT)
    (d l : ℕ) (ε : ℝ) (hε : 0 < ε) (P : Poly → Prop)
    (hv : ∀ F, P F → Varies F)
    (geom : ∀ (δ : ℝ), 0 < δ → ∀ (G : ℕ → Poly) (hg : GenericFamily d G),
      (∀ i, (G i).totalDegree ≤ d) → (∀ i, P (G i)) →
      Efficient (geometricModel hg false) δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : Poly, F.totalDegree ≤ d → P F →
      ∀ A B : Finset ℂ, Inputs l A B → 0 < A.card → A.card = B.card →
      c * (A.card : ℝ) ^ (2 - ε) ≤ (imageSize F A B : ℝ) := by
  let δ := min ε 1
  have hp : 0 < δ := lt_min hε zero_lt_one
  have hle : δ ≤ 1 := min_le_right _ _
  obtain ⟨N,step⟩ := clean_threshold ubl lim restrict d l δ hp P (geom δ hp)
  let T := 2 * (d + N + 1)
  let K := T^2 + 4
  have hk : 0 < (K : ℝ) := by unfold K; positivity
  refine ⟨1/(K : ℝ), by positivity, ?_⟩
  intro F hd hf A B hK hn hAB
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk, mul_comm _ (K : ℝ)]
  have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hn
  refine (Real.rpow_le_rpow_of_exponent_le h1
    (sub_le_sub_left (min_le_left ε 1) (2 : ℝ))).trans ?_
  have hpow := power_sq A.card hn δ hp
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
  obtain ⟨a,b,haA,hbB,hab,hhalf,hc,hl⟩ := clean_subset F (hv F hf) A B hAB (by omega)
  have ha : 0 < a.card := by omega
  have hN : N ≤ a.card := by unfold T at ht; omega
  have hsmall := step F hd hf a b (hK.subset haA hbB) hN ha hab hc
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

end Solymosi
