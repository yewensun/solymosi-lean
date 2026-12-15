import Solymosi.FlipModel
import ER.AltLayout
import ER.NF.Uniform
import Solymosi.Statement

/-!
# Uniform diagonal expansion for a linear and a nonlinear summand

Swapping the operands at a gate preserves the table on A × A up to a
permutation of pairs. Both orientations have uniformly bounded row
fibers, so there is no need to discard exceptional rows.
-/
namespace Solymosi

open ER.NF Filter

namespace Flip
open Polynomial

private theorem row {q : Polynomial ℂ} {d : ℕ} (hd : q.natDegree ≤ d)
    (hq : 2 ≤ q.natDegree) (A : Finset ℂ) (t : Bool) (x z : ℂ) :
    (A.filter fun y => table (orientation t (addPoly X q)) x y = z).card ≤ d := by
  cases t
  · have hne : q - C (z-x) ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he,natDegree_C] at hq
      omega
    have hdeg : (q - C (z-x)).natDegree ≤ d := by rw [natDegree_sub_C]; exact hd
    refine (Finset.card_le_card ?_).trans (((q - C (z-x)).roots.toFinset_card_le.trans
      (q - C (z-x)).card_roots').trans hdeg)
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_C, sub_eq_zero]
    have he := (Finset.mem_filter.mp hy).2
    change table (addPoly X q) x y = z at he
    rw [table,eval_addPoly,eval_X] at he
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he)
  · refine le_trans (Finset.card_le_one.mpr ?_) (by omega)
    intro y hy w hw
    have he := (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hw).2.symm
    change table (swapPoly (addPoly X q)) x y = table (swapPoly (addPoly X q)) x w at he
    simp only [table,eval_swap,eval_addPoly,eval_X,add_left_inj] at he
    exact he

private theorem threshold (ubl : UniformBombieriLang.Statement)
    (lim : ER.LimitGT) (restrict : ER.RestrictGT) (hp : FlipGT)
    (d l : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ q : Polynomial ℂ, q.natDegree ≤ d → 2 ≤ q.natDegree →
      ∀ A : Finset ℂ, Inputs l A A → N ≤ A.card → 0 < A.card →
        (A.card : ℝ) ^ (2 - ε) ≤ (imageSize (addPoly X q) A A : ℝ) := by
  by_contra! hbad
  choose q hd hq A hK hn ha bad using hbad
  let F := fun i => addPoly X (q i)
  obtain ⟨φ, hφ, prime, generic⟩ := ER.generic_subsequence_prime (coefficients d ∘ F)
  have hg : GenericFamily d (F ∘ φ) := ⟨prime, generic⟩
  have deg (i : ℕ) : ((F ∘ φ) i).totalDegree ≤ d := by
    have hl := hq (φ i)
    have hu := hd (φ i)
    exact addPoly_degree (by rw [natDegree_X]; omega) hu (by simp) (by omega)
  obtain ⟨n,hsize,hpm⟩ := ER.Alternating.Grid.parameter_choice (half_pos hε)
  obtain ⟨a,b,hw,⟨D⟩⟩ := ER.Alternating.Grid.exists_layout
    (K:=2*n) (L:=2*n) (s:=2*n+1) (m:=ER.altM n) (by omega) (by omega) rfl
  let g := Program.ofER D.g
  let σ := 1 + d + l + Program.size a b (ER.altM n)
  have eff : 2 * (Program.width a b : ℝ) < (ER.altM n : ℝ) * ε := by
    change 2 * (ER.Program.width a b : ℝ) < _
    rw [hw]
    unfold ER.altM
    linarith
  have hgt := genericSystem hp D (by omega) hg deg (fun i => ⟨q (φ i),hq _,rfl⟩)
  have hdeg (i : ℕ) (j : Fin (ER.altM n)) :
      (orientation (direction D j) ((F ∘ φ) i)).totalDegree ≤ d :=
    (orient_degree _ _).le.trans (deg i)
  obtain ⟨C,ev⟩ := Program.Flip.exceptional lim restrict g hdeg hg.2 hgt σ
  obtain ⟨N,step⟩ := network_threshold ubl ε hε (Program.width a b) (ER.altM n)
    ((d+1)*C) σ eff
  obtain ⟨i,hi,hN⟩ := (ev.and (eventually_ge_atTop N)).exists
  obtain ⟨chart⟩ := Program.Flip.chart g _ (by unfold σ; omega) (by unfold σ; omega)
    (fun j => (hdeg i j).trans (by unfold σ; omega)) hi (ha (φ i)) rfl
    ((hK (φ i)).mono (by unfold σ; omega))
  obtain ⟨net⟩ := ER.NF.Flip.Chart.network (F:=F (φ i)) (direction D) chart (ha (φ i))
    (fun j x _ z => row (hd (φ i)) (hq (φ i)) _ _ x z)
  exact (bad (φ i)).not_ge (step _ _ _ ((hN.trans (hφ.id_le i)).trans (hn _)) rfl net)

end Flip

theorem linearSum_of_flip (u : UniformBombieriLang.Statement)
    (lim : ER.LimitGT) (restrict : ER.RestrictGT) (hp : FlipGT) : LinearSum := by
  intro d l _ _ ε hε
  obtain ⟨N,step⟩ := Flip.threshold u lim restrict hp d l ε hε
  let K := N^2 + 1
  have hk : 0 < (K : ℝ) := by unfold K; positivity
  refine ⟨1/(K : ℝ), by positivity, ?_⟩
  intro q hd hq A hK hn
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk]
  by_cases ht : N ≤ A.card
  · have h := step q hd hq A hK ht hn
    simp only [imageSize,table,eval_addPoly,Polynomial.eval_X] at h
    exact h.trans (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast (show 1 ≤ K by unfold K; omega)))
  have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hn
  have hpow : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1
      (show (2 : ℝ) - ε ≤ 2 from sub_le_self _ hε.le)
  have hI : 0 < ((A ×ˢ A).image (fun z => z.1 + q.eval z.2)).card :=
    Finset.card_pos.mpr (((Finset.card_pos.mp hn).product (Finset.card_pos.mp hn)).image _)
  have hnat : A.card^2 ≤ ((A ×ˢ A).image (fun z => z.1 + q.eval z.2)).card * K := by
    calc
      _ ≤ N^2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ K := by unfold K; omega
      _ ≤ _ := Nat.le_mul_of_pos_left _ hI
  exact hpow.trans (by exact_mod_cast hnat)

end Solymosi
