import ER.RectHistory
import ER.DoubleFactor
import ER.Variation

/-!
# Valuation weights of the two-root rectangle

The program numbers rows from the top and uses the Boolean true for
the input. The variation lemma numbers rows from the bottom and uses
false for the input. Reindexing both ways identifies the edge weights,
the root depths and the common level at every intersection.
-/

noncomputable section
namespace ER.TwoRoot

open Rect Program DiscreteOrder Variation Variation.Rectangle
open OneRoot.Valued (excess)

variable {N : ℕ} [NeZero N] {k E : Type} [Field k] [Field E] [Algebra k E]
  {a b d m n : ℕ} {c f : k} {z : Fin (Size N) → E}
  {O : ValuationSubring E} [IsDiscreteValuationRing O]

def variation (O : ValuationSubring E) [IsDiscreteValuationRing O] (b d : ℕ)
    (z : Fin (Size N) → E) : ℤ :=
  ∑ i : Fin (N^2), (|w O (ratio b d ((program N).pairAt z i true))| +
                    |w O (ratio b d ((program N).pairAt z i false))|)

def depthSum (O : ValuationSubring E) [IsDiscreteValuationRing O] (b d : ℕ)
    (c f : k) (z : Fin (Size N) → E) : ℤ :=
  ∑ i : Fin (N^2),
    (depth O b d (algebraMap k E c) (algebraMap k E f) ((program N).pairAt z i true) +
     depth O b d (algebraMap k E c) (algebraMap k E f) ((program N).pairAt z i false))

namespace Grid

abbrev Position (N : ℕ) := Variation.Slot (Variation.Rectangle.Gate N N)

def index (N : ℕ) [NeZero N] : Position N ≃ Fin (N^2) × Bool :=
  (((Fin.revPerm.prodCongr (Equiv.refl _)).trans (timeEquiv N)).prodCongr Equiv.boolNot)

def pair (z : Fin (Size N) → E) (i : Position N) : Fin 2 → E :=
  (program N).pairAt z (index N i).1 (index N i).2

omit [Field E] in
theorem pair_in_eq (i j : Fin N) :
    pair z ((i,j),false) = (program N).pairAt z (time i.rev j) true := rfl

omit [Field E] in
theorem pair_out_eq (i j : Fin N) :
    pair z ((i,j),true) = (program N).pairAt z (time i.rev j) false := rfl

omit [Field E] in
theorem pair_surjective (z : Fin (Size N) → E) (i : Fin (N^2)) (t : Bool) :
    ∃ j : Position N, pair z j = (program N).pairAt z i t := by
  refine ⟨(index N).symm (i,t), ?_⟩
  rw [pair, Equiv.apply_symm_apply]

omit [Field E] in
theorem sum_pair (z : Fin (Size N) → E) (g : (Fin 2 → E) → ℤ) :
    ∑ i : Position N, g (pair z i) =
      ∑ i : Fin (N^2), (g ((program N).pairAt z i true) + g ((program N).pairAt z i false)) := by
  let F := fun p : Fin (N^2) × Bool => g ((program N).pairAt z p.1 p.2)
  change ∑ i, F (index N i) = _
  rw [(index N).sum_comp F, Fintype.sum_prod_type]
  simp only [F, Fintype.sum_bool]

omit [NeZero N] in
private theorem pin_zero (ho : OverPins k z O) {x : E} (hx : x ∈ boundaryField k z) :
    w O x = 0 := w_eq_zero_of_mem O (ho _ hx) (ho _ (inv_mem hx))

def edges {H : MvPolynomial (Fin 2) k} (hc : (program N).CutCompatible H z)
    (ho : OverPins k z O) : Edges N N where
  x i j := w O (X z i.rev j)
  y i j := w O (Y z i.rev j)
  left i := pin_zero ho (x_left_mem z _)
  right i := pin_zero ho (x_right_mem hc _)
  bottom j := by rw [Fin.rev_zero]; exact pin_zero ho (y_bottom_mem hc _)
  top j := by rw [Fin.rev_last]; exact pin_zero ho (y_top_mem z _)

omit [NeZero N] in
private theorem excess_nonneg (ho : OverPins k z O) (c : k) (u : E) :
    0 ≤ excess (normalized O) (algebraMap k E c) u := by
  change 0 ≤ max (w O u) 0 - w O (u - algebraMap k E c)
  apply sub_nonneg.mpr
  by_cases he : u - algebraMap k E c = 0
  · rw [he, w_zero]; exact le_max_right _ _
  have hs := w_sub_le O he
  rw [pin_zero ho (IntermediateField.algebraMap_mem _ _)] at hs
  exact hs

def weights (h : Data a b d m n c f) (ho : OverPins k z O) : Weights (Variation.Rectangle.Gate N N) where
  a := 0
  b := (a:ℤ) + (m + (n:ℤ)) * d
  r := 1
  s := (b:ℤ) - d
  m₁ := m
  m₂ := n
  hr := one_ne_zero
  hs := sub_ne_zero.mpr (by exact_mod_cast h.hbd)
  hm₁ := by exact_mod_cast h.hm
  hm₂ := by exact_mod_cast h.hn
  u i := w O (pair z i 0)
  v i := w O (pair z i 1)
  δ₁ i := excess (normalized O) (algebraMap k E c) (ratio b d (pair z i))
  δ₂ i := excess (normalized O) (algebraMap k E f) (ratio b d (pair z i))
  hδ₁ i := excess_nonneg ho _ _
  hδ₂ i := excess_nonneg ho _ _

variable (h : Data a b d m n c f)
  (hc : (program N).CutCompatible (initial a b d m n c f) z)
  (hp : AlgebraicIndependent k ((program N).cutProjection z))
  (ho : OverPins k z O)
  (hH : (initial a b d m n c f).degreeOf 1 ≠ 0)

theorem realizes : Realizes (edges hc ho) (weights h ho) where
  L i j := by simp only [weights, edges, pair_in_eq, pair_in hc]; rfl
  T i j := by simp only [weights, edges, pair_in_eq, pair_in hc, Fin.rev_succ]; rfl
  R i j := by simp only [weights, edges, pair_out_eq, pair_out hc]; rfl
  B i j := by simp only [weights, edges, pair_out_eq, pair_out hc, Fin.rev_castSucc]; rfl

def route : (weights h ho).Routing := routing (realizes h hc ho)

include hc hp hH in
theorem pair_independent (i : Position N) : AlgebraicIndependent k (pair z i) :=
  (program N).pairAt_independent hH hc hp _ _

include hc hp hH in
theorem weights_t (i : Position N) :
    (weights h ho).t i = w O (ratio b d (pair z i)) := by
  rw [w_ratio O b d (pair_independent hc hp hH i)]
  simp only [Weights.t, weights, one_mul]

include hc hp hH in
theorem weights_D : (weights h ho).D = variation O b d z := by
  simp only [Weights.D, weights_t h hc hp ho hH]
  exact sum_pair z (fun x => |w O (ratio b d x)|)

theorem weights_depth : (∑ i, (weights h ho).depth i) = depthSum O b d c f z :=
  sum_pair z (depth O b d (algebraMap k E c) (algebraMap k E f))

omit [NeZero N] in
private theorem level (h : Data a b d m n c f)
    (O : ValuationSubring E) [IsDiscreteValuationRing O] {x : Fin 2 → E}
    (hi : AlgebraicIndependent k x) :
    w O (MvPolynomial.aeval x (initial a b d m n c f)) =
      (a:ℤ) * w O (x 1) +
      m * (w O (ratio b d x - algebraMap k E c) + d * w O (x 1)) +
      n * (w O (ratio b d x - algebraMap k E f) + d * w O (x 1)) := by
  obtain ⟨hc,hf⟩ := h.diff_ne_zero hi
  have hd := pow_ne_zero d (hi.ne_zero 1)
  simp only [initial, map_mul, map_sub, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
  rw [factor_eq b d _ (hi.ne_zero 1), factor_eq b d _ (hi.ne_zero 1),
    w_mul O (mul_ne_zero (pow_ne_zero _ (hi.ne_zero 1))
      (pow_ne_zero _ (mul_ne_zero hc hd))) (pow_ne_zero _ (mul_ne_zero hf hd)),
    w_mul O (pow_ne_zero _ (hi.ne_zero 1)) (pow_ne_zero _ (mul_ne_zero hc hd)),
    w_pow, w_pow, w_pow, w_mul O hc hd, w_mul O hf hd, w_pow]

include hc hp hH in
theorem weights_pole (i : Position N) :
    (weights h ho).pole i = w O (MvPolynomial.aeval (pair z i) (initial a b d m n c f)) := by
  rw [level h O (pair_independent hc hp hH i), Weights.pole, Weights.M,
    weights_t h hc hp ho hH]
  simp only [weights, excess]
  unfold OneRoot.Valued.pole w
  ring

include hc hp hH in
theorem compatible : (weights h ho).Compatible := by
  rintro ⟨i,j⟩
  rw [weights_pole h hc hp ho hH, weights_pole h hc hp ho hH,
    pair_in_eq, pair_out_eq, pair_in hc, pair_out hc, equation hc]

end Grid
end ER.TwoRoot
