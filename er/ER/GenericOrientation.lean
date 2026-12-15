import ER.GenericPolynomial
import ER.Moving

/-!
# A common polynomial for all generic ultrafilters

A tuple of coefficients in any infinite field can be used as a model
provided its image in the ultrapower is the given parameter tuple. A single
model then works for every such embedding, in either orientation.
-/

namespace ER

open Filter

variable {K L : Type} [Field K] [Field L]

theorem SpecialOver.map [Infinite K] [Infinite L] {H : MvPolynomial (Fin 2) K}
    (h : SpecialOver H) (f : K →+* L) : SpecialOver (MvPolynomial.map f H) := by
  obtain ⟨b, P, U, V, rfl⟩ := (specialOver_iff_form _).mp h
  exact (specialOver_iff_form _).mpr ⟨b, _, _, _, map_specialForm f b P U V⟩

theorem IndecompOver.of_map {H : MvPolynomial (Fin 2) K} {f : K →+* L}
    (h : IndecompOver (MvPolynomial.map f H)) : IndecompOver H := by
  rintro ⟨G, P, hp, rfl⟩
  refine h ⟨MvPolynomial.map f G, P.map f, by rwa [Polynomial.natDegree_map], ?_⟩
  apply Polynomial.map_aeval_eq_aeval_map
  ext x
  simp

noncomputable def flipOver (H : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) H

@[simp] theorem flipOver_flipOver (H : MvPolynomial (Fin 2) K) :
    flipOver (flipOver H) = H := by
  have he : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id :=
    funext (Equiv.swap_apply_self _ _)
  unfold flipOver
  rw [MvPolynomial.rename_rename, he, MvPolynomial.rename_id]
  rfl

@[simp] theorem flipOver_totalDegree (H : MvPolynomial (Fin 2) K) :
    (flipOver H).totalDegree = H.totalDegree :=
  MvPolynomial.totalDegree_renameEquiv (Equiv.swap (0 : Fin 2) 1) H

theorem map_flipOver (f : K →+* L) (H : MvPolynomial (Fin 2) K) :
    MvPolynomial.map f (flipOver H) = flipOver (MvPolynomial.map f H) :=
  MvPolynomial.map_rename f _ H

theorem eval_flipOver (H : MvPolynomial (Fin 2) K) (x y : K) :
    MvPolynomial.eval ![x,y] (flipOver H) = MvPolynomial.eval ![y,x] H := by
  have h : ![x,y] ∘ (Equiv.swap (0 : Fin 2) 1) = ![y,x] := by
    funext i
    fin_cases i <;> simp
  rw [flipOver, MvPolynomial.eval_rename, h]

theorem SpecialOver.flip {H : MvPolynomial (Fin 2) K} (h : SpecialOver H) :
    SpecialOver (flipOver H) := by
  rcases h with ⟨P, U, V, hp⟩ | ⟨P, U, V, hp⟩
  · exact Or.inl ⟨P, V, U, fun x y => by rw [eval_flipOver, hp, add_comm]⟩
  · exact Or.inr ⟨P, V, U, fun x y => by rw [eval_flipOver, hp, mul_comm]⟩

theorem IndecompOver.flip {H : MvPolynomial (Fin 2) K} (h : IndecompOver H) :
    IndecompOver (flipOver H) := by
  rintro ⟨G, P, hp, he⟩
  refine h ⟨flipOver G, P, hp, ?_⟩
  have he' := congrArg flipOver he
  rw [flipOver_flipOver] at he'
  exact he'.trans (Polynomial.aeval_algHom_apply
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)) G P).symm

theorem complexify_swap (H : Poly) : complexify (swapPoly H) = flipOver (complexify H) :=
  map_flipOver Complex.ofRealHom H

namespace JointlyGeneric

variable {σ : Type} {d : ℕ} {G : ℕ → Poly}

theorem ultraPoly_real (U : Ultrafilter (Index σ))
    (hf : ∀ i, (G i).totalDegree ≤ d ∧ ¬ Special (G i) ∧ Indecomp (G i)) :
    (ultraPoly d (complexify ∘ G) U).totalDegree ≤ d ∧
      ¬ SpecialOver (ultraPoly d (complexify ∘ G) U) ∧
        IndecompOver (ultraPoly d (complexify ∘ G) U) := by
  apply ultraPoly_generic
  intro i
  exact ⟨by simpa [totalDegree_complexify] using (hf i).1,
    nonspecial_complexify (hf i).2.1, (hf i).2.2.complexify⟩

private theorem swap_preimage (m : Fin 2 →₀ ℕ) :
    ∃ n, Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) n = m := by
  have he : (Equiv.swap (0 : Fin 2) 1) ∘ (Equiv.swap (0 : Fin 2) 1) = id :=
    funext (Equiv.swap_apply_self _ _)
  refine ⟨Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m, ?_⟩
  rw [← Finsupp.mapDomain_comp, he, Finsupp.mapDomain_id]

theorem ultraPoly_flip (U : Ultrafilter (Index σ))
    (hd : ∀ i, (complexify (G i)).totalDegree ≤ d) :
    ultraPoly d (complexify ∘ swapPoly ∘ G) U = flipOver (ultraPoly d (complexify ∘ G) U) := by
  have hd' : ∀ i, ((complexify ∘ swapPoly ∘ G) i).totalDegree ≤ d := by
    intro i
    simpa [complexify_swap] using hd i
  apply MvPolynomial.ext
  intro m
  obtain ⟨n, rfl⟩ := swap_preimage m
  rw [ultraPoly_coeff U hd', flipOver,
    MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective,
    ultraPoly_coeff U (F := complexify ∘ G) hd]
  simp only [Function.comp_apply, complexify_swap, flipOver,
    MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective]

theorem ultraPoly_flip_coeff_mem (U : Ultrafilter (Index σ))
    (hd : ∀ i, (complexify (G i)).totalDegree ≤ d) (m : Fin 2 →₀ ℕ) :
    (ultraPoly d (complexify ∘ swapPoly ∘ G) U).coeff m ∈
      coefficientField (coefficients d ∘ G) U := by
  obtain ⟨n, rfl⟩ := swap_preimage m
  rw [ultraPoly_flip U hd, flipOver,
    MvPolynomial.coeff_rename_mapDomain _ (Equiv.swap (0 : Fin 2) 1).injective]
  exact ultraPoly_coeff_mem U hd _

private noncomputable def indexMonomial (a : Exponents d) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (a j).val

private theorem injective_indexMonomial : Function.Injective (indexMonomial (d := d)) := by
  intro x y h
  have hh := Finsupp.equivFunOnFinite.symm.injective h
  exact funext fun j => Fin.ext (congrFun hh j)

/-- This polynomial has no dependence on the chosen ultrafilter. -/
noncomputable def modelPoly (k : Exponents d → K) (t : Bool) : MvPolynomial (Fin 2) K :=
  let H := ∑ a : Exponents d, MvPolynomial.monomial (indexMonomial a) (k a)
  if t then flipOver H else H

theorem modelPoly_flip (k : Exponents d → K) :
    modelPoly k true = flipOver (modelPoly k false) := rfl

private theorem map_modelPoly_false (U : Ultrafilter (Index σ)) (f : K →+* Ultra U)
    {k : Exponents d → K} (hk : ∀ a, f (k a) = params (coefficients d ∘ G) U a) :
    MvPolynomial.map f (modelPoly k false) = ultraPoly d (complexify ∘ G) U := by
  change MvPolynomial.map f (∑ a : Exponents d,
      MvPolynomial.monomial (indexMonomial a) (k a)) =
    MvPolynomial.map (germHom U) (∑ m ∈ (Finset.univ : Finset (Exponents d)).image indexMonomial,
      MvPolynomial.monomial m (fun t : Index σ => (complexify (G t.1)).coeff m))
  rw [Finset.sum_image injective_indexMonomial.injOn, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [MvPolynomial.map_monomial, MvPolynomial.map_monomial, hk]
  simp only [complexify, MvPolynomial.coeff_map]
  rfl

theorem map_modelPoly (U : Ultrafilter (Index σ)) (t : Bool) (f : K →+* Ultra U)
    {k : Exponents d → K} (hk : ∀ a, f (k a) = params (coefficients d ∘ G) U a)
    (hd : ∀ i, (complexify (G i)).totalDegree ≤ d) :
    MvPolynomial.map f (modelPoly k t) = ultraPoly d (complexify ∘ orientation t ∘ G) U := by
  cases t
  · exact map_modelPoly_false U f hk
  · rw [modelPoly_flip, map_flipOver, map_modelPoly_false U f hk]
    exact (ultraPoly_flip U hd).symm

theorem modelPoly_generic [Infinite K] (U : Ultrafilter (Index σ)) (t : Bool)
    (f : K →+* Ultra U) {k : Exponents d → K}
    (hk : ∀ a, f (k a) = params (coefficients d ∘ G) U a)
    (hf : ∀ i, (complexify (G i)).totalDegree ≤ d ∧
      ¬ ComplexSpecial (complexify (G i)) ∧ ComplexIndecomp (complexify (G i))) :
    (modelPoly k t).totalDegree ≤ d ∧ ¬ SpecialOver (modelPoly k t) ∧
      IndecompOver (modelPoly k t) := by
  have hh := ultraPoly_generic (F := complexify ∘ G) U hf
  rw [← map_modelPoly_false U f hk] at hh
  have hd : (modelPoly k false).totalDegree ≤ d := by
    have h := hh.1
    unfold MvPolynomial.totalDegree at h
    rw [MvPolynomial.support_map_of_injective _ f.injective] at h
    exact h
  have hn : ¬ SpecialOver (modelPoly k false) := fun hs => hh.2.1 (hs.map f)
  have hi : IndecompOver (modelPoly k false) := hh.2.2.of_map
  cases t
  · exact ⟨hd, hn, hi⟩
  · rw [modelPoly_flip, flipOver_totalDegree]
    exact ⟨hd, fun hs => hn (by simpa only [flipOver_flipOver] using hs.flip), hi.flip⟩

end JointlyGeneric
end ER
