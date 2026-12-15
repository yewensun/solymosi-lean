import ER.GeometricModel
import ER.LimitHistory

/-!
Transfer a family of row collision curves to a generic point over the field
of germs. The two row indices are algebraically independent over the fixed
coefficient field, so the row collision equation is eventually nonzero.
-/

namespace ER

open Filter MvPolynomial JointlyGeneric

variable {d : ℕ} {G : ℕ → Poly} {U : Ultrafilter (Index (Fin 2))}
variable {x y : Index (Fin 2) → ℤ}

private theorem eval_row_germ (U : Ultrafilter (Index (Fin 2)))
    (hd : ∀ n, (complexify (G n)).totalDegree ≤ d)
    (j : Fin 2) (w : Index (Fin 2) → ℂ) :
    eval ![point U j, germHom U w] (ultraPoly d (complexify ∘ G) U) =
      germHom U (fun i => aeval ![i.2 j, w i] (G i.1)) := by
  have he := ultraPoly_eval U (F := complexify ∘ G) hd (fun i => i.2 j) w
  simp only [Function.comp_apply, complexify, eval_map] at he
  exact he

private theorem row_germ_collision (hd : ∀ n, (complexify (G n)).totalDegree ≤ d)
    (hxy : ∀ᶠ i in (U : Filter (Index (Fin 2))), ![(x i : ℂ), (y i : ℂ)] = i.2)
    (w : Index (Fin 2) → Fin 2 → ℂ)
    (hw : ∀ᶠ i in (U : Filter (Index (Fin 2))),
      w i ∈ rowCollisionSet (G i.1) (x i) (y i)) :
    eval ![point U 0, germHom U (fun i => w i 0)] (ultraPoly d (complexify ∘ G) U) =
    eval ![point U 1, germHom U (fun i => w i 1)] (ultraPoly d (complexify ∘ G) U) := by
  rw [eval_row_germ U hd, eval_row_germ U hd]
  apply Germ.coe_eq.mpr
  filter_upwards [hxy, hw] with i hi hmem
  have h₀ : i.2 0 = (x i : ℂ) := (congrFun hi 0).symm
  have h₁ : i.2 1 = (y i : ℂ) := (congrFun hi 1).symm
  simp only [h₀, h₁]
  exact hmem

private theorem row_substitution {K L : Type} [Field K] [Field L] [Algebra K L]
    (H : MvPolynomial (Fin 2) K) (u : K) (j : Fin 2) (z : Fin 2 → L) :
    aeval z (bind₁ ![C u, X j] H) = aeval ![algebraMap K L u, z j] H := by
  have he : (fun i => aeval z (![C u, X j] i)) = ![algebraMap K L u, z j] := by
    funext i
    fin_cases i
    · exact aeval_C _ _
    · exact aeval_X _ _
  rw [aeval_bind₁, he]

variable {k : Type} [Field k] [Algebra k (Ultra U)] {H : MvPolynomial (Fin 2) k}

/-- If the equation vanished identically, substitution of the second row
index for both column variables would give `H(X,Y) = H(Y,Y)`. -/
theorem eventually_row_ne_zero (hd : ∀ n, (complexify (G n)).totalDegree ≤ d)
    (hmap : H.map (algebraMap k (Ultra U)) = ultraPoly d (complexify ∘ G) U)
    (hn : ¬ SpecialOver H) (hind : AlgebraicIndependent k (point U))
    (hxy : ∀ᶠ i in (U : Filter (Index (Fin 2))), ![(x i : ℂ), (y i : ℂ)] = i.2) :
    ∀ᶠ i in (U : Filter (Index (Fin 2))), rowCollisionEquation (G i.1) (x i) (y i) ≠ 0 := by
  apply Ultrafilter.eventually_not.mpr
  intro heq
  let w (i : Index (Fin 2)) : Fin 2 → ℂ := fun _ => i.2 1
  have hw : ∀ᶠ i in (U : Filter (Index (Fin 2))),
      w i ∈ rowCollisionSet (G i.1) (x i) (y i) := by
    filter_upwards [heq] with i hi
    rw [rowCollisionSet_eq, hi]
    exact map_zero _
  have he := row_germ_collision hd hxy w hw
  rw [← hmap, ← aeval_eq_eval, ← aeval_eq_eval, aeval_map_algebraMap,
    aeval_map_algebraMap] at he
  let f : Fin 2 → Fin 2 := fun _ => 1
  have hrename : H = rename f H := by
    apply algebraicIndependent_iff_injective_aeval.mp hind
    rw [aeval_rename]
    have hu : ![point U 0, point U 1] = point U := by funext i; fin_cases i <;> rfl
    have hv : ![point U 1, point U 1] = point U ∘ f := by funext i; fin_cases i <;> rfl
    rw [← hu, show ![point U 0, point U 1] ∘ f = ![point U 1, point U 1] by rw [hu, hv]]
    exact he
  have hm := mem_vars_iff_degreeOf_ne_zero.mpr (not_special_degreeOf_ne_zero hn 0)
  rw [hrename] at hm
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (vars_rename f H hm)
  exact (show (1 : Fin 2) ≠ 0 by decide) hi

variable {E : Type} [Field E] [Algebra (Ultra U) E]
variable [Algebra k E] [IsScalarTower k (Ultra U) E]
variable {Z : Index (Fin 2) → Set (Fin 2 → ℂ)} {ξ : Fin 2 → E}

/-- Any limiting generic point of subsets of the row curves obeys the
row equality over the original model field. -/
theorem limit_row_equation (hξ : LimitGeneric U Z ξ)
    (hd : ∀ n, (complexify (G n)).totalDegree ≤ d)
    (hmap : H.map (algebraMap k (Ultra U)) = ultraPoly d (complexify ∘ G) U)
    (hxy : ∀ᶠ i in (U : Filter (Index (Fin 2))), ![(x i : ℂ), (y i : ℂ)] = i.2)
    (hZ : ∀ᶠ i in (U : Filter (Index (Fin 2))), Z i ⊆ rowCollisionSet (G i.1) (x i) (y i)) :
    aeval ![algebraMap (Ultra U) E (point U 0), ξ 0] H =
      aeval ![algebraMap (Ultra U) E (point U 1), ξ 1] H := by
  let R := ultraPoly d (complexify ∘ G) U
  let Q (j : Fin 2) := bind₁ ![C (point U j), X j] R
  have hev (j : Fin 2) :
      aeval ξ (Q j) = aeval ![algebraMap (Ultra U) E (point U j), ξ j] H := by
    unfold Q R
    rw [row_substitution, ← hmap, aeval_map_algebraMap]
  rw [← hev, ← hev]
  apply hξ.equation
  intro w hw
  dsimp only
  unfold Q R
  rw [← aeval_eq_eval, row_substitution, row_substitution]
  simp only [aeval_eq_eval]
  exact row_germ_collision hd hxy w ((hZ.and hw).mono fun _ h => h.1 h.2)

/-- Divisibility suffices for containment of each factor locus in the
full equation, even if the factor has repeated roots. -/
theorem limit_row_factor {P : Index (Fin 2) → CPoly}
    (hξ : LimitGeneric U (fun i => {z | eval z (P i) = 0}) ξ)
    (hd : ∀ n, (complexify (G n)).totalDegree ≤ d)
    (hmap : H.map (algebraMap k (Ultra U)) = ultraPoly d (complexify ∘ G) U)
    (hxy : ∀ᶠ i in (U : Filter (Index (Fin 2))), ![(x i : ℂ), (y i : ℂ)] = i.2)
    (hdiv : ∀ᶠ i in (U : Filter (Index (Fin 2))),
      P i ∣ rowCollisionEquation (G i.1) (x i) (y i)) :
    aeval ![algebraMap (Ultra U) E (point U 0), ξ 0] H =
      aeval ![algebraMap (Ultra U) E (point U 1), ξ 1] H := by
  refine limit_row_equation hξ hd hmap hxy ?_
  filter_upwards [hdiv] with i hi
  rw [rowCollisionSet_eq]
  intro z hz
  obtain ⟨Q, he⟩ := hi
  change eval z (rowCollisionEquation (G i.1) (x i) (y i)) = 0
  rw [he, map_mul, show eval z (P i) = 0 from hz, zero_mul]

end ER
