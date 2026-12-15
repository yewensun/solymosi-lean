import Mathlib

/-!
# Specialization of a field of Laurent series at zero

Pull back the X-adic valuation by an embedding into Laurent series.
Each element integral at this place has a unique power series expansion.
The constant coefficient gives a local ring homomorphism. If the residues
of given lifts generate the coefficient field, this map is surjective.
-/

noncomputable section
namespace ER.SeriesPlace

open scoped WithZero
open HahnSeries (ofPowerSeries ofPowerSeries_injective)

variable {k S K : Type*} [Field k] [Field S] [Field K] [Algebra k S] [Algebra k K]
variable {ι : Type*}

section Construction

variable (j : K →ₐ[k] LaurentSeries S)

/-- The restriction of the X-adic valuation ring. -/
def ring : ValuationSubring K :=
  ((Valued.v : Valuation (LaurentSeries S) ℤᵐ⁰).comap j.toRingHom).valuationSubring

theorem mem_ring (a : K) :
    a ∈ ring j ↔ ∃ p : PowerSeries S, (p : LaurentSeries S) = j a :=
  LaurentSeries.val_le_one_iff_eq_coe S (j a)

private def expand (a : ring j) : PowerSeries S :=
  ((mem_ring j a).mp a.property).choose

private theorem coe_expand (a : ring j) : ofPowerSeries ℤ S (expand j a) = j (a : K) :=
  ((mem_ring j a).mp a.property).choose_spec

/-- Power series expansion of an integral element of the subfield. -/
def expansion : ring j →+* PowerSeries S where
  toFun := expand j
  map_one' := ofPowerSeries_injective (Γ := ℤ) (by rw [coe_expand,map_one]; exact map_one j)
  map_zero' := ofPowerSeries_injective (Γ := ℤ) (by rw [coe_expand,map_zero]; exact map_zero j)
  map_add' a b := ofPowerSeries_injective (Γ := ℤ)
    (by rw [coe_expand,map_add,coe_expand,coe_expand]; exact map_add j _ _)
  map_mul' a b := ofPowerSeries_injective (Γ := ℤ)
    (by rw [coe_expand,map_mul,coe_expand,coe_expand]; exact map_mul j _ _)

theorem coe_expansion (a : ring j) :
    ofPowerSeries ℤ S (expansion j a) = j (a : K) := coe_expand j a

/-- Reduction modulo the parameter, on the restricted valuation ring. -/
def specialize : ring j →+* S := PowerSeries.constantCoeff.comp (expansion j)

theorem specialize_of_eq {a : K} {p : PowerSeries S} (ha : j a = (p : LaurentSeries S)) :
    ∃ h, specialize j ⟨a,h⟩ = PowerSeries.constantCoeff p := by
  have hm := (mem_ring j a).mpr ⟨p,ha.symm⟩
  refine ⟨hm,congrArg PowerSeries.constantCoeff ?_⟩
  exact ofPowerSeries_injective (Γ := ℤ) ((coe_expansion j ⟨a,hm⟩).trans ha)

theorem specialize_constant (c : k) :
    ∃ h, specialize j ⟨algebraMap k K c,h⟩ = algebraMap k S c := by
  have he : j (algebraMap k K c) =
      ((PowerSeries.C (algebraMap k S c) : PowerSeries S) : LaurentSeries S) := by
    rw [j.commutes,HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply]
  simpa only [PowerSeries.constantCoeff_C] using specialize_of_eq j he

instance specialize_local : IsLocalHom (specialize j) where
  map_nonunit a ha := by
    have hu : IsUnit (expansion j a) := PowerSeries.isUnit_iff_constantCoeff.mpr ha
    obtain ⟨p,hp⟩ := hu.exists_right_inv
    have he := congrArg (ofPowerSeries ℤ S) hp
    rw [map_mul,coe_expansion,map_one] at he
    have hn : (a : K) ≠ 0 := by
      intro h
      simp [h] at he
    have hi : (a : K)⁻¹ ∈ ring j := by
      apply (mem_ring j _).mpr
      refine ⟨p,?_⟩
      rw [map_inv₀]
      exact eq_inv_of_mul_eq_one_right he
    exact IsUnit.of_mul_eq_one (⟨(a : K)⁻¹,hi⟩ : ring j) (Subtype.ext (mul_inv_cancel₀ hn))

/-- If the formal parameter belongs to the subfield, it is a nonzero
element of the maximal ideal and its inverse is a pole. -/
theorem specialize_parameter {t : K}
    (ht : j t = ((PowerSeries.X : PowerSeries S) : LaurentSeries S)) :
    t ≠ 0 ∧ (∃ h, specialize j ⟨t,h⟩ = 0) ∧ t⁻¹ ∉ ring j := by
  have hn : t ≠ 0 := by
    intro h
    apply PowerSeries.X_ne_zero (R := S)
    apply ofPowerSeries_injective (Γ := ℤ)
    rw [← ht,h,map_zero,map_zero]
  obtain ⟨hm,he⟩ := specialize_of_eq j ht
  rw [PowerSeries.constantCoeff_X] at he
  refine ⟨hn,⟨hm,he⟩,?_⟩
  intro hi
  have hu : IsUnit (⟨t,hm⟩ : ring j) :=
    IsUnit.of_mul_eq_one (⟨t⁻¹,hi⟩ : ring j) (Subtype.ext (mul_inv_cancel₀ hn))
  exact (hu.map (specialize j)).ne_zero he

end Construction

/-- The image of a local ring homomorphism to a field is closed under
inversion. Generation as a field is enough for surjectivity. -/
theorem surjective_of_generators {R : Type*} [CommRing R] (φ : R →+* S) [IsLocalHom φ]
    (ξ : ι → S) (gen : IntermediateField.adjoin k (Set.range ξ) = ⊤)
    (hk : ∀ c : k, ∃ a, φ a = algebraMap k S c) (hξ : ∀ i, ∃ a, φ a = ξ i) :
    Function.Surjective φ := by
  intro b
  have hb : b ∈ IntermediateField.adjoin k (Set.range ξ) := by rw [gen]; exact IntermediateField.mem_top
  induction hb using IntermediateField.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact hξ i
  | algebraMap c => exact hk c
  | add a b _ _ ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x+y,map_add φ _ _⟩
  | inv a _ ha =>
    obtain ⟨x,rfl⟩ := ha
    by_cases hn : φ x = 0
    · exact ⟨0,by rw [hn,inv_zero,map_zero]⟩
    obtain ⟨y,hy⟩ := (isUnit_of_map_unit φ x (isUnit_iff_ne_zero.mpr hn)).exists_right_inv
    exact ⟨y,eq_inv_of_mul_eq_one_right (by rw [← map_mul,hy,map_one])⟩
  | mul a b _ _ ha hb =>
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    exact ⟨x*y,map_mul φ _ _⟩

/-- Restrict the X-adic place to any embedded field containing the
chosen lifts and the parameter. -/
theorem exists_place (j : K →ₐ[k] LaurentSeries S)
    (v : ι → PowerSeries S) (ξ : ι → S) (y : ι → K) (t : K)
    (hv : ∀ i, j (y i) = (v i : LaurentSeries S))
    (hξ : ∀ i, PowerSeries.constantCoeff (v i) = ξ i)
    (gen : IntermediateField.adjoin k (Set.range ξ) = ⊤)
    (ht : j t = ((PowerSeries.X : PowerSeries S) : LaurentSeries S)) :
    ∃ (O : ValuationSubring K) (φ : O →+* S), Function.Surjective φ ∧ IsLocalHom φ ∧
      (∀ c : k, ∃ h, φ ⟨algebraMap k K c,h⟩ = algebraMap k S c) ∧
      (∀ i, ∃ h, φ ⟨y i,h⟩ = ξ i) ∧ t ≠ 0 ∧ (∃ h, φ ⟨t,h⟩ = 0) ∧ t⁻¹ ∉ O := by
  have hy (i : ι) : ∃ h, specialize j ⟨y i,h⟩ = ξ i := by
    rw [← hξ i]
    exact specialize_of_eq j (hv i)
  refine ⟨ring j,specialize j,?_,inferInstance,specialize_constant j,hy,specialize_parameter j ht⟩
  apply surjective_of_generators (specialize j) ξ gen
  · intro c
    obtain ⟨h,he⟩ := specialize_constant j c
    exact ⟨⟨_,h⟩,he⟩
  · intro i
    obtain ⟨h,he⟩ := hy i
    exact ⟨⟨_,h⟩,he⟩

section Generated

variable (k : Type*) [Field k] [Algebra k S] (v : ι → PowerSeries S)

/-- The field over k generated by X and the prescribed power series. -/
def generated : IntermediateField k (LaurentSeries S) :=
  IntermediateField.adjoin k (insert ((PowerSeries.X : PowerSeries S) : LaurentSeries S)
    (Set.range (fun i => (v i : LaurentSeries S))))

def coordinate (i : ι) : generated k v :=
  ⟨(v i : LaurentSeries S),IntermediateField.subset_adjoin k _
    (Set.mem_insert_of_mem _ (Set.mem_range_self i))⟩

def parameter : generated k v :=
  ⟨((PowerSeries.X : PowerSeries S) : LaurentSeries S),IntermediateField.subset_adjoin k _
    (Set.mem_insert _ _)⟩

theorem exists_generated_place
    (gen : IntermediateField.adjoin k (Set.range (fun i => PowerSeries.constantCoeff (v i))) = ⊤) :
    ∃ (O : ValuationSubring (generated k v)) (φ : O →+* S),
      Function.Surjective φ ∧ IsLocalHom φ ∧
      (∀ c : k, ∃ h, φ ⟨algebraMap k (generated k v) c,h⟩ = algebraMap k S c) ∧
      (∀ i, ∃ h, φ ⟨coordinate k v i,h⟩ = PowerSeries.constantCoeff (v i)) ∧
      parameter k v ≠ 0 ∧ (∃ h, φ ⟨parameter k v,h⟩ = 0) ∧ (parameter k v)⁻¹ ∉ O :=
  exists_place (generated k v).val v _ (coordinate k v) (parameter k v)
    (fun _ => rfl) (fun _ => rfl) gen rfl

end Generated

end ER.SeriesPlace
