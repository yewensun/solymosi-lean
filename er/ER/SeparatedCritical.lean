import ER.SeparatedKernel
import ER.SeparatedRoot
import ER.SeparatedValue

/-!
# Generic critical points of rows

Here K is the constant field. At any x transcendental over K, every point
of an irreducible mixed curve P=0 is generic on that curve. If P divides
the row derivative but not the parameter derivative, the point and the
critical value both move. This implication includes arbitrary ramification.
The mixed-factor criterion guarantees such a direction for every nonspecial F.
-/

namespace ER.Separated

open MvPolynomial (pderiv)
open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {F P : Biv K} {x y : L}

/-- An irreducible critical curve projecting dominantly to both coordinates
and not contained in the critical locus for the opposite derivative. -/
def MovingFactor (F : Biv K) : Prop :=
  ∃ P : Biv K, Irreducible P ∧ Mixed P ∧ P ∣ pderiv 1 F ∧ ¬ P ∣ pderiv 0 F

/-- Both the critical point and its critical value vary with x. -/
def MovingCritical (F : Biv K) (x y : L) : Prop :=
  Transcendental K y ∧ MvPolynomial.aeval ![x,y] (pderiv 1 F) = 0 ∧
    MvPolynomial.aeval ![x,y] (pderiv 0 F) ≠ 0 ∧
    Transcendental K (MvPolynomial.aeval ![x,y] F)

theorem flip_irreducible (hp : Irreducible P) : Irreducible (flip P) :=
  (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv K (Equiv.swap (0 : Fin 2) 1))).mpr hp

theorem Mixed.flip_mixed (hm : Mixed P) : Mixed (flip P) := by
  rw [Mixed, flip_Xderiv, flip_Yderiv]
  exact ⟨fun h => hm.2 (flip_injective (h.trans (map_zero flip).symm)),
    fun h => hm.1 (flip_injective (h.trans (map_zero flip).symm))⟩

theorem aeval_flip_ext (P : Biv K) (x y : L) :
    MvPolynomial.aeval ![x,y] (flip P) = MvPolynomial.aeval ![y,x] P := by
  rw [flip, MvPolynomial.aeval_rename]
  have he : ![x,y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y,x] := by
    funext i
    fin_cases i <;> simp
  rw [he]

variable [CharZero K]

theorem moving_or_flip (hn : ¬ SpecialOver F) : MovingFactor F ∨ MovingFactor (flip F) := by
  obtain ⟨P,hp,hm,h⟩ := mixed_critical hn
  rcases h with ⟨hd,he⟩ | h
  · right
    refine ⟨flip P, flip_irreducible hp, hm.flip_mixed, ?_, ?_⟩
    · rw [flip_Yderiv]
      exact map_dvd flip hd
    · rw [flip_Xderiv]
      intro hh
      exact he (by simpa only [flip_flip] using map_dvd flip hh)
  · exact Or.inl ⟨P,hp,hm,h⟩

theorem generic_point (hx : Transcendental K x) (hp : Irreducible P)
    (hz : MvPolynomial.aeval ![x,y] P = 0) :
    ∀ Q : Biv K, MvPolynomial.aeval ![x,y] Q = 0 ↔ P ∣ Q :=
  kernel_of_irreducible (MvPolynomial.aeval ![x,y]) (fun _ h d => zeroPureY hx h d) hp hz

theorem moving_of_factor (hx : Transcendental K x) (hp : Irreducible P)
    (hm : Mixed P) (hd : P ∣ pderiv 1 F) (he : ¬ P ∣ pderiv 0 F)
    (hz : MvPolynomial.aeval ![x,y] P = 0) : MovingCritical F x y := by
  have hg := generic_point hx hp hz
  exact ⟨y_transcendental hm (fun Q => (hg Q).mp), (hg _).mpr hd,
    fun hh => he ((hg _).mp hh), value_transcendental hm hg hd he⟩

theorem MovingFactor.exists_critical [IsAlgClosed L] (h : MovingFactor F)
    (hx : Transcendental K x) : ∃ y : L, MovingCritical F x y := by
  obtain ⟨P,hp,hm,hd,he⟩ := h
  obtain ⟨y,hz⟩ := exists_y hm hx
  exact ⟨y,moving_of_factor hx hp hm hd he hz⟩

/-- For a nonspecial F one of the two directions works uniformly at
every transcendental parameter. -/
theorem generic_critical [IsAlgClosed L] (hn : ¬ SpecialOver F) :
    (∀ x : L, Transcendental K x → ∃ y : L, MovingCritical F x y) ∨
    (∀ x : L, Transcendental K x → ∃ y : L, MovingCritical (flip F) x y) :=
  (moving_or_flip hn).imp (fun h _ => h.exists_critical) (fun h _ => h.exists_critical)

/-- With moving curves in both directions, form a whole sequence of
alternating centers, retaining genericity at each step. -/
theorem alternating_centers [IsAlgClosed L] (h : MovingFactor F)
    (h' : MovingFactor (flip F)) (hx : Transcendental K x) :
    ∃ c : ℕ → L, c 0 = x ∧ (∀ i, Transcendental K (c i)) ∧
      ∀ i, MovingCritical (if i % 2 = 0 then F else flip F) (c i) (c (i+1)) := by
  let T := {z : L // Transcendental K z}
  have step (i : ℕ) (z : T) :
      ∃ w : T, MovingCritical (if i % 2 = 0 then F else flip F) z.val w.val := by
    have hi : MovingFactor (if i % 2 = 0 then F else flip F) := by split <;> assumption
    obtain ⟨w,hw⟩ := hi.exists_critical z.property
    exact ⟨⟨w,hw.1⟩,hw⟩
  let c : ℕ → T := Nat.rec ⟨x,hx⟩ (fun i z => (step i z).choose)
  exact ⟨fun i => (c i).val,rfl,fun i => (c i).property,fun i => (step i (c i)).choose_spec⟩

end ER.Separated
