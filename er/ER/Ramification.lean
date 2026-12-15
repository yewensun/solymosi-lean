import Mathlib

/-!
# Ramification profiles in the row collision argument

The numerical input is the degree and the two Riemann–Hurwitz counts. A profile
lists the multiplicities above one fixed finite critical value, including all
simple roots. The collision defect is the ordered double sum over these lists.
-/

namespace ER.Ramification

/-- A positive partition of the degree with two distinct multiplicities. -/
structure Profile (d : ℕ) (p : List ℕ) : Prop where
  total : p.sum = d
  positive : ∀ a ∈ p, 0 < a
  distinct : ∃ a ∈ p, ∃ b ∈ p, a ≠ b

/-- Local contribution from a point of multiplicity a against one of multiplicity b. -/
def loss (a b : ℕ) : ℕ := a - Nat.gcd a b

/-- Ordered sum of the local ramification contributions on one fiber. -/
def delta (p : List ℕ) : ℕ :=
  (p.map (fun a => (p.map (loss a)).sum)).sum

/-- Cost of the two directions for a pair of distinct indices. -/
def pair (a b : ℕ) : ℕ := loss a b + loss b a

private def star (a : ℕ) (p : List ℕ) : ℕ := (p.map (pair a)).sum

variable {a b d r : ℕ} {p q : List ℕ}

theorem delta_perm (h : p.Perm q) : delta p = delta q := by
  have hf : (fun a => (p.map (loss a)).sum) = fun a => (q.map (loss a)).sum :=
    funext fun a => (h.map (loss a)).sum_nat
  unfold delta
  rw [hf]
  exact (h.map _).sum_nat

private theorem star_cons (a b : ℕ) (p : List ℕ) :
    star a (b :: p) = pair a b + star a p := rfl

private theorem delta_cons (a : ℕ) (p : List ℕ) :
    delta (a :: p) = star a p + delta p := by
  have hpair : pair a = fun b => loss a b + loss b a := rfl
  simp only [delta, star, hpair, List.map_cons, List.sum_cons, List.sum_map_add]
  have h : loss a a = 0 := by simp [loss]
  rw [h]
  omega

private theorem pair_pos (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    1 ≤ pair a b := by
  have h₁ := Nat.gcd_le_left b ha
  have h₂ := Nat.gcd_le_right a hb
  unfold pair loss
  rw [Nat.gcd_comm b a]
  omega

private theorem pair_one (ha : 0 < a) (hb : 0 < b) (h : pair a b = 1) :
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by
  have h₁ := Nat.gcd_le_left b ha
  have h₂ := Nat.gcd_le_right a hb
  unfold pair loss at h
  rw [Nat.gcd_comm b a] at h
  have hg : Nat.gcd a b ∣ 1 := by
    by_cases hlt : a < b
    · have hd := Nat.dvd_sub (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_left a b)
      rwa [show b - a = 1 by omega] at hd
    · have hd := Nat.dvd_sub (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
      rwa [show a - b = 1 by omega] at hd
  have := Nat.eq_one_of_dvd_one hg
  omega

private theorem star_lower (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hp : ∀ c ∈ p, 0 < c) : p.length ≤ star a p + star b p := by
  induction p with
  | nil => simp
  | cons c p ih =>
    have hc := hp c (by simp)
    have htail := ih fun z hz => hp z (List.mem_cons_of_mem c hz)
    have hcost : 1 ≤ pair a c + pair b c := by
      by_cases h : a = c
      · have := pair_pos hb hc (show b ≠ c by omega)
        omega
      · have := pair_pos ha hc h
        omega
    rw [List.length_cons, star_cons, star_cons]
    omega

private theorem star_zero (ha : 0 < a) (hp : ∀ c ∈ p, 0 < c)
    (hz : star a p = 0) : p = List.replicate p.length a := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [star_cons] at hz
    have hc := hp c (by simp)
    have h : a = c := by
      by_contra hne
      have := pair_pos ha hc hne
      omega
    have ht := ih (fun z hmem => hp z (List.mem_cons_of_mem c hmem)) (by omega)
    rw [List.length_cons, List.replicate_succ, h]
    rw [h] at ht
    exact congrArg (List.cons c) ht

/-- Pull out two unequal entries in increasing order. -/
private theorem Profile.split (hp : Profile d p) :
    ∃ a b t, a < b ∧ p.Perm (a :: b :: t) := by
  obtain ⟨a, ha, b, hb, hne⟩ := hp.distinct
  have hb' : b ∈ p.erase a := (List.mem_erase_of_ne hne.symm).mpr hb
  have h := (List.perm_cons_erase ha).trans
    ((List.perm_cons_erase hb').cons a)
  by_cases hlt : a < b
  · exact ⟨a, b, _, hlt, h⟩
  · exact ⟨b, a, _, by omega, h.trans (List.Perm.swap b a _)⟩

private theorem Profile.positive_split {t : List ℕ} (hp : Profile d p)
    (h : p.Perm (a :: b :: t)) :
    0 < a ∧ 0 < b ∧ ∀ c ∈ t, 0 < c := by
  have hh : ∀ c ∈ a :: b :: t, 0 < c :=
    fun c hc => hp.positive c (h.mem_iff.mpr hc)
  simpa only [List.forall_mem_cons] using hh

/-- Every nonuniform partition pays at least one unit per entry except one. -/
theorem Profile.delta_lower (hp : Profile d p) : p.length ≤ delta p + 1 := by
  obtain ⟨a, b, t, hab, h⟩ := hp.split
  obtain ⟨ha, hb, ht⟩ := hp.positive_split h
  have := pair_pos ha hb hab.ne
  have := star_lower ha hb hab.ne ht
  rw [h.length_eq, delta_perm h, delta_cons, delta_cons, star_cons,
    List.length_cons, List.length_cons]
  omega

/-- A sharp profile consists of a 1 and a 2, with all remaining entries equal
to one of these two values. -/
theorem Profile.of_delta_eq (hp : Profile d p) (heq : delta p + 1 = p.length) :
    ∃ n, p.Perm (1 :: 2 :: List.replicate n 1) ∨
         p.Perm (1 :: 2 :: List.replicate n 2) := by
  obtain ⟨a, b, t, hab, h⟩ := hp.split
  obtain ⟨ha, hb, ht⟩ := hp.positive_split h
  rw [h.length_eq, delta_perm h, delta_cons, delta_cons, star_cons,
    List.length_cons, List.length_cons] at heq
  have hpair := pair_pos ha hb hab.ne
  have hstar := star_lower ha hb hab.ne ht
  have hone := pair_one ha hb (show pair a b = 1 by omega)
  have ha1 : a = 1 := by omega
  have hb2 : b = 2 := by omega
  have hzero : delta t = 0 := by omega
  have hmin : star a t + star b t = t.length := by omega
  rw [ha1, hb2] at h
  refine ⟨t.length, ?_⟩
  cases t with
  | nil => exact Or.inl h
  | cons c t =>
    have hc := ht c (by simp)
    have ht' : ∀ z ∈ t, 0 < z := fun z hz => ht z (List.mem_cons_of_mem c hz)
    rw [delta_cons] at hzero
    have hrep := star_zero hc ht' (by omega)
    rw [star_cons, star_cons, List.length_cons] at hmin
    have htail := star_lower ha hb hab.ne ht'
    have hval : c = 1 ∨ c = 2 := by
      by_cases h₁ : a = c
      · omega
      by_cases h₂ : b = c
      · omega
      have h₃ := pair_pos ha hc h₁
      have h₄ := pair_pos hb hc h₂
      omega
    rw [List.length_cons, List.replicate_succ, List.replicate_succ]
    rcases hval with hval | hval
    · left
      rw [← hval, ← hrep]
      rwa [← hval] at h
    · right
      rw [← hval, ← hrep]
      rwa [← hval] at h

/-- All possibilities in the two fixed critical value case, up to order of
both the critical values and the entries in their profiles. -/
def QuarticOrQuintic (d : ℕ) (p q : List ℕ) : Prop :=
  (d = 4 ∧ p.Perm [2, 1, 1] ∧ q.Perm [2, 1, 1]) ∨
  (d = 5 ∧ ((p.Perm [2, 2, 1] ∧ q.Perm [2, 1, 1, 1]) ∨
            (p.Perm [2, 1, 1, 1] ∧ q.Perm [2, 2, 1])))

private theorem two_twos (h : p.Perm (1 :: 2 :: List.replicate 1 2)) :
    p.Perm [2, 2, 1] :=
  (h.trans (List.Perm.swap 2 1 [2])).trans ((List.Perm.swap 2 1 []).cons 2)

/-- Equality in the two individual bounds and the derivative count force
the quartic or quintic profiles. -/
theorem quartic_or_quintic (hp : Profile d p) (hq : Profile d q)
    (heqp : delta p + 1 = p.length) (heqq : delta q + 1 = q.length)
    (hlen : p.length + q.length = d + 2) :
    QuarticOrQuintic d p q := by
  obtain ⟨n, hn⟩ := hp.of_delta_eq heqp
  obtain ⟨m, hm⟩ := hq.of_delta_eq heqq
  have hsp := hp.total
  have hsq := hq.total
  rcases hn with hn | hn <;> rcases hm with hm | hm
  all_goals
    have dsp := hn.sum_nat
    have dsq := hm.sum_nat
    have lsp := hn.length_eq
    have lsq := hm.length_eq
    simp only [List.sum_cons, List.sum_replicate_nat, List.length_cons,
      List.length_replicate] at dsp dsq lsp lsq
  · have hn1 : n = 1 := by omega
    have hm1 : m = 1 := by omega
    subst n m
    exact Or.inl ⟨by omega, hn.trans (List.Perm.swap 2 1 [1]),
      hm.trans (List.Perm.swap 2 1 [1])⟩
  · have hn2 : n = 2 := by omega
    have hm1 : m = 1 := by omega
    subst n m
    exact Or.inr ⟨by omega, Or.inr ⟨hn.trans (List.Perm.swap 2 1 [1, 1]),
      two_twos hm⟩⟩
  · have hn1 : n = 1 := by omega
    have hm2 : m = 2 := by omega
    subst n m
    exact Or.inr ⟨by omega, Or.inl ⟨two_twos hn,
      hm.trans (List.Perm.swap 2 1 [1, 1])⟩⟩
  · omega

/-- The total finite ramification contributed by the fixed critical values. -/
def fixed (d : ℕ) (ps : List (List ℕ)) : ℕ :=
  (ps.map (fun p => d - p.length)).sum

/-- Sum of the shared-fiber contributions to the row collision curve. -/
def defects (ps : List (List ℕ)) : ℕ := (ps.map delta).sum

/-- The numerical constraints. The last two bounds state that the expression
d r + sum Δ is between 2d - 2 and 2d, inclusive. -/
structure Counts (d r : ℕ) (ps : List (List ℕ)) : Prop where
  degree : 2 ≤ d
  moving : 1 ≤ r
  profiles : ∀ p ∈ ps, Profile d p
  derivative : r + fixed d ps = d - 1
  lower : 2 * d ≤ d * r + defects ps + 2
  upper : d * r + defects ps ≤ 2 * d

/-- Complete list of possibilities under the numerical constraints. -/
def Alternatives (d r : ℕ) (ps : List (List ℕ)) : Prop :=
  (ps = [] ∧ ((d = 2 ∧ r = 1) ∨ (d = 3 ∧ r = 2))) ∨
  (r = 1 ∧ ∃ a b, ps = [[a, b]] ∧ 0 < a ∧ 0 < b ∧ a ≠ b ∧
    a + b = d ∧ Nat.Coprime a b) ∨
  (r = 1 ∧ ∃ p q, ps = [p, q] ∧ QuarticOrQuintic d p q)

variable {ps : List (List ℕ)}

theorem Counts.moving_le_two (c : Counts d r ps) : r ≤ 2 := by
  have hu := c.upper
  have hd := c.degree
  by_contra h
  have := Nat.mul_le_mul_left d (show 3 ≤ r by omega)
  omega

theorem Profile.delta_pos (hp : Profile d p) : 1 ≤ delta p := by
  obtain ⟨a, b, t, _, h⟩ := hp.split
  have hlen := h.length_eq
  rw [List.length_cons, List.length_cons] at hlen
  have := hp.delta_lower
  omega

private theorem Profile.length_le (hp : Profile d p) : p.length ≤ d := by
  rw [← hp.total]
  have hpos := hp.positive
  clear hp
  induction p with
  | nil => simp
  | cons a p ih =>
    have ha := hpos a (by simp)
    have ht := ih (fun z hz => hpos z (List.mem_cons_of_mem a hz))
    rw [List.sum_cons, List.length_cons]
    omega

theorem Counts.moving_eq_one (c : Counts d r (p :: ps)) : r = 1 := by
  have hδ := (c.profiles p (by simp)).delta_pos
  have hu := c.upper
  have hr := c.moving
  change d * r + (delta p + defects ps) ≤ 2 * d at hu
  by_contra h
  have := Nat.mul_le_mul_left d (show 2 ≤ r by omega)
  omega

/-- Two or more fixed critical values force exactly two of them. -/
theorem Counts.two_or_more (c : Counts d r (p :: q :: ps)) :
    r = 1 ∧ ps = [] ∧ QuarticOrQuintic d p q := by
  have hr := c.moving_eq_one
  subst r
  have hp := c.profiles p (by simp)
  have hq := c.profiles q (by simp)
  have hd := c.degree
  have hf := c.derivative
  have hu := c.upper
  change 1 + ((d - p.length) + ((d - q.length) + fixed d ps)) = d - 1 at hf
  change d * 1 + (delta p + (delta q + defects ps)) ≤ 2 * d at hu
  have hp' := hp.delta_lower
  have hq' := hq.delta_lower
  have hlp := hp.length_le
  have hlq := hq.length_le
  have hzero : defects ps = 0 := by omega
  have hnil : ps = [] := by
    cases ps with
    | nil => rfl
    | cons t ts =>
      have := (c.profiles t (by simp)).delta_pos
      change delta t + defects ts = 0 at hzero
      omega
  exact ⟨rfl, hnil, quartic_or_quintic hp hq (by omega) (by omega) (by omega)⟩

/-- With one fixed critical value the genus lower bound forces coprimality. -/
theorem Counts.single (c : Counts d r [p]) :
    r = 1 ∧ ∃ a b, p = [a, b] ∧ 0 < a ∧ 0 < b ∧ a ≠ b ∧
       a + b = d ∧ Nat.Coprime a b := by
  have hr := c.moving_eq_one
  subst r
  have hp := c.profiles p (by simp)
  have hd := c.degree
  have hf := c.derivative
  have hl := c.lower
  have hplen := hp.length_le
  simp only [fixed, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hf
  have hlen : p.length = 2 := by omega
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen
  have ha := hp.positive a (by simp)
  have hb := hp.positive b (by simp)
  have hne : a ≠ b := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hp.distinct
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    omega
  have hab : a + b = d := by simpa using hp.total
  have hdelta : delta [a, b] = (a - Nat.gcd a b) + (b - Nat.gcd a b) := by
    rw [delta_cons, delta_cons, star_cons]
    simp [star, pair, loss, Nat.gcd_comm b a, delta]
  change 2 * d ≤ d * 1 + (delta [a, b] + 0) + 2 at hl
  rw [hdelta] at hl
  refine ⟨rfl, a, b, rfl, ha, hb, hne, hab, ?_⟩
  have h₁ := Nat.gcd_le_left b ha
  have h₂ := Nat.gcd_le_right a hb
  have h₃ := Nat.gcd_pos_of_pos_left b ha
  show Nat.gcd a b = 1
  omega

/-- The row collision profile classification in arbitrary degree. -/
theorem classify (c : Counts d r ps) : Alternatives d r ps := by
  cases ps with
  | nil =>
    have hd := c.derivative
    have hr := c.moving
    have hr' := c.moving_le_two
    change r + 0 = d - 1 at hd
    exact Or.inl ⟨rfl, by omega⟩
  | cons p ps =>
    cases ps with
    | nil =>
      obtain ⟨hr, a, b, rfl, ha, hb, hne, hab, hg⟩ := c.single
      exact Or.inr (Or.inl ⟨hr, a, b, rfl, ha, hb, hne, hab, hg⟩)
    | cons q ps =>
      obtain ⟨hr, hnil, h⟩ := c.two_or_more
      subst ps
      exact Or.inr (Or.inr ⟨hr, p, q, rfl, h⟩)

/-- Version taking the exact genus formula with a natural-valued genus. -/
theorem classify_of_genus {g : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (hp : ∀ p ∈ ps, Profile d p)
    (hf : r + fixed d ps = d - 1)
    (hRH : d * r + defects ps + 2 = 2 * d + 2 * g) (hg : g ≤ 1) :
    Alternatives d r ps :=
  classify ⟨hd, hr, hp, hf, by omega, by omega⟩

end ER.Ramification
