import Upper
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The constants 3/2, 1, 7/12, 1/2 are best possible. Each is attained on an infinite family
of cyclic covers of one small graph. The base for three colors is the matched pair of K(3,4),
which is prior work (vjdad4m/maths, row 1957); the others are the cycles C6 and C4.
-/

open Finset SimpleGraph GraphCalc
namespace Sharp

section Cover
variable {m : ℕ} (B : SimpleGraph (Fin m)) [DecidableRel B.Adj] (a b : Fin m) (q : ℕ) [NeZero q]

def shift (v w : Fin m) : ZMod q :=
  if v = a ∧ w = b then 1 else if v = b ∧ w = a then -1 else 0

variable {a b} in
lemma shift_symm (hab : a ≠ b) (v w : Fin m) : shift a b q w v = - shift a b q v w := by
  unfold shift
  by_cases h1 : v = a ∧ w = b
  · obtain ⟨rfl, rfl⟩ := h1
    simp [hab, hab.symm]
  · by_cases h2 : v = b ∧ w = a
    · obtain ⟨rfl, rfl⟩ := h2
      simp [hab.symm]
    · rw [if_neg (fun h => h2 ⟨h.2, h.1⟩), if_neg (fun h => h1 ⟨h.2, h.1⟩), if_neg h1, if_neg h2,
        neg_zero]

/-- The q-fold cyclic cover: crossing the edge ab moves one layer up. -/
def cover (hab : a ≠ b) : SimpleGraph (Fin m × ZMod q) where
  Adj x y := B.Adj x.1 y.1 ∧ y.2 = x.2 + shift a b q x.1 y.1
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [shift_symm q hab, h.2]; ring⟩⟩
  loopless := ⟨fun x h => B.loopless.irrefl x.1 h.1⟩

variable (hab : a ≠ b)

instance : DecidableRel (cover B a b q hab).Adj := fun x y =>
  inferInstanceAs (Decidable (B.Adj x.1 y.1 ∧ y.2 = x.2 + shift a b q x.1 y.1))

lemma cover_degree (x : Fin m × ZMod q) : (cover B a b q hab).degree x = B.degree x.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  have e : (cover B a b q hab).neighborFinset x =
      (B.neighborFinset x.1).image (fun w => (w, x.2 + shift a b q x.1 w)) := by
    ext ⟨w, j⟩
    simp only [mem_neighborFinset, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨w, h1, rfl, h2.symm⟩
    · rintro ⟨w', h1, rfl, h2⟩
      exact ⟨h1, h2.symm⟩
  rw [e, card_image_of_injective _ (fun u v h => (Prod.mk.inj h).1)]

/-- Vertices reached from S in one step without using the edge ab. -/
def grow (S : Finset (Fin m)) : Finset (Fin m) :=
  S ∪ univ.filter (fun y => ∃ x ∈ S, B.Adj x y ∧ ¬ (x = a ∧ y = b) ∧ ¬ (x = b ∧ y = a))

lemma layer (i : ZMod q) (r : ℕ) : ∀ v ∈ (grow B a b)^[r] {a},
    (cover B a b q hab).Reachable (a, i) (v, i) := by
  induction r with
  | zero =>
    intro v hv
    rw [Function.iterate_zero, id, mem_singleton] at hv
    rw [hv]
  | succ r ih =>
    intro v hv
    rw [Function.iterate_succ_apply'] at hv
    rcases mem_union.mp hv with h | h
    · exact ih v h
    · obtain ⟨x, hx, h1, h2, h3⟩ := (mem_filter.mp h).2
      refine (ih x hx).trans (SimpleGraph.Adj.reachable ⟨h1, ?_⟩)
      change i = i + shift a b q x v
      rw [shift, if_neg h2, if_neg h3, add_zero]

lemma cover_connected (r : ℕ) (hr : (grow B a b)^[r] {a} = univ) (hadj : B.Adj a b) :
    (cover B a b q hab).Connected := by
  have inl (i : ZMod q) (v : Fin m) : (cover B a b q hab).Reachable (a, i) (v, i) :=
    layer B a b q hab i r v (by rw [hr]; exact mem_univ v)
  have up (i : ZMod q) : (cover B a b q hab).Reachable (a, i) (a, i + 1) := by
    have h : (cover B a b q hab).Adj (a, i) (b, i + 1) := by
      refine ⟨hadj, ?_⟩
      change i + 1 = i + shift a b q a b
      rw [shift, if_pos ⟨rfl, rfl⟩]
    exact h.reachable.trans (inl (i + 1) b).symm
  have all (j : ℕ) : (cover B a b q hab).Reachable (a, 0) (a, (j : ZMod q)) := by
    induction j with
    | zero => rw [Nat.cast_zero]
    | succ j ih => rw [Nat.cast_succ]; exact ih.trans (up _)
  refine (connected_iff_exists_forall_reachable _).mpr ⟨(a, 0), fun ⟨v, i⟩ => ?_⟩
  have h := all i.val
  rw [ZMod.natCast_zmod_val] at h
  exact h.trans (inl i v)

lemma cover_card : Fintype.card (Fin m × ZMod q) = m * q := by
  rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]

lemma cover_valid {k : ℕ} {p : Fin m → Option (Fin k)} (hp : Rainbow.Valid B p) :
    Rainbow.Valid (cover B a b q hab) (fun x => p x.1) := by
  intro x hx i
  obtain ⟨w, hw, hc⟩ := hp x.1 hx i
  exact ⟨(w, x.2 + shift a b q x.1 w), ⟨hw, rfl⟩, hc⟩

lemma cover_colored {k : ℕ} (p : Fin m → Option (Fin k)) :
    (Rainbow.colored (fun x : Fin m × ZMod q => p x.1)).card = (Rainbow.colored p).card * q := by
  have e : Rainbow.colored (fun x : Fin m × ZMod q => p x.1) =
      (Rainbow.colored p) ×ˢ (univ : Finset (ZMod q)) := by
    ext ⟨v, i⟩
    simp [Rainbow.colored]
  rw [e, card_product, card_univ, ZMod.card]

end Cover

section Regular
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma number_le {k : ℕ} {f : V → Option (Fin k)} (hf : Rainbow.Valid G f) :
    Rainbow.number G k ≤ (Rainbow.colored f).card :=
  Nat.sInf_le (s := {a : ℕ | ∃ f : V → Option (Fin k), Rainbow.Valid G f ∧
    (Rainbow.colored f).card = a}) ⟨f, hf, rfl⟩

lemma regular_lower {d k : ℕ} (hd : ∀ v, G.degree v = d) (hk : 0 < k) :
    k * Fintype.card V ≤ (k + d) * Rainbow.number G k := by
  obtain ⟨f, hf, hw⟩ := Rainbow.optimal G hk
  have a := Rainbow.demand G hf
  have c := Rainbow.partition_size f
  simp only [hd, sum_const, smul_eq_mul] at a
  rw [hw] at a c
  rw [← c]
  nlinarith

lemma regular_threshold {d t : ℕ} (hd : ∀ v, G.degree v = d) (hd1 : 1 ≤ d)
    (def' : HasSubTotalDominationNumber G) (ht : t ≤ Fintype.card V)
    (h1 : Fintype.card V ≤ d * t) (h2 : d * t < Fintype.card V + d) :
    subTotalDominationNumber G = t := by
  apply Nat.le_antisymm
  · obtain ⟨A, _, hA⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := t) (by simpa using ht)
    refine reach G def' A t hA.le ?_
    simp only [hd, sum_const, smul_eq_mul, hA]
    rw [Nat.mul_comm]; exact h1
  · obtain ⟨A, hA, hs⟩ := (DegreeBounds.budget_iff G def' _).mp le_rfl
    simp only [hd, sum_const, smul_eq_mul] at hs
    generalize subTotalDominationNumber G = s at *
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd1
    have x1 : A.card * e ≤ s * e := Nat.mul_le_mul_right e hA
    have x2 : (s + 1) * (1 + e) ≤ t * (1 + e) := Nat.mul_le_mul_right _ hlt
    nlinarith

end Regular

/-- The cycle on Fin m, for m at least 3. -/
def ring (m : ℕ) (hm : 3 ≤ m) : SimpleGraph (Fin m) where
  Adj x y := (x.val + 1) % m = y.val ∨ (y.val + 1) % m = x.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro x h
    have hx := x.isLt
    have : (x.val + 1) % m = x.val := by simpa using h
    rcases Nat.lt_or_ge (x.val + 1) m with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at this; omega
    · have : x.val + 1 = m := by omega
      simp_all
      omega⟩

instance (m : ℕ) (hm : 3 ≤ m) : DecidableRel (ring m hm).Adj := fun x y =>
  inferInstanceAs (Decidable ((x.val + 1) % m = y.val ∨ (y.val + 1) % m = x.val))

abbrev R4 := ring 4 (by decide)
abbrev R6 := ring 6 (by decide)
abbrev H := Rainbow.Witness.graph

set_option maxRecDepth 10000

lemma deg4 : ∀ v, R4.degree v = 2 := by
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]; decide +kernel
lemma deg6 : ∀ v, R6.degree v = 2 := by
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]; decide +kernel

/-- A graph in the class with prescribed color number c and threshold s. -/
def Realizes (k c s : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    IsNontrivialClass G ∧ IsEulerianClass G ∧ Rainbow.number G k = c ∧ subTotalDominationNumber G = s

lemma realize {m d k r t q : ℕ} [NeZero q] (B : SimpleGraph (Fin m)) [DecidableRel B.Adj]
    (a b : Fin m) (hab : a ≠ b) (hadj : B.Adj a b) (l : ℕ) (hl : (grow B a b)^[l] {a} = univ)
    (hd : ∀ v, B.degree v = d) (hd2 : d % 2 = 0) (hd1 : 1 ≤ d) (hm : 2 ≤ m)
    (p : Fin m → Option (Fin k)) (hp : Rainbow.Valid B p) (hr : (Rainbow.colored p).card = r)
    (low : ∀ c, (∃ f : Fin m × ZMod q → Option (Fin k), Rainbow.Valid (cover B a b q hab) f ∧
      (Rainbow.colored f).card = c) → r * q ≤ c)
    (hk : 0 < k) (ht : t ≤ m * q) (h1 : m * q ≤ d * t) (h2 : d * t < m * q + d) :
    Realizes k (r * q) t := by
  have qpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hD : ∀ x, (cover B a b q hab).degree x = d := fun x => by rw [cover_degree, hd]
  have hn : IsNontrivialClass (cover B a b q hab) := by
    change 2 ≤ Fintype.card _
    rw [cover_card]; nlinarith
  have he : IsEulerianClass (cover B a b q hab) :=
    ⟨cover_connected B a b q hab l hl hadj, fun v => by rw [hD]; exact hd2⟩
  refine ⟨Fin m × ZMod q, inferInstance, inferInstance, cover B a b q hab, inferInstance, hn, he,
    ?_, ?_⟩
  · apply Nat.le_antisymm
    · have := number_le _ (cover_valid B a b q hab hp)
      rwa [cover_colored, hr] at this
    · exact low _ (Rainbow.optimal _ hk)
  · exact regular_threshold _ hD hd1 (defined _ hn he) (by rw [cover_card]; exact ht)
      (by rw [cover_card]; exact h1) (by rw [cover_card]; exact h2)

lemma low_regular {m d k r q : ℕ} [NeZero q] (B : SimpleGraph (Fin m)) [DecidableRel B.Adj]
    (a b : Fin m) (hab : a ≠ b) (hd : ∀ v, B.degree v = d) (hk : 0 < k)
    (hr : r * (k + d) = k * m) : ∀ c, (∃ f : Fin m × ZMod q → Option (Fin k),
      Rainbow.Valid (cover B a b q hab) f ∧ (Rainbow.colored f).card = c) → r * q ≤ c := by
  rintro c ⟨f, hf, rfl⟩
  have hD : ∀ x, (cover B a b q hab).degree x = d := fun x => by rw [cover_degree, hd]
  have x1 := regular_lower _ hD hk
  have x2 := number_le _ hf
  rw [cover_card] at x1
  have x3 : (k + d) * (r * q) ≤ (k + d) * (Rainbow.colored f).card :=
    calc (k + d) * (r * q) = (r * (k + d)) * q := by ring
      _ = k * (m * q) := by rw [hr]; ring
      _ ≤ _ := x1.trans (Nat.mul_le_mul_left _ x2)
  exact Nat.le_of_mul_le_mul_left x3 (by omega)

def paint6 (v : Fin 6) : Option (Fin 1) := if v.val % 3 = 0 then some 0 else none
def paint4 (v : Fin 4) : Option (Fin 2) :=
  if v.val = 0 then some 0 else if v.val = 2 then some 1 else none

theorem family_one (q : ℕ) [NeZero q] : Realizes 1 (2 * q) (3 * q) :=
  realize R6 0 5 (by decide) (by decide) 5 (by decide +kernel) deg6 (by decide) (by decide)
    (by decide) paint6 (by unfold Rainbow.Valid; decide +kernel) (by decide +kernel)
    (low_regular R6 0 5 (by decide) deg6 (by decide) (by decide)) (by decide) (by omega)
    (by omega) (by omega)

theorem family_two (q : ℕ) [NeZero q] : Realizes 2 (2 * q) (2 * q) :=
  realize R4 0 3 (by decide) (by decide) 3 (by decide +kernel) deg4 (by decide) (by decide)
    (by decide) paint4 (by unfold Rainbow.Valid; decide +kernel) (by decide +kernel)
    (low_regular R4 0 3 (by decide) deg4 (by decide) (by decide)) (by decide) (by omega)
    (by omega) (by omega)

theorem family_three (q : ℕ) [NeZero q] : Realizes 3 (6 * q) ((7 * q + 1) / 2) :=
  realize H 0 3 (by decide) (by decide +kernel) 6 (by decide +kernel) Rainbow.Witness.degree_four
    (by decide) (by decide) (by decide) Rainbow.Witness.paint Rainbow.Witness.paint_valid
    Rainbow.Witness.paint_size
    (low_regular H 0 3 (by decide) Rainbow.Witness.degree_four (by decide) (by decide))
    (by decide) (by omega) (by omega) (by omega)

theorem family_many {k : ℕ} (hk : 3 ≤ k) (q : ℕ) [NeZero q] : Realizes k (4 * q) (2 * q) := by
  refine realize R4 0 3 (by decide) (by decide) 3 (by decide +kernel) deg4 (by decide) (by decide)
    (by decide) (fun _ => some ⟨0, by omega⟩) (fun v hv => by cases hv) ?_ ?_ (by omega) (by omega)
    (by omega) (by omega)
  · simp [Rainbow.colored]
  · rintro c ⟨f, hf, rfl⟩
    have none' : Rainbow.blank f = ∅ := by
      by_contra h
      obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr h
      have := Rainbow.blank_degree _ hf hv
      rw [cover_degree, deg4] at this
      omega
    have x := Rainbow.partition_size f
    rw [none', cover_card, card_empty] at x
    omega

/-- The linear bound s ≤ α c + β holds on every nontrivial graph of the class. -/
def Holds (k : ℕ) (α β : ℚ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsNontrivialClass G → IsEulerianClass G →
    (subTotalDominationNumber G : ℚ) ≤ α * Rainbow.number G k + β

def best (k : ℕ) : ℚ := if k = 1 then 3 / 2 else if k = 2 then 1 else if k = 3 then 7 / 12 else 1 / 2

lemma slope {α β x y : ℚ} (hx : 0 < x) (h : ∀ n : ℕ, y * (n + 1) ≤ α * (x * (n + 1)) + β) :
    y / x ≤ α := by
  by_contra hlt
  rw [not_le] at hlt
  have pos : 0 < y - α * x := by
    have := (lt_div_iff₀ hx).mp hlt
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (β / (y - α * x))
  have h1 := (div_lt_iff₀ pos).mp hn
  have h2 := h n
  nlinarith

/-- Main theorem. For every number k of colors, best k is the least possible slope. -/
theorem main (k : ℕ) (hk : 1 ≤ k) :
    Holds k (best k) 1 ∧ ∀ α β : ℚ, Holds k α β → best k ≤ α := by
  have use {c s : ℕ} (α β : ℚ) (h : Holds k α β) (r : Realizes k c s) : (s : ℚ) ≤ α * c + β := by
    obtain ⟨V, i1, i2, G, i3, hn, he, rfl, rfl⟩ := r
    exact h G hn he
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | h4
  · refine ⟨fun G _ hn he => ?_, fun α β h => ?_⟩
    · have a := one_color G hn he
      have b : 2 * subTotalDominationNumber G ≤ 3 * Rainbow.number G 1 + 1 := by omega
      have c : (2 * subTotalDominationNumber G : ℚ) ≤ 3 * Rainbow.number G 1 + 1 := by exact_mod_cast b
      norm_num [best]; linarith
    · have := slope (α := α) (β := β) (x := 2) (y := 3) (by norm_num)
        (fun n => by have := use α β h (family_one (n + 1)); push_cast at this; linarith)
      simpa [best] using this
  · refine ⟨fun G _ hn he => ?_, fun α β h => ?_⟩
    · have a : (subTotalDominationNumber G : ℚ) ≤ Rainbow.number G 2 := by
        exact_mod_cast two_colors G hn he
      norm_num [best]; linarith
    · have := slope (α := α) (β := β) (x := 2) (y := 2) (by norm_num)
        (fun n => by have := use α β h (family_two (n + 1)); push_cast at this; linarith)
      norm_num at this
      simpa [best] using this
  · refine ⟨fun G _ hn he => ?_, fun α β h => ?_⟩
    · have a := three_colors G hn he
      have b : 12 * subTotalDominationNumber G ≤ 7 * Rainbow.number G 3 + 11 := by omega
      have c : (12 * subTotalDominationNumber G : ℚ) ≤ 7 * Rainbow.number G 3 + 11 := by
        exact_mod_cast b
      norm_num [best]; linarith
    · have := slope (α := α) (β := β) (x := 12) (y := 7) (by norm_num) (fun n => by
        have r := family_three (2 * (n + 1))
        rw [show (7 * (2 * (n + 1)) + 1) / 2 = 7 * (n + 1) by omega] at r
        have := use α β h r
        push_cast at this; linarith)
      simpa [best] using this
  · have e : best k = 1 / 2 := by
      unfold best
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [e]
    refine ⟨fun G _ hn he => ?_, fun α β h => ?_⟩
    · have a := many_colors G h4 hn he
      have b : 2 * subTotalDominationNumber G ≤ Rainbow.number G k + 1 := by omega
      have c : (2 * subTotalDominationNumber G : ℚ) ≤ Rainbow.number G k + 1 := by exact_mod_cast b
      linarith
    · have := slope (α := α) (β := β) (x := 4) (y := 2) (by norm_num)
        (fun n => by have := use α β h (family_many (by omega) (n + 1)); push_cast at this; linarith)
      norm_num at this
      linarith

/-- The failure of AutoGraphForge 4a1ef32d is unbounded. -/
theorem unbounded (D : ℕ) : ∃ c s, Realizes 3 c s ∧ c + D < 2 * s := by
  refine ⟨6 * (D + 1), (7 * (D + 1) + 1) / 2, family_three (D + 1), by omega⟩

/-- The 13-vertex graph published by Aarush Bathula on 29 November 2026. -/
def edges13 : List (Fin 13 × Fin 13) :=
  [(0,1),(0,2),(0,3),(0,4),(1,3),(1,5),(1,6),(2,6),(2,8),(2,11),(3,7),(3,12),(4,5),(4,6),(4,8),
   (5,7),(5,8),(6,7),(7,9),(8,10),(9,10),(9,11),(9,12),(10,11),(10,12),(11,12)]

def G13 : SimpleGraph (Fin 13) where
  Adj x y := (x, y) ∈ edges13 ∨ (y, x) ∈ edges13
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by unfold edges13; decide +kernel⟩

instance : DecidableRel G13.Adj := fun x y =>
  inferInstanceAs (Decidable ((x, y) ∈ edges13 ∨ (y, x) ∈ edges13))

lemma deg13 : ∀ v, G13.degree v = 4 := by
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]; decide +kernel

def paint13 (v : Fin 13) : Option (Fin 3) :=
  if v = 4 ∨ v = 12 then some 0 else if v = 1 ∨ v = 10 then some 1
  else if v = 2 ∨ v = 7 then some 2 else none

/-- Thirteen is attained, so it is the exact minimum order of a counterexample. -/
theorem order_thirteen : IsNontrivialClass G13 ∧ IsEulerianClass G13 ∧
    Rainbow.number G13 3 + 1 < 2 * subTotalDominationNumber G13 ∧ Fintype.card (Fin 13) = 13 := by
  have hn : IsNontrivialClass G13 := by simp [IsNontrivialClass, order]
  have hc : G13.Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨0, ?_⟩
    have step : ∀ r v, v ∈ (grow G13 0 0)^[r] {0} → G13.Reachable 0 v := by
      intro r
      induction r with
      | zero => intro v hv; rw [Function.iterate_zero, id, mem_singleton] at hv; rw [hv]
      | succ r ih =>
        intro v hv
        rw [Function.iterate_succ_apply'] at hv
        rcases mem_union.mp hv with h | h
        · exact ih v h
        · obtain ⟨x, hx, h1, _⟩ := (mem_filter.mp h).2
          exact (ih x hx).trans h1.reachable
    have all : (grow G13 0 0)^[6] {0} = univ := by decide +kernel
    exact fun v => step 6 v (by rw [all]; exact mem_univ v)
  have he : IsEulerianClass G13 := ⟨hc, fun v => by rw [deg13]⟩
  have hs : subTotalDominationNumber G13 = 4 :=
    regular_threshold G13 deg13 (by decide) (defined G13 hn he) (by simp) (by simp) (by simp)
  have valid : Rainbow.Valid G13 paint13 := by unfold Rainbow.Valid; decide +kernel
  have size : (Rainbow.colored paint13).card = 6 := by decide +kernel
  have := number_le G13 valid
  exact ⟨hn, he, by omega, by simp⟩

end Sharp

#print axioms Sharp.main
#print axioms Sharp.unbounded
#print axioms Sharp.order_thirteen
