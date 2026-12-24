/-
AutoGraphForge graph inequalities and a counterexample to 4a1ef32d.
Source revision 4d1a8afc99447cacd2328cca20e47b6493e8dbc5
https://github.com/JanPastorek/AutoGraphForge
The six Rainbow conjecture statements are local translations of the public rows.
GraphCalc definitions and the three Challenge declarations are from AutoGraphForge.

MIT License

Copyright (c) 2026 Ján Pastorek

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
open Finset
namespace GraphCalc
variable {V : Type*} [Fintype V] [DecidableEq V]
def minUpTo (n : ℕ) (p : ℕ → Prop) [DecidablePred p] : ℕ :=
  (((range (n + 1)).filter p).min).getD n

def order (_G : SimpleGraph V) : ℕ := Fintype.card V

def largestDegreeSum (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (((univ.powersetCard k).image (fun s => ∑ v ∈ s, G.degree v)).max).getD 0

def slaterNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  minUpTo (Fintype.card V)
    (fun t => Fintype.card V ≤ t + largestDegreeSum G t)

def IsNontrivialClass (G : SimpleGraph V) : Prop := 2 ≤ order G

def IsRegularClass (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v : V, G.degree u = G.degree v

def IsSubcubicClass (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, G.degree v ≤ 3

def IsEulerianClass (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ ∀ v : V, G.degree v % 2 = 0

def IsIndependentFinset (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ w ∈ s, ¬ G.Adj u w

def IsCliqueFinset (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ w ∈ s, u ≠ w → G.Adj u w

def IsTriangleFreeClass (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ s ∈ univ.powerset, IsCliqueFinset G s → s.card ≠ 3

def IsBipartiteClass (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ s ∈ (univ : Finset V).powerset,
    ∀ u ∈ (univ : Finset V), ∀ v ∈ (univ : Finset V), G.Adj u v → (u ∈ s ↔ v ∉ s)

def IsClawFreeClass (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v ∈ (univ : Finset V), ∀ s ∈ univ.powersetCard 3,
    (∀ u ∈ s, G.Adj v u) → ¬ IsIndependentFinset G s

def IsCographClass (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d →
    ¬ G.Adj a c → ¬ G.Adj b d → G.Adj a d

def subTotalDominationNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  minUpTo (Fintype.card V) (fun t => Fintype.card V ≤ largestDegreeSum G t)

def HasSubTotalDominationNumber (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  Fintype.card V ≤ largestDegreeSum G (Fintype.card V)

def IsRomanDominatingFunction (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → Fin 3) : Prop := ∀ v : V, f v = 0 → ∃ u : V, G.Adj v u ∧ f u = 2

instance (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → Fin 3) :
    Decidable (IsRomanDominatingFunction G f) := by
  unfold IsRomanDominatingFunction; infer_instance

def romanWeight (f : V → Fin 3) : ℕ := ∑ v : V, (f v : ℕ)

def romanDominationNumber (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (((univ.filter (IsRomanDominatingFunction G)).image romanWeight).min).getD 0

end GraphCalc

/-!
Degree sums, the Slater number, and Roman domination.
The graph invariants are those of Ján Pastorek's AutoGraphForge.
-/

open Finset SimpleGraph GraphCalc

namespace DegreeBounds

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma min_mem_default (s : Finset ℕ) (hs : s.Nonempty) (b : ℕ) :
    s.min.getD b ∈ s := by
  rw [← Finset.coe_min' hs]
  exact s.min'_mem hs

lemma min_le_member (s : Finset ℕ) {x : ℕ} (hx : x ∈ s) (b : ℕ) :
    s.min.getD b ≤ x := by
  rw [← Finset.coe_min' (show s.Nonempty from ⟨x, hx⟩)]
  exact s.min'_le x hx

omit [DecidableEq V] in
lemma sum_le_largest (s : Finset V) :
    ∑ v ∈ s, G.degree v ≤ largestDegreeSum G s.card := by
  let t := (univ.powersetCard s.card).image (fun u : Finset V => ∑ v ∈ u, G.degree v)
  have h : (∑ v ∈ s, G.degree v) ∈ t :=
    mem_image.mpr ⟨s, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, rfl⟩
  change _ ≤ t.max.getD 0
  rw [← Finset.coe_max' (show t.Nonempty from ⟨_, h⟩)]
  exact t.le_max' _ h

omit [DecidableEq V] in
lemma largest_witness (k : ℕ) (hk : k ≤ Fintype.card V) :
    ∃ s : Finset V, s.card = k ∧ ∑ v ∈ s, G.degree v = largestDegreeSum G k := by
  obtain ⟨u, hu, he⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset V)) (n := k) (by simpa using hk)
  let t := (univ.powersetCard k).image (fun s : Finset V => ∑ v ∈ s, G.degree v)
  have ht : t.Nonempty :=
    ⟨_, mem_image.mpr ⟨u, mem_powersetCard.mpr ⟨hu, he⟩, rfl⟩⟩
  have hm : t.max.getD 0 ∈ t := by
    rw [← Finset.coe_max' ht]
    exact t.max'_mem ht
  obtain ⟨s, hs, hsum⟩ := mem_image.mp hm
  exact ⟨s, (mem_powersetCard.mp hs).2, hsum⟩

omit [DecidableEq V] in
lemma enough (h : HasSubTotalDominationNumber G) :
    Fintype.card V ≤ ∑ v : V, G.degree v := by
  obtain ⟨s, _, hs⟩ := largest_witness G (Fintype.card V) le_rfl
  exact le_trans (show Fintype.card V ≤ ∑ v ∈ s, G.degree v by rw [hs]; exact h)
    (sum_le_sum_of_subset (subset_univ s))

/-- A set whose sum falls short by at most r can be extended by at most r vertices.
This also works when there are isolated vertices. -/
theorem fill (h : HasSubTotalDominationNumber G) (r : ℕ) (s : Finset V)
    (hs : Fintype.card V ≤ (∑ v ∈ s, G.degree v) + r) :
    subTotalDominationNumber G ≤ s.card + r := by
  have done : ∀ t : Finset V, Fintype.card V ≤ ∑ v ∈ t, G.degree v →
      subTotalDominationNumber G ≤ t.card := by
    intro t ht
    unfold subTotalDominationNumber minUpTo
    apply min_le_member
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ _)),
      ht.trans (sum_le_largest G t)⟩
  induction r generalizing s with
  | zero => exact done s hs
  | succ r ih =>
    by_cases good : Fintype.card V ≤ ∑ v ∈ s, G.degree v
    · exact (done s good).trans (Nat.le_add_right _ _)
    have step : ∃ v ∉ s, 0 < G.degree v := by
      by_contra hn
      apply good
      have e : ∑ v ∈ s, G.degree v = ∑ v : V, G.degree v := by
        apply sum_subset (subset_univ s)
        intro v _ hv
        exact Nat.eq_zero_of_not_pos (fun hp => hn ⟨v, hv, hp⟩)
      rw [e]
      exact enough G h
    obtain ⟨v, hv, hp⟩ := step
    have hnext := ih (insert v s) (by rw [sum_insert hv]; omega)
    rw [card_insert_of_notMem hv] at hnext
    omega

/-- The exact condition for the threshold to be at most b. -/
theorem budget_iff (h : HasSubTotalDominationNumber G) (b : ℕ) :
    subTotalDominationNumber G ≤ b ↔ ∃ s : Finset V,
      s.card ≤ b ∧ Fintype.card V + s.card ≤ (∑ v ∈ s, G.degree v) + b := by
  constructor
  · intro hb
    let t := (range (Fintype.card V + 1)).filter
      (fun k => Fintype.card V ≤ largestDegreeSum G k)
    have ht : t.Nonempty :=
      ⟨Fintype.card V, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _), h⟩⟩
    have hm : subTotalDominationNumber G ∈ t := min_mem_default t ht _
    obtain ⟨hr, hi⟩ := mem_filter.mp hm
    obtain ⟨s, hs, he⟩ := largest_witness G _ (Nat.le_of_lt_succ (mem_range.mp hr))
    exact ⟨s, by rw [hs]; exact hb, by rw [hs, he]; exact Nat.add_le_add hi hb⟩
  · rintro ⟨s, hs, he⟩
    exact (fill G h (b - s.card) s (by omega)).trans (by omega)

theorem slater_bound (h : HasSubTotalDominationNumber G) :
    subTotalDominationNumber G ≤ 2 * slaterNumber G := by
  let t := (range (Fintype.card V + 1)).filter
    (fun k => Fintype.card V ≤ k + largestDegreeSum G k)
  have ht : t.Nonempty := ⟨Fintype.card V, mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_self _), Nat.le_add_right _ _⟩⟩
  have hm : slaterNumber G ∈ t := min_mem_default t ht _
  obtain ⟨hr, hi⟩ := mem_filter.mp hm
  obtain ⟨s, hs, he⟩ := largest_witness G _ (Nat.le_of_lt_succ (mem_range.mp hr))
  have bound := fill G h (slaterNumber G) s (by rw [he, Nat.add_comm]; exact hi)
  rw [hs, ← two_mul] at bound
  exact bound

theorem roman_bound (h : HasSubTotalDominationNumber G) :
    subTotalDominationNumber G ≤ romanDominationNumber G := by
  let t := (univ.filter (IsRomanDominatingFunction G)).image romanWeight
  have ht : t.Nonempty := by
    have htwo : IsRomanDominatingFunction G (fun _ => 2) := by
      intro v hv
      exact False.elim ((by decide : (2 : Fin 3) ≠ 0) hv)
    exact ⟨_, mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, htwo⟩, rfl⟩⟩
  have hm : romanDominationNumber G ∈ t := min_mem_default t ht 0
  obtain ⟨f, hf, hw⟩ := mem_image.mp hm
  have valid := (mem_filter.mp hf).2
  let z := univ.filter (fun v => f v = 0)
  let s := univ.filter (fun v => f v = 2)
  have cov : z ⊆ s.biUnion (fun u => G.neighborFinset u) := by
    intro v hv
    obtain ⟨u, hu, h2⟩ := valid v (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, h2⟩,
      (G.mem_neighborFinset u v).mpr hu.symm⟩
  have hz : z.card ≤ ∑ v ∈ s, G.degree v := by
    have hc := (card_le_card cov).trans card_biUnion_le
    simpa only [card_neighborFinset_eq_degree] using hc
  have count : romanWeight f + z.card = Fintype.card V + s.card := by
    have pt (v : V) : (f v : ℕ) + (if f v = 0 then 1 else 0) =
        1 + (if f v = 2 then 1 else 0) := by
      generalize f v = q
      fin_cases q <;> decide
    have e := Finset.sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => pt v)
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at e
    simpa only [romanWeight, z, s, sum_const, smul_eq_mul, mul_one, card_univ] using e
  rw [← hw]
  apply (budget_iff G h _).mpr
  have hzn : z.card ≤ Fintype.card V := card_le_univ _
  exact ⟨s, by omega, by omega⟩

end DegreeBounds

namespace Challenge_fbfcd99b

open SimpleGraph

-- Conjecture under test: (nontrivial) ⇒ sub_total_domination_number ≤ roman_domination_number
-- Both declarations refer to the same `Candidate`.
abbrev Candidate : Prop :=
    ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
      GraphCalc.IsNontrivialClass G → GraphCalc.HasSubTotalDominationNumber G → GraphCalc.subTotalDominationNumber G ≤ GraphCalc.romanDominationNumber G

theorem prove_fbfcd99b : Candidate := by
  intro V _ _ G _ _ h
  exact DegreeBounds.roman_bound G h

#print axioms prove_fbfcd99b

end Challenge_fbfcd99b


namespace Challenge_1bc2a7b5

open SimpleGraph

-- Conjecture under test: (nontrivial) ⇒ ((1/2) · sub_total_domination_number) ≤ slater
-- Both declarations refer to the same `Candidate`.
abbrev Candidate : Prop :=
    ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
      GraphCalc.IsNontrivialClass G → GraphCalc.HasSubTotalDominationNumber G → GraphCalc.subTotalDominationNumber G ≤ 2 * GraphCalc.slaterNumber G

theorem prove_1bc2a7b5 : Candidate := by
  intro V _ _ G _ _ h
  exact DegreeBounds.slater_bound G h

#print axioms prove_1bc2a7b5

end Challenge_1bc2a7b5


namespace Challenge_aa3292c1

open SimpleGraph

-- Conjecture under test: (nontrivial) ⇒ sub_total_domination_number ≤ (2 · slater)
-- Both declarations refer to the same `Candidate`.
abbrev Candidate : Prop :=
    ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
      GraphCalc.IsNontrivialClass G → GraphCalc.HasSubTotalDominationNumber G → GraphCalc.subTotalDominationNumber G ≤ 2 * GraphCalc.slaterNumber G

theorem prove_aa3292c1 : Candidate := by
  intro V _ _ G _ _ h
  exact DegreeBounds.slater_bound G h

#print axioms prove_aa3292c1

end Challenge_aa3292c1

#print axioms DegreeBounds.budget_iff

namespace DegreeBounds

open Finset SimpleGraph GraphCalc
variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices of degree at least two. -/
def hubs : Finset V := univ.filter (fun v => 2 ≤ G.degree v)

/-- The condition also permits isolated vertices and isolated edges. -/
def Separated : Prop :=
  ∀ u v : V, 2 ≤ G.degree u → 2 ≤ G.degree v → ¬ G.Adj u v

def HasUniversal : Prop := ∃ u : V, ∀ v : V, v ≠ u → G.Adj v u

omit [DecidableEq V] in
lemma hub_mem (v : V) : v ∈ hubs G ↔ 2 ≤ G.degree v := by
  simp [hubs]

/-- Every set has degree surplus at most that of all the hubs. -/
lemma surplus (s : Finset V) :
    (∑ v ∈ s, G.degree v) + (hubs G).card ≤ (∑ v ∈ hubs G, G.degree v) + s.card := by
  have point (v : V) :
      (if v ∈ s then G.degree v else 0) + (if v ∈ hubs G then 1 else 0) ≤
      (if v ∈ hubs G then G.degree v else 0) + (if v ∈ s then 1 else 0) := by
    simp only [hub_mem]
    split_ifs <;> omega
  have e := sum_le_sum (s := (univ : Finset V)) (fun v _ => point v)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    ← sum_filter, ← sum_filter] at e
  simpa using e

lemma roman_le {f : V → Fin 3} (hf : IsRomanDominatingFunction G f) :
    romanDominationNumber G ≤ romanWeight f := by
  unfold romanDominationNumber
  apply min_le_member
  exact mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hf⟩, rfl⟩

theorem separated_eq (h : HasSubTotalDominationNumber G) (sep : Separated G) :
    subTotalDominationNumber G = romanDominationNumber G := by
  let N := (hubs G).biUnion (fun u => G.neighborFinset u)
  have small : ∀ v ∈ N, G.degree v ≤ 1 := by
    intro v hv
    obtain ⟨u, hu, ha⟩ := mem_biUnion.mp hv
    exact Nat.le_of_not_gt (fun h2 => sep u v ((hub_mem G u).mp hu) h2
      ((G.mem_neighborFinset u v).mp ha))
  have sizeN : N.card = ∑ v ∈ hubs G, G.degree v := by
    have dis : (↑(hubs G) : Set V).PairwiseDisjoint (fun u => G.neighborFinset u) := by
      intro u hu w hw hne
      apply Finset.disjoint_left.mpr
      intro v hv hv'
      have hn : v ∈ N := mem_biUnion.mpr ⟨u, hu, hv⟩
      have lone : (G.neighborFinset v).card ≤ 1 := by
        rw [card_neighborFinset_eq_degree]
        exact small v hn
      apply hne
      exact card_le_one_iff.mp lone
        ((G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp hv).symm)
        ((G.mem_neighborFinset v w).mpr ((G.mem_neighborFinset w v).mp hv').symm)
    simpa only [card_neighborFinset_eq_degree] using Finset.card_biUnion dis
  let f : V → Fin 3 := fun v => if v ∈ hubs G then 2 else if v ∈ N then 0 else 1
  have valid : IsRomanDominatingFunction G f := by
    intro v hv
    have hN : v ∈ N := by
      by_contra hx
      by_cases hm : v ∈ hubs G <;> simp [f, hx, hm] at hv
    obtain ⟨u, hu, ha⟩ := mem_biUnion.mp hN
    exact ⟨u, ((G.mem_neighborFinset u v).mp ha).symm, by simp [f, hu]⟩
  have cost : romanWeight f + N.card = Fintype.card V + (hubs G).card := by
    have point (v : V) : (f v : ℕ) + (if v ∈ N then 1 else 0) =
        1 + (if v ∈ hubs G then 1 else 0) := by
      by_cases hv : v ∈ N
      · have nh : v ∉ hubs G := fun h' => (Nat.not_le_of_gt
          (show G.degree v < 2 from Nat.lt_succ_of_le (small v hv))) ((hub_mem G v).mp h')
        simp [f, hv, nh]
      · by_cases hh : v ∈ hubs G <;> simp [f, hv, hh]
    have e := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => point v)
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at e
    simpa [romanWeight] using e
  obtain ⟨s, _, hs⟩ := (budget_iff G h _).mp (le_refl _)
  have e := surplus G s
  apply le_antisymm (roman_bound G h)
  exact (roman_le G valid).trans (by omega)

lemma universal_eq (h : HasSubTotalDominationNumber G) (hn : 2 ≤ Fintype.card V)
    (hu : HasUniversal G) :
    subTotalDominationNumber G = romanDominationNumber G := by
  obtain ⟨u, hu⟩ := hu
  let f : V → Fin 3 := fun v => if v = u then 2 else 0
  have hf : IsRomanDominatingFunction G f := by
    intro v hv
    exact ⟨u, hu v (by intro e; simp [f, e] at hv), by simp [f]⟩
  have hw : romanWeight f = 2 := by simp [romanWeight, f, apply_ite Fin.val]
  apply le_antisymm (roman_bound G h)
  apply (roman_le G hf).trans
  rw [hw]
  by_contra hbad
  have hb : subTotalDominationNumber G ≤ 1 := by omega
  obtain ⟨s, hs, he⟩ := (budget_iff G h 1).mp hb
  rcases Nat.eq_zero_or_pos s.card with hz | hp
  · have es := card_eq_zero.mp hz
    simp [es] at he
    omega
  · obtain ⟨v, rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
    simp only [card_singleton, sum_singleton] at he
    have hd := G.degree_lt_card_verts v
    omega

/-- When every vertex misses a different vertex, a minimum Roman function
has at least two nonzero entries. An edge joining two hubs then saves one unit. -/
theorem strict_of_adjacent (h : HasSubTotalDominationNumber G)
    (hu : ¬ HasUniversal G) {u v : V} (ha : G.Adj u v)
    (du : 2 ≤ G.degree u) (dv : 2 ≤ G.degree v) :
    subTotalDominationNumber G < romanDominationNumber G := by
  let t := (univ.filter (IsRomanDominatingFunction G)).image romanWeight
  have ht : t.Nonempty := by
    have hc : IsRomanDominatingFunction G (fun _ => 2) :=
      fun _ e => False.elim ((by decide : (2 : Fin 3) ≠ 0) e)
    exact ⟨_, mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, hc⟩, rfl⟩⟩
  have hm : romanDominationNumber G ∈ t := min_mem_default t ht 0
  obtain ⟨f, hf, hw⟩ := mem_image.mp hm
  have valid := (mem_filter.mp hf).2
  let z := univ.filter (fun x => f x = 0)
  let s := univ.filter (fun x => f x = 2)
  let N := s.biUnion (fun w => G.neighborFinset w)
  have cov : z ⊆ N := by
    intro x hx
    obtain ⟨w, hw', h2⟩ := valid x (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, h2⟩,
      (G.mem_neighborFinset w x).mpr hw'.symm⟩
  have nh : N.card ≤ ∑ x ∈ s, G.degree x := by
    simpa only [card_neighborFinset_eq_degree] using
      (Finset.card_biUnion_le (s := s) (t := fun w => G.neighborFinset w))
  have hz := (card_le_card cov).trans nh
  have count : romanWeight f + z.card = Fintype.card V + s.card := by
    have pt (x : V) : (f x : ℕ) + (if f x = 0 then 1 else 0) =
        1 + (if f x = 2 then 1 else 0) := by
      generalize f x = q
      fin_cases q <;> decide
    have e := sum_congr (s₁ := (univ : Finset V)) rfl (fun x _ => pt x)
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter] at e
    simpa only [romanWeight, z, s, sum_const, smul_eq_mul, mul_one, card_univ] using e
  have slack : s.card + 2 ≤ romanWeight f := by
    let p := univ.filter (fun x => ¬ f x = 0)
    have cp : z.card + p.card = Fintype.card V := by
      exact card_filter_add_card_filter_not (s := univ) (fun x => f x = 0)
    by_contra bad
    have one : p.card ≤ 1 := by omega
    have nonzero (x : V) : ∃ w ∈ p, x = w ∨ G.Adj x w := by
      by_cases hx : f x = 0
      · obtain ⟨w, hax, hw2⟩ := valid x hx
        exact ⟨w, mem_filter.mpr ⟨mem_univ _, by rw [hw2]; decide⟩, Or.inr hax⟩
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, Or.inl rfl⟩
    obtain ⟨w, hp, _⟩ := nonzero u
    apply hu
    refine ⟨w, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := nonzero x
    have ey : y = w := card_le_one_iff.mp one hy hp
    rw [ey] at hxy
    exact hxy.resolve_left hx
  rw [← hw]
  suffices subTotalDominationNumber G ≤ romanWeight f - 1 by omega
  apply (budget_iff G h _).mpr
  have extra (w : V) (d : 2 ≤ G.degree w) (hws : w ∉ s) :
      (insert w s).card ≤ romanWeight f - 1 ∧ Fintype.card V + (insert w s).card ≤
      (∑ x ∈ insert w s, G.degree x) + (romanWeight f - 1) := by
    rw [card_insert_of_notMem hws, sum_insert hws]
    omega
  by_cases us : u ∈ s
  · by_cases vs : v ∈ s
    · have un : u ∈ N := mem_biUnion.mpr ⟨v, vs, (G.mem_neighborFinset v u).mpr ha.symm⟩
      have uz : u ∉ z := by
        have h2 := (mem_filter.mp us).2
        simp [z, h2]
      have more := (card_le_card (insert_subset un cov)).trans nh
      rw [card_insert_of_notMem uz] at more
      exact ⟨s, by omega, by omega⟩
    exact ⟨_, extra v dv vs⟩
  exact ⟨_, extra u du us⟩

/-- Exact equality classification, including graphs with isolated vertices. -/
theorem roman_equality_iff (hn : 2 ≤ Fintype.card V) (h : HasSubTotalDominationNumber G) :
    subTotalDominationNumber G = romanDominationNumber G ↔
      HasUniversal G ∨ Separated G := by
  constructor
  · intro eq
    by_cases hu : HasUniversal G
    · exact Or.inl hu
    exact Or.inr fun u v du dv ha => (strict_of_adjacent G h hu ha du dv).ne eq
  · rintro (hu | hs)
    · exact universal_eq G h hn hu
    · exact separated_eq G h hs

end DegreeBounds

#print axioms DegreeBounds.roman_equality_iff


/-!
GraphCalc single-color rainbow domination.
The upstream catalogue supplies these six statements in mathematical notation.
The Lean encoding below is local.
-/
open Finset SimpleGraph GraphCalc

namespace Rainbow
variable {V : Type} [Fintype V] {k : ℕ}

def blank (f : V → Option (Fin k)) := univ.filter (fun v => f v = none)
def colored (f : V → Option (Fin k)) := univ.filter (fun v => f v ≠ none)

def Valid (G : SimpleGraph V) (f : V → Option (Fin k)) : Prop :=
  ∀ v, f v = none → ∀ i : Fin k, ∃ w, G.Adj v w ∧ f w = some i

noncomputable def number (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {a : ℕ | ∃ f : V → Option (Fin k), Valid G f ∧ (colored f).card = a}

lemma partition_size (f : V → Option (Fin k)) :
    (blank f).card + (colored f).card = Fintype.card V := by
  simpa only [card_univ, blank, colored] using
    card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => f v = none)

variable (G : SimpleGraph V)

lemma optimal (p : 0 < k) :
    ∃ f : V → Option (Fin k), Valid G f ∧ (colored f).card = number G k := by
  refine Nat.sInf_mem (s := {a : ℕ | ∃ f : V → Option (Fin k), Valid G f ∧
    (colored f).card = a}) ?_
  let f : V → Option (Fin k) := fun _ => some ⟨0, p⟩
  refine ⟨(colored f).card, f, ?_, rfl⟩
  intro v hv
  cases hv

variable [DecidableRel G.Adj]
lemma blank_degree {f : V → Option (Fin k)} (hf : Valid G f) {v : V}
    (hv : v ∈ blank f) : k ≤ G.degree v := by
  choose w hw hc using hf v (mem_filter.mp hv).2
  let g : Fin k → ↥(G.neighborFinset v) :=
    fun i => ⟨w i, (G.mem_neighborFinset v _).mpr (hw i)⟩
  have hi : Function.Injective g := by
    intro i j h
    have he : w i = w j := congrArg Subtype.val h
    exact Option.some.inj ((hc i).symm.trans ((congrArg f he).trans (hc j)))
  simpa only [Fintype.card_fin, Fintype.card_coe, card_neighborFinset_eq_degree]
    using Fintype.card_le_of_injective g hi

lemma demand {f : V → Option (Fin k)} (hf : Valid G f) :
    k * (blank f).card ≤ ∑ v ∈ colored f, G.degree v := by
  classical
  let fiber (i : Fin k) := (colored f).filter (fun v => f v = some i)
  have cover (i : Fin k) : (blank f).card ≤ ∑ v ∈ fiber i, G.degree v := by
    have sub : blank f ⊆ (fiber i).biUnion (fun v => G.neighborFinset v) := by
      intro v hv
      obtain ⟨w, hw, hc⟩ := hf v (mem_filter.mp hv).2 i
      have hw' : w ∈ colored f := mem_filter.mpr ⟨mem_univ _, by simp [hc]⟩
      exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨hw', hc⟩,
        (G.mem_neighborFinset _ _).mpr hw.symm⟩
    simpa only [card_neighborFinset_eq_degree] using (card_le_card sub).trans card_biUnion_le
  calc
    _ = ∑ _i : Fin k, (blank f).card := by simp
    _ ≤ ∑ i : Fin k, ∑ v ∈ fiber i, G.degree v := sum_le_sum (fun i _ => cover i)
    _ = _ := by
      simp only [fiber, sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro v hv
      cases he : f v with
      | none => exact False.elim ((mem_filter.mp hv).2 he)
      | some i => simp

variable [DecidableEq V]
theorem two_bound (h : HasSubTotalDominationNumber G) :
    subTotalDominationNumber G ≤ number G 2 := by
  obtain ⟨f, hf, hw⟩ := optimal G (by decide : 0 < 2)
  have hn := partition_size f
  rw [← hw]
  apply (DegreeBounds.budget_iff G h _).mpr
  by_cases hc : (colored f).card ≤ (blank f).card
  · have hd := demand G hf
    exact ⟨colored f, le_rfl, by omega⟩
  · have hd : 2 * (blank f).card ≤ ∑ v ∈ blank f, G.degree v := by
      calc
        _ = ∑ _v ∈ blank f, 2 := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum (fun _ hv => blank_degree G hf hv)
    exact ⟨blank f, by omega, by omega⟩

end Rainbow

#print axioms Rainbow.two_bound

open GraphCalc
namespace Rainbow
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- AutoGraphForge catalogue line 293. -/
theorem prove_1fb923b2 :
    IsNontrivialClass G → IsClawFreeClass G →
    HasSubTotalDominationNumber G → subTotalDominationNumber G ≤ number G 2 :=
  fun _ _ h => two_bound G h

/-- AutoGraphForge catalogue line 439. -/
theorem prove_71887345 :
    IsNontrivialClass G → IsTriangleFreeClass G →
    HasSubTotalDominationNumber G → subTotalDominationNumber G ≤ number G 2 :=
  fun _ _ h => two_bound G h

/-- AutoGraphForge catalogue line 467. -/
theorem prove_9d21c2a0 :
    IsNontrivialClass G → IsSubcubicClass G →
    HasSubTotalDominationNumber G → subTotalDominationNumber G ≤ number G 2 :=
  fun _ _ h => two_bound G h

/-- AutoGraphForge catalogue line 577. -/
theorem prove_0ca42355 :
    IsNontrivialClass G → IsBipartiteClass G → IsCographClass G →
    HasSubTotalDominationNumber G → subTotalDominationNumber G ≤ number G 2 :=
  fun _ _ _ h => two_bound G h

/-- AutoGraphForge catalogue line 609. -/
theorem prove_be32430e :
    IsNontrivialClass G → IsRegularClass G →
    HasSubTotalDominationNumber G → subTotalDominationNumber G ≤ number G 2 :=
  fun _ _ h => two_bound G h

end Rainbow

#print axioms Rainbow.prove_1fb923b2
#print axioms Rainbow.prove_71887345
#print axioms Rainbow.prove_9d21c2a0
#print axioms Rainbow.prove_0ca42355
#print axioms Rainbow.prove_be32430e


open Finset GraphCalc SimpleGraph
namespace Rainbow
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma sum_lower (s : Finset V) (r : ℕ) (h : ∀ v ∈ s, r ≤ G.degree v) :
    r * s.card ≤ ∑ v ∈ s, G.degree v := by
  calc
    _ = ∑ _v ∈ s, r := by simp [Nat.mul_comm]
    _ ≤ _ := sum_le_sum h

/-- Replacement for row 766. Split the colored set in two and pad each part
with blank vertices, which must have degree at least four. -/
theorem eulerian_bound (hn : IsNontrivialClass G) (he : IsEulerianClass G) :
    subTotalDominationNumber G ≤ (7 * number G 3 + 11) / 12 := by
  change 2 ≤ Fintype.card V at hn
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have d2 (v : V) : 2 ≤ G.degree v := by
    have hp := he.1.preconnected.degree_pos_of_nontrivial v
    have hq := he.2 v
    omega
  have defined : HasSubTotalDominationNumber G := by
    have a := sum_lower G univ 2 (fun v _ => d2 v)
    have b := DegreeBounds.sum_le_largest G univ
    rw [card_univ] at a b
    unfold HasSubTotalDominationNumber
    omega
  obtain ⟨f, hf, hw⟩ := optimal G (by decide : 0 < 3)
  let C := colored f
  let U := blank f
  let t := (7 * C.card + 11) / 12
  rw [← hw]
  change subTotalDominationNumber G ≤ t
  have counts : U.card + C.card = Fintype.card V := partition_size f
  have sizes : 7 * C.card ≤ 12 * t ∧ t ≤ C.card := by unfold t; omega
  have d4 (v : V) (hv : v ∈ U) : 4 ≤ G.degree v := by
    have a := blank_degree G hf hv
    have b := he.2 v
    omega
  have dis : Disjoint C U := by
    exact disjoint_left.mpr (fun _ hc hu => (mem_filter.mp hc).2 (mem_filter.mp hu).2)
  by_contra h
  have small (s : Finset V) (hs : s.card = t) :
      ∑ v ∈ s, G.degree v < Fintype.card V := by
    by_contra hh
    exact h ((DegreeBounds.budget_iff G defined _).mpr ⟨s, hs.le, by omega⟩)
  by_cases hu : t ≤ U.card
  · have pad (s : Finset V) (hs : s ⊆ C) (hs' : s.card ≤ t) :
        (∑ v ∈ s, G.degree v) + 4 * (t - s.card) < Fintype.card V := by
      obtain ⟨a, ha, ea⟩ := exists_subset_card_eq (s := U) (n := t - s.card) (by omega)
      have hd : Disjoint s a := dis.mono hs ha
      have b := small (s ∪ a) (by rw [card_union_of_disjoint hd]; omega)
      rw [sum_union hd] at b
      have da := sum_lower G a 4 (fun v hv => d4 v (ha hv))
      omega
    have ord : 4 * t < Fintype.card V := by
      simpa using pad ∅ (empty_subset _) (by simp)
    obtain ⟨s, hs, es⟩ := exists_subset_card_eq sizes.2
    have b := pad s hs es.le
    have c := pad (C \ s) sdiff_subset (by rw [card_sdiff_of_subset hs]; omega)
    have e : (∑ v ∈ C \ s, G.degree v) + ∑ v ∈ s, G.degree v = ∑ v ∈ C, G.degree v :=
      sum_sdiff hs
    have a : 3 * U.card ≤ ∑ v ∈ C, G.degree v := demand G hf
    rw [card_sdiff_of_subset hs] at c
    omega
  · obtain ⟨s, hs, es⟩ := exists_subset_card_eq (s := C) (n := t - U.card) (by omega)
    have hd : Disjoint s U := dis.mono_left hs
    have b := small (s ∪ U) (by rw [card_union_of_disjoint hd]; omega)
    rw [sum_union hd] at b
    have a := sum_lower G U 4 d4
    have c := sum_lower G s 2 (fun v _ => d2 v)
    omega

end Rainbow
#print axioms Rainbow.eulerian_bound


open Finset SimpleGraph GraphCalc
namespace Rainbow

/-- AutoGraphForge 4a1ef32d, normalized catalogue line 766. -/
def Row766 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsNontrivialClass G → IsEulerianClass G → HasSubTotalDominationNumber G →
    2 * subTotalDominationNumber G - 1 ≤ number G 3

namespace Witness

/-- Two copies of K(3,4), with their larger parts joined by a matching. -/
def edge (x y : Fin 14) : Prop :=
  (x.val / 7 = y.val / 7 ∧ ((x.val % 7 < 3 ∧ 3 ≤ y.val % 7) ∨
    (y.val % 7 < 3 ∧ 3 ≤ x.val % 7))) ∨
  (x.val / 7 ≠ y.val / 7 ∧ x.val % 7 = y.val % 7 ∧ 3 ≤ x.val % 7)

instance : DecidableRel edge := fun x y => by unfold edge; infer_instance

def graph : SimpleGraph (Fin 14) where
  Adj := edge
  symm := ⟨by intro x y h; unfold edge at *; omega⟩
  loopless := ⟨by intro x h; unfold edge at h; omega⟩

instance : DecidableRel graph.Adj := fun x y => inferInstanceAs (Decidable (edge x y))

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem degree_four : ∀ v, graph.degree v = 4 := by
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  decide +kernel

theorem connected : graph.Connected := by
  have step : ∀ {x y}, edge x y → graph.Reachable x y :=
    fun h => SimpleGraph.Adj.reachable (G := graph) h
  have cert : ∀ x : Fin 14, x = 0 ∨ edge 0 x ∨ (edge 0 3 ∧ edge 3 x) ∨
      (edge 0 3 ∧ edge 3 10 ∧ edge 10 x) ∨
      (edge 0 ⟨x.val - 7, by omega⟩ ∧ edge ⟨x.val - 7, by omega⟩ x) := by
    decide +kernel
  refine (connected_iff_exists_forall_reachable graph).mpr ⟨0, fun x => ?_⟩
  rcases cert x with rfl | a | ⟨a,b⟩ | ⟨a,b,c⟩ | ⟨a,b⟩
  · exact Reachable.rfl
  · exact step a
  · exact (step a).trans (step b)
  · exact (step a).trans ((step b).trans (step c))
  · exact (step a).trans (step b)

theorem eulerian : IsEulerianClass graph :=
  ⟨connected, fun v => by rw [degree_four]⟩

theorem top_sum (k : ℕ) (hk : k ≤ 14) : largestDegreeSum graph k = k * 4 := by
  obtain ⟨s, hs, he⟩ := DegreeBounds.largest_witness graph k (by simpa using hk)
  rw [← he]
  simp [degree_four, hs]

theorem defined : HasSubTotalDominationNumber graph := by
  unfold HasSubTotalDominationNumber
  rw [Fintype.card_fin, top_sum _ le_rfl]
  decide

theorem threshold : subTotalDominationNumber graph = 4 := by
  apply Nat.le_antisymm
  · obtain ⟨s, hs, he⟩ := DegreeBounds.largest_witness graph 4 (by simp)
    refine (DegreeBounds.budget_iff graph defined 4).mpr ⟨s, hs.le, ?_⟩
    rw [hs, he, Fintype.card_fin, top_sum 4 (by decide)]
    decide
  · obtain ⟨s, hs, he⟩ := (DegreeBounds.budget_iff graph defined _).mp le_rfl
    simp [degree_four] at he
    omega

def paint (v : Fin 14) : Option (Fin 3) :=
  if h : v.val % 7 < 3 then some ⟨v.val % 7, h⟩ else none

theorem paint_valid : Valid graph paint := by
  unfold Valid
  decide +kernel

theorem paint_size : (colored paint).card = 6 := by decide +kernel

theorem optimum : number graph 3 = 6 := by
  apply Nat.le_antisymm
  · exact Nat.sInf_le (s := {a : ℕ | ∃ f : Fin 14 → Option (Fin 3),
      Valid graph f ∧ (colored f).card = a}) ⟨paint, paint_valid, paint_size⟩
  · obtain ⟨f, hf, hw⟩ := optimal graph (by decide : 0 < 3)
    have hd := demand graph hf
    have hn := partition_size f
    simp [degree_four] at hd
    rw [Fintype.card_fin] at hn
    omega

end Witness

open Witness in
theorem refute_4a1ef32d : ¬ Row766 := by
  intro h
  have bad := h graph (by simp [IsNontrivialClass, order]) eulerian defined
  rw [threshold, optimum] at bad
  omega

end Rainbow

#print axioms Rainbow.Witness.eulerian
#print axioms Rainbow.Witness.threshold
#print axioms Rainbow.Witness.optimum
#print axioms Rainbow.refute_4a1ef32d
