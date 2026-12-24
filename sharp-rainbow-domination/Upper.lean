import GraphProofs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Upper bounds, for every number k of colors, on connected graphs with all degrees even.
`s` is the sub-total domination number, `c k` the least number of colored vertices.

  s ≤ ⌈3 c₁ / 2⌉,  s ≤ c₂,  s ≤ ⌈7 c₃ / 12⌉,  s ≤ ⌈c_k / 2⌉ for k ≥ 4.

Proof: either some blanks alone, or the best colored vertices alone, already reach the order.
-/

open Finset SimpleGraph GraphCalc
namespace Sharp
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
/-- Averaging: some j-subset of C carries at least its share of the total weight. -/
lemma share (w : V → ℕ) (C : Finset V) (j : ℕ) (hj : j ≤ C.card) :
    ∃ A ⊆ C, A.card = j ∧ j * ∑ v ∈ C, w v ≤ C.card * ∑ v ∈ A, w v := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  induction d generalizing j with
  | zero => exact ⟨C, subset_rfl, by omega, by rw [hd]; simp⟩
  | succ d ih =>
    obtain ⟨A, hA, hc, hs⟩ := ih (j + 1) (by omega) (by omega)
    have hne : A.Nonempty := card_pos.mp (by omega)
    obtain ⟨v, hv, hmin⟩ := exists_min_image A w hne
    have low : (j + 1) * w v ≤ ∑ x ∈ A, w x := by
      rw [← hc, ← smul_eq_mul]
      exact card_nsmul_le_sum A w (w v) hmin
    have split : w v + ∑ x ∈ A.erase v, w x = ∑ x ∈ A, w x := add_sum_erase A w hv
    refine ⟨A.erase v, (erase_subset v A).trans hA, by rw [card_erase_of_mem hv]; omega, ?_⟩
    generalize (∑ x ∈ A.erase v, w x) = r at *
    generalize (∑ x ∈ A, w x) = a at *
    generalize (∑ x ∈ C, w x) = t at *
    generalize C.card = c at *
    have key : (j + 1) * (j * t) ≤ (j + 1) * (c * r) := by
      have h1 : j * ((j + 1) * t) ≤ j * (c * a) := Nat.mul_le_mul_left j hs
      have h2 : c * ((j + 1) * w v) ≤ c * a := Nat.mul_le_mul_left c low
      have h3 : j * a ≤ (j + 1) * r := by nlinarith
      nlinarith [Nat.mul_le_mul_left c h3]
    exact Nat.le_of_mul_le_mul_left key (by omega)

lemma reach (h : HasSubTotalDominationNumber G) (A : Finset V) (t : ℕ) (hA : A.card ≤ t)
    (hs : Fintype.card V ≤ ∑ v ∈ A, G.degree v) : subTotalDominationNumber G ≤ t :=
  (DegreeBounds.budget_iff G h t).mpr ⟨A, hA, by omega⟩

lemma two_le (hn : IsNontrivialClass G) (he : IsEulerianClass G) (v : V) : 2 ≤ G.degree v := by
  change 2 ≤ Fintype.card V at hn
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have hp := he.1.preconnected.degree_pos_of_nontrivial v
  have hq := he.2 v
  omega

lemma defined (hn : IsNontrivialClass G) (he : IsEulerianClass G) :
    HasSubTotalDominationNumber G := by
  have a := Rainbow.sum_lower G univ 2 (fun v _ => two_le G hn he v)
  have b := DegreeBounds.sum_le_largest G univ
  rw [card_univ] at a b
  unfold HasSubTotalDominationNumber
  omega

/-- The engine. Blanks have degree at least e, and t is large enough in three senses. -/
theorem engine (hn : IsNontrivialClass G) (he : IsEulerianClass G) {k : ℕ}
    (f : V → Option (Fin k)) (hf : Rainbow.Valid G f) (e t : ℕ)
    (hdeg : ∀ v ∈ Rainbow.blank f, e ≤ G.degree v)
    (hmix : (Rainbow.colored f).card + (3 - e) * t ≤ 2 * t)
    (hbig : (Rainbow.colored f).card * (e + k) ≤ t * (k * e)) (he2 : 2 ≤ e) (kpos : 0 < k) :
    subTotalDominationNumber G ≤ t := by
  have def' := defined G hn he
  have counts := Rainbow.partition_size f
  have dem := Rainbow.demand G hf
  set C := Rainbow.colored f with hC
  set U := Rainbow.blank f with hU
  have d2 := two_le G hn he
  have cpos : 0 < C.card := by
    by_contra h0
    have e0 : C = ∅ := card_eq_zero.mp (by omega)
    rw [e0, sum_empty] at dem
    rw [e0, card_empty] at counts
    have u0 : U.card ≤ k * U.card := Nat.le_mul_of_pos_left _ kpos
    change 2 ≤ Fintype.card V at hn
    omega
  by_cases hu : U.card < t
  · -- all blanks, then colored vertices
    by_cases hbig' : Fintype.card V ≤ t
    · refine reach G def' univ t (by simpa using hbig') ?_
      have a := Rainbow.sum_lower G univ 2 (fun v _ => d2 v)
      rw [card_univ] at a
      omega
    · obtain ⟨A, hA, hcA⟩ := exists_subset_card_eq (s := C) (n := t - U.card) (by omega)
      have dis : Disjoint A U := by
        refine disjoint_left.mpr (fun v hv hv' => ?_)
        exact (mem_filter.mp (hA hv)).2 (mem_filter.mp hv').2
      refine reach G def' (A ∪ U) t (by rw [card_union_of_disjoint dis]; omega) ?_
      rw [sum_union dis]
      have a := Rainbow.sum_lower G U e hdeg
      have b := Rainbow.sum_lower G A 2 (fun v _ => d2 v)
      rcases (by omega : e = 2 ∨ 3 ≤ e) with rfl | h3
      · omega
      · have : 3 * U.card ≤ e * U.card := Nat.mul_le_mul_right _ h3
        have z : 3 - e = 0 := by omega
        rw [z] at hmix
        omega
  · rw [not_lt] at hu
    by_cases hb : Fintype.card V ≤ e * t
    · -- blanks alone
      obtain ⟨A, hA, hcA⟩ := exists_subset_card_eq (s := U) (n := t) hu
      refine reach G def' A t hcA.le ?_
      have a := Rainbow.sum_lower G A e (fun v hv => hdeg v (hA hv))
      rw [hcA] at a
      omega
    · -- best colored vertices alone
      rw [not_le] at hb
      by_cases htc : t ≤ C.card
      · obtain ⟨A, hA, hcA, hs⟩ := share (fun v => G.degree v) C t htc
        refine reach G def' A t hcA.le ?_
        by_contra hlt
        rw [not_le] at hlt
        generalize (∑ v ∈ A, G.degree v) = r at *
        generalize (∑ v ∈ C, G.degree v) = q at *
        generalize U.card = u at *
        generalize C.card = c at *
        generalize Fintype.card V = n at *
        have h1 : t * (k * u) ≤ c * r := (Nat.mul_le_mul_left t dem).trans hs
        have h2 : c * r < c * (u + c) := Nat.mul_lt_mul_of_pos_left (by omega) cpos
        have h3 : c * (e + k) * u ≤ t * (k * e) * u := Nat.mul_le_mul_right u hbig
        have h4 : e * (t * (k * u)) < e * (c * (u + c)) :=
          Nat.mul_lt_mul_of_pos_left (h1.trans_lt h2) (by omega)
        have h5 : c * (k * u) < c * (e * c) := by nlinarith
        have h6 : k * u < e * c := Nat.lt_of_mul_lt_mul_left h5
        have h7 : k * (e * t) < k * (u + c) := Nat.mul_lt_mul_of_pos_left (by omega) kpos
        nlinarith
      · -- more budget than colored vertices: then t colored-or-blank vertices exceed the order
        rw [not_le] at htc
        obtain ⟨A, hA, hcA⟩ := exists_subset_card_eq (s := U) (n := t - C.card) (by omega)
        have dis : Disjoint C A := by
          refine disjoint_left.mpr (fun v hv hv' => ?_)
          exact (mem_filter.mp hv).2 (mem_filter.mp (hA hv')).2
        refine reach G def' (C ∪ A) t (by rw [card_union_of_disjoint dis]; omega) ?_
        rw [sum_union dis]
        have a : U.card ≤ k * U.card := Nat.le_mul_of_pos_left _ kpos
        have b := Rainbow.sum_lower G A e (fun v hv => hdeg v (hA hv))
        rw [hcA] at b
        rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | k2
        · obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_lt htc
          have y : t - C.card = x + 1 := by omega
          rw [y] at b
          rw [hx] at hbig
          generalize C.card = c at *
          have z : c ≤ e * (x + 1) := by nlinarith
          omega
        · have a2 : 2 * U.card ≤ k * U.card := Nat.mul_le_mul_right _ k2
          omega

lemma even_lift (he : IsEulerianClass G) {v : V} {m : ℕ} (h : 2 * m - 1 ≤ G.degree v) :
    2 * m ≤ G.degree v := by
  have := he.2 v
  omega

theorem one_color (hn : IsNontrivialClass G) (he : IsEulerianClass G) :
    subTotalDominationNumber G ≤ (3 * Rainbow.number G 1 + 1) / 2 := by
  obtain ⟨f, hf, hw⟩ := Rainbow.optimal G (by decide : 0 < 1)
  rw [← hw]
  exact engine G hn he f hf 2 _ (fun v _ => two_le G hn he v) (by omega) (by omega) le_rfl (by decide)

theorem two_colors (hn : IsNontrivialClass G) (he : IsEulerianClass G) :
    subTotalDominationNumber G ≤ Rainbow.number G 2 :=
  Rainbow.two_bound G (defined G hn he)

theorem three_colors (hn : IsNontrivialClass G) (he : IsEulerianClass G) :
    subTotalDominationNumber G ≤ (7 * Rainbow.number G 3 + 11) / 12 := by
  obtain ⟨f, hf, hw⟩ := Rainbow.optimal G (by decide : 0 < 3)
  rw [← hw]
  exact engine G hn he f hf 4 _
    (fun v hv => even_lift G he (m := 2) (Rainbow.blank_degree G hf hv)) (by omega) (by omega)
    (by decide) (by decide)

theorem many_colors {k : ℕ} (hk : 4 ≤ k) (hn : IsNontrivialClass G) (he : IsEulerianClass G) :
    subTotalDominationNumber G ≤ (Rainbow.number G k + 1) / 2 := by
  obtain ⟨f, hf, hw⟩ := Rainbow.optimal G (by omega : 0 < k)
  rw [← hw]
  refine engine G hn he f hf k _ (fun v hv => Rainbow.blank_degree G hf hv) ?_ ?_ (by omega) (by omega)
  · have z : 3 - k = 0 := by omega
    rw [z]; omega
  · generalize (Rainbow.colored f).card = c
    have h : c ≤ 2 * ((c + 1) / 2) := by omega
    generalize (c + 1) / 2 = t at *
    nlinarith [Nat.mul_le_mul h (Nat.mul_le_mul hk (le_refl k)), Nat.mul_le_mul_right (k * k) h,
      Nat.mul_le_mul_left c hk, Nat.mul_le_mul_left (c * k) hk]

/-- The smallest possible counterexample to AutoGraphForge 4a1ef32d has 13 vertices. -/
theorem counterexample_order (hn : IsNontrivialClass G) (he : IsEulerianClass G)
    (bad : Rainbow.number G 3 + 1 < 2 * subTotalDominationNumber G) : 13 ≤ Fintype.card V := by
  have def' := defined G hn he
  have d2 := two_le G hn he
  obtain ⟨f, hf, hw⟩ := Rainbow.optimal G (by decide : 0 < 3)
  rw [← hw] at bad
  have counts := Rainbow.partition_size f
  set C := Rainbow.colored f with hC
  set U := Rainbow.blank f with hU
  generalize hs : subTotalDominationNumber G = s at *
  have small (A : Finset V) (hA : A.card ≤ s - 1) : ∑ v ∈ A, G.degree v < Fintype.card V := by
    by_contra h
    have := reach G def' A (s - 1) hA (by omega)
    omega
  have d4 (v : V) (hv : v ∈ U) : 4 ≤ G.degree v :=
    even_lift G he (m := 2) (Rainbow.blank_degree G hf hv)
  have many : s ≤ U.card := by
    by_contra h
    obtain ⟨A, hA, hcA⟩ := exists_subset_card_eq (s := C) (n := min C.card (s - 1 - U.card))
      (min_le_left _ _)
    have dis : Disjoint A U := disjoint_left.mpr
      (fun v hv hv' => (mem_filter.mp (hA hv)).2 (mem_filter.mp hv').2)
    have a := small (A ∪ U) (by rw [card_union_of_disjoint dis]; omega)
    rw [sum_union dis] at a
    have b := Rainbow.sum_lower G U 4 d4
    have c := Rainbow.sum_lower G A 2 (fun v _ => d2 v)
    omega
  have quad : 4 * (s - 1) < Fintype.card V := by
    obtain ⟨A, hA, hcA⟩ := exists_subset_card_eq (s := U) (n := s - 1) (by omega)
    have a := small A hcA.le
    have b := Rainbow.sum_lower G A 4 (fun v hv => d4 v (hA hv))
    omega
  by_contra hsmall
  have s3 : s ≤ 3 := by omega
  -- every color is used, and each color class dominates the blanks
  let cls (i : Fin 3) := univ.filter (fun v => f v = some i)
  have cover (i : Fin 3) : U.card ≤ ∑ v ∈ cls i, G.degree v := by
    have sub : U ⊆ (cls i).biUnion (fun v => G.neighborFinset v) := by
      intro v hv
      obtain ⟨w, hw, hc⟩ := hf v (mem_filter.mp hv).2 i
      exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hc⟩,
        (G.mem_neighborFinset _ _).mpr hw.symm⟩
    simpa only [card_neighborFinset_eq_degree] using (card_le_card sub).trans card_biUnion_le
  have dij {i j : Fin 3} (h : i ≠ j) : Disjoint (cls i) (cls j) := disjoint_left.mpr
    (fun v hi hj => h (Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)))
  have pos (i : Fin 3) : 0 < (cls i).card := by
    by_contra h
    have e : cls i = ∅ := card_eq_zero.mp (by omega)
    have := cover i
    rw [e, sum_empty] at this
    omega
  have total : (cls 0).card + (cls 1).card + (cls 2).card ≤ C.card := by
    rw [← card_union_of_disjoint (dij (by decide)),
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨dij (by decide), dij (by decide)⟩)]
    apply card_le_card
    intro v hv
    simp only [mem_union, cls, mem_filter, mem_univ, true_and] at hv
    refine mem_filter.mpr ⟨mem_univ _, fun h => ?_⟩
    rw [h] at hv
    simp at hv
  have p0 := pos 0
  have p1 := pos 1
  have p2 := pos 2
  have s3' : 3 ≤ s := by omega
  have pair {i j : Fin 3} (h : i ≠ j) (hi : (cls i).card = 1) (hj : (cls j).card = 1) : False := by
    have a := small (cls i ∪ cls j) (by rw [card_union_of_disjoint (dij h)]; omega)
    rw [sum_union (dij h)] at a
    have := cover i
    have := cover j
    omega
  by_cases h0 : (cls 0).card = 1
  · by_cases h1 : (cls 1).card = 1
    · exact pair (by decide) h0 h1
    · exact pair (by decide : (0 : Fin 3) ≠ 2) h0 (by omega)
  · exact pair (by decide : (1 : Fin 3) ≠ 2) (by omega) (by omega)

end Sharp

#print axioms Sharp.one_color
#print axioms Sharp.two_colors
#print axioms Sharp.three_colors
#print axioms Sharp.many_colors
#print axioms Sharp.counterexample_order
