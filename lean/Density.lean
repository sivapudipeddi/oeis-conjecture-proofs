/-
The Khan-Shparlinski-Yankov conjecture (2008) for the convex hull of modular inverses,
in full: for almost all n,

    v(n) = 2 (tau(n-1) - 1)   (mod 4),

where v(n) is the number of corners of the convex hull of the points (x, y) with
1 <= x, y <= n-1 and x y = 1 (mod n) (OEIS A403031), and tau counts divisors.
"Almost all n" means: the exceptional n form a set of natural density 0.

`Hull.theorem3_step1` (file Hull.lean) shows that the congruence holds at every n >= 3 for
which -1 is not a square modulo n.  This file adds the missing part:

  Part 1  the sum of 1/p over the primes p = 3 (mod 4) diverges (elementary proof)
  Part 2  the integers with no prime factor p = 3 (mod 4) have density 0
  Part 3  the n for which -1 is a square modulo n have density 0; the conjecture
-/
import Hull
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter Topology Finset

namespace HullDensity

/-! ## Part 1: the reciprocals of the primes `p ≡ 3 (mod 4)`

The sum of `1/p` over the primes `p ≡ 3 (mod 4)` diverges.  The proof is elementary: if it
converged, the numbers `4 K m + 2 K + 1`, which are all `≡ 3 (mod 4)` and prime to `K`, could not
all have a prime factor `p ≡ 3 (mod 4)`. -/

/-- `1/p` if `p` is a prime with `p ≡ 3 (mod 4)`, and `0` otherwise. -/
noncomputable def g (n : ℕ) : ℝ := if n.Prime ∧ n % 4 = 3 then (n : ℝ)⁻¹ else 0

lemma g_nonneg (n : ℕ) : 0 ≤ g n := by
  unfold g
  split_ifs <;> positivity

/-- A number `≡ 3 (mod 4)` has a prime factor `≡ 3 (mod 4)`. -/
lemma exists_prime_factor (n : ℕ) : n % 4 = 3 → ∃ p, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨p, hp, a, rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases hp3 : p % 4 = 3
    · exact ⟨p, hp, hp3, dvd_mul_right _ _⟩
    · have ha : a % 4 = 3 := by
        have h := Nat.mul_mod p a 4
        rw [hn] at h
        have h1 : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
        have h2 : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
        generalize p % 4 = r at *
        generalize a % 4 = s at *
        interval_cases r <;> interval_cases s <;> omega
      have ha0 : 0 < a := by omega
      have hlt : a < p * a := by nlinarith [hp.two_le]
      obtain ⟨q, hq, hq3, hqa⟩ := ih a hlt ha
      exact ⟨q, hq, hq3, hqa.trans (dvd_mul_left _ _)⟩

/-- Among `m = 0, 1, ..., N-1`, at most `N/p + 1` give a multiple `b m + c` of the prime `p`,
if `p` does not divide `b`. -/
lemma card_multiples {p b : ℕ} (hp : p.Prime) (hb : ¬ p ∣ b) (c N : ℕ) :
    (#{m ∈ range N | p ∣ b * m + c} : ℝ) ≤ N / p + 1 := by
  rcases Finset.eq_empty_or_nonempty {m ∈ range N | p ∣ b * m + c} with he | ⟨m₀, hm₀⟩
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  have hsub : {m ∈ range N | p ∣ b * m + c} ⊆ {m ∈ range N | m ≡ m₀ [MOD p]} := by
    intro m hm
    rw [mem_filter] at hm hm₀ ⊢
    refine ⟨hm.1, ?_⟩
    have h1 : b * m + c ≡ b * m₀ + c [MOD p] :=
      ((Nat.modEq_zero_iff_dvd).2 hm.2).trans ((Nat.modEq_zero_iff_dvd).2 hm₀.2).symm
    exact Nat.ModEq.cancel_left_of_coprime ((hp.coprime_iff_not_dvd).2 hb)
      (Nat.ModEq.add_right_cancel' c h1)
  have hcount : #{m ∈ range N | m ≡ m₀ [MOD p]} ≤ N / p + 1 := by
    rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hp.pos]
    split_ifs <;> omega
  calc (#{m ∈ range N | p ∣ b * m + c} : ℝ) ≤ ((N / p + 1 : ℕ) : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans hcount
    _ ≤ N / p + 1 := by
        push_cast
        gcongr
        exact Nat.cast_div_le

/-- If the sum converges, its tails are small: there is `z` such that every finite set of
numbers `≥ z` contributes less than `ε`. -/
lemma small_tail (hg : Summable g) {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℕ, ∀ t : Finset ℕ, (∀ n ∈ t, z ≤ n) → ∑ n ∈ t, g n < ε := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hg ε hε
  refine ⟨s.sup id + 1, fun t ht => ?_⟩
  have hdisj : Disjoint t s := by
    rw [disjoint_left]
    intro n hn hns
    have h1 := ht n hn
    have h2 : n ≤ s.sup id := le_sup (f := id) hns
    omega
  exact lt_of_le_of_lt (le_abs_self _) (by simpa [Real.norm_eq_abs] using hs t hdisj)

/-- The sum of `1/p` over the primes `p ≡ 3 (mod 4)` diverges. -/
theorem not_summable_g : ¬ Summable g := by
  intro hg
  obtain ⟨z, hz⟩ := small_tail hg (show (0 : ℝ) < 1 / 4 by norm_num)
  -- `K` is the product of the primes `p ≡ 3 (mod 4)` below `z`
  set S : Finset ℕ := (range z).filter fun p => p.Prime ∧ p % 4 = 3 with hS
  set K : ℕ := ∏ p ∈ S, p with hK
  have hKpos : 0 < K := prod_pos fun p hp => (mem_filter.1 hp).2.1.pos
  have hKodd : K % 2 = 1 := by
    rw [← Nat.odd_iff, hK]
    refine Finset.prod_induction _ (fun n => Odd n) (fun a b => Odd.mul) odd_one fun p hp => ?_
    rw [Nat.odd_iff]
    have := (mem_filter.1 hp).2.2
    omega
  have hKR : (0 : ℝ) < K := by exact_mod_cast hKpos
  obtain ⟨M, hM⟩ := small_tail hg (show (0 : ℝ) < 1 / (16 * K) by positivity)
  -- choose `N` large
  set N : ℕ := 2 * M + 2 with hN
  set B : ℕ := 4 * K * N + 2 * K + 2 with hB
  -- the primes `p ≡ 3 (mod 4)` with `z ≤ p < B`
  set Q : Finset ℕ := (range B).filter fun p => z ≤ p ∧ p.Prime ∧ p % 4 = 3 with hQ
  -- every number `4 K m + (2 K + 1)` with `m < N` is a multiple of one of them
  have hcover : range N ⊆ Q.biUnion fun p => {m ∈ range N | p ∣ 4 * K * m + (2 * K + 1)} := by
    intro m hm
    have hmN : m < N := mem_range.1 hm
    have h3 : (4 * K * m + (2 * K + 1)) % 4 = 3 := by
      have : (4 * K * m + (2 * K + 1)) = 4 * (K * m) + (2 * K + 1) := by ring
      omega
    obtain ⟨p, hp, hp3, hpd⟩ := exists_prime_factor _ h3
    rw [mem_biUnion]
    refine ⟨p, ?_, mem_filter.2 ⟨hm, hpd⟩⟩
    rw [hQ, mem_filter, mem_range]
    refine ⟨?_, ?_, hp, hp3⟩
    · have h1 := Nat.le_of_dvd (by omega) hpd
      have h2 : 4 * K * m ≤ 4 * K * N := Nat.mul_le_mul_left _ hmN.le
      omega
    · by_contra hlt
      have hpK : p ∣ K := dvd_prod_of_mem _ (mem_filter.2 ⟨mem_range.2 (by omega), hp, hp3⟩)
      have h1 : p ∣ 4 * K * m + 2 * K := by
        exact dvd_add ((hpK.mul_left 4).mul_right m) (hpK.mul_left 2)
      have h2 : p ∣ 1 := by
        have := (Nat.dvd_add_right h1).1 (by simpa [add_assoc] using hpd)
        exact this
      exact hp.one_lt.ne' (Nat.dvd_one.1 h2)
  have hQp : ∀ p ∈ Q, p.Prime ∧ p % 4 = 3 ∧ z ≤ p := fun p hp =>
    ⟨(mem_filter.1 hp).2.2.1, (mem_filter.1 hp).2.2.2, (mem_filter.1 hp).2.1⟩
  have hgQ : ∀ p ∈ Q, g p = (p : ℝ)⁻¹ := fun p hp => if_pos ⟨(hQp p hp).1, (hQp p hp).2.1⟩
  -- so `N` is at most the sum of `N/p + 1` over `Q`
  have h1 : (N : ℝ) ≤ N * ∑ p ∈ Q, g p + #Q := by
    calc (N : ℝ) = #(range N) := by rw [card_range]
      _ ≤ ∑ p ∈ Q, (#{m ∈ range N | p ∣ 4 * K * m + (2 * K + 1)} : ℝ) := by
          exact_mod_cast (card_le_card hcover).trans card_biUnion_le
      _ ≤ ∑ p ∈ Q, ((N : ℝ) * g p + 1) := by
          refine sum_le_sum fun p hp => ?_
          rw [hgQ p hp, ← div_eq_mul_inv]
          refine card_multiples (hQp p hp).1 (fun hd => ?_) _ _
          -- `p` is odd and `≥ z`, so it could only divide `4 K` by dividing `K`
          have hp' := hQp p hp
          rcases (hp'.1.dvd_mul).1 hd with h4 | hdK
          · have : p ∣ 2 := hp'.1.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4)
            have := Nat.le_of_dvd (by norm_num) this
            have := hp'.1.two_le
            omega
          · obtain ⟨q, hq, hpq⟩ := (hp'.1.prime.dvd_finsetProd_iff _).1 hdK
            have hq' := mem_filter.1 hq
            have := (Nat.prime_dvd_prime_iff_eq hp'.1 hq'.2.1).1 hpq
            have := mem_range.1 hq'.1
            omega
      _ = N * ∑ p ∈ Q, g p + #Q := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  have h2 : ∑ p ∈ Q, g p < 1 / 4 := hz Q fun p hp => (hQp p hp).2.2
  -- and `Q` has few elements, because most of them are `≥ M`
  have h3 : (#Q : ℝ) ≤ M + B * (1 / (16 * K)) := by
    have hsplit : #Q ≤ M + #(Q.filter fun p => M ≤ p) := by
      have : Q ⊆ range M ∪ Q.filter fun p => M ≤ p := by
        intro p hp
        rw [mem_union, mem_range, mem_filter]
        rcases lt_or_ge p M with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hp, h⟩
      calc #Q ≤ #(range M ∪ Q.filter fun p => M ≤ p) := card_le_card this
        _ ≤ #(range M) + _ := card_union_le _ _
        _ = _ := by rw [card_range]
    have hlarge : (#(Q.filter fun p => M ≤ p) : ℝ) ≤ B * ∑ p ∈ Q.filter (fun p => M ≤ p), g p := by
      rw [mul_sum, card_eq_sum_ones, Nat.cast_sum]
      refine sum_le_sum fun p hp => ?_
      have hpQ := (mem_filter.1 hp).1
      have hpB : (p : ℝ) ≤ B := by exact_mod_cast (mem_range.1 (mem_filter.1 hpQ).1).le
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hQp p hpQ).1.pos
      rw [hgQ p hpQ, ← div_eq_mul_inv, le_div_iff₀ hp0]
      simpa using hpB
    have htail := hM (Q.filter fun p => M ≤ p) fun p hp => (mem_filter.1 hp).2
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    calc (#Q : ℝ) ≤ M + #(Q.filter fun p => M ≤ p) := by exact_mod_cast hsplit
      _ ≤ M + B * (1 / (16 * K)) := by nlinarith
  -- arithmetic: `N ≤ N/4 + M + B/(16 K)` is impossible for `N = 2 M + 2`
  have hBK : (B : ℝ) * (1 / (16 * K)) ≤ N / 4 + 1 / 4 := by
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hKpos
    have : (B : ℝ) = 4 * K * N + 2 * K + 2 := by rw [hB]; push_cast; ring
    rw [this, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hNR : (N : ℝ) = 2 * M + 2 := by rw [hN]; push_cast; ring
  have hN0 : (0 : ℝ) < N := by rw [hNR]; positivity
  nlinarith

/-! ## Part 2: integers without a prime factor `p ≡ 3 (mod 4)` -/

/-- `A` has natural density 0: the share of `0, 1, ..., N-1` that lies in `A` tends to 0. -/
def DensityZero (A : Set ℕ) : Prop :=
  Tendsto (fun N : ℕ => ((A ∩ Set.Iio N).ncard : ℝ) / N) atTop (𝓝 0)

/-- Integers with no prime factor `p ≡ 3 (mod 4)`. -/
def E : Set ℕ := {n | ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ n}

/-- There are moduli `P`, products of primes `p ≡ 3 (mod 4)`, with `φ(P)/P` as small as we like. -/
lemma exists_modulus {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℕ, P ≠ 0 ∧ (∀ n ∈ E, P.Coprime n) ∧ (P.totient : ℝ) / P < ε := by
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg g_nonneg).1 not_summable_g
  obtain ⟨m, hm⟩ := (hdiv.eventually_gt_atTop (-Real.log ε)).exists
  set S : Finset ℕ := (range m).filter fun p => p.Prime ∧ p % 4 = 3 with hS
  have hSp : ∀ p ∈ S, p.Prime ∧ p % 4 = 3 := fun p hp => (mem_filter.1 hp).2
  have hP0 : (∏ p ∈ S, p) ≠ 0 := prod_ne_zero_iff.2 fun p hp => (hSp p hp).1.ne_zero
  refine ⟨∏ p ∈ S, p, hP0, fun n hn => ?_, ?_⟩
  · exact Nat.coprime_prod_left_iff.2 fun p hp =>
      ((hSp p hp).1.coprime_iff_not_dvd).2 (hn p (hSp p hp).1 (hSp p hp).2)
  · have htot : ((∏ p ∈ S, p).totient : ℝ) = (∏ p ∈ S, p : ℕ) * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
      have h := Nat.totient_eq_mul_prod_factors (∏ p ∈ S, p)
      rw [Nat.primeFactors_prod fun p hp => (hSp p hp).1] at h
      have h' := congrArg (fun q : ℚ => (q : ℝ)) h
      push_cast at h' ⊢
      exact h'
    rw [htot, mul_div_cancel_left₀ _ (by exact_mod_cast hP0)]
    have hsum : ∑ i ∈ range m, g i = ∑ p ∈ S, (p : ℝ)⁻¹ := by
      rw [hS, sum_filter]
      rfl
    calc ∏ p ∈ S, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ S, Real.exp (-(p : ℝ)⁻¹) := by
          refine prod_le_prod (fun p hp => ?_) fun p _ => ?_
          · have : (1 : ℝ) ≤ p := by exact_mod_cast (hSp p hp).1.one_le
            linarith [inv_le_one_of_one_le₀ this]
          · linarith [Real.add_one_le_exp (-(p : ℝ)⁻¹)]
      _ = Real.exp (-∑ p ∈ S, (p : ℝ)⁻¹) := by rw [← Real.exp_sum, sum_neg_distrib]
      _ < ε := by
          rw [← Real.lt_log_iff_exp_lt hε, ← hsum]
          linarith

theorem densityZero_E : DensityZero E := by
  rw [DensityZero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hP0, hPE, hPε⟩ := exists_modulus (half_pos hε)
  have hPpos : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero hP0
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((P.totient : ℝ) / (ε / 2))
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcount : (E ∩ Set.Iio N).ncard ≤ P.totient * (N / P + 1) := by
    refine le_trans ?_ (Nat.Ico_filter_coprime_le 0 N hP0)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun n hn => ?_) (Finset.finite_toSet _)
    simp only [coe_filter, mem_Ico, Set.mem_ofPred_eq]
    exact ⟨⟨Nat.zero_le _, by simpa using hn.2⟩, hPE n hn.1⟩
  have hcount' : ((E ∩ Set.Iio N).ncard : ℝ) ≤ P.totient * ((N : ℝ) / P + 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 hcount
    push_cast at h
    refine h.trans ?_
    gcongr
    exact Nat.cast_div_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
  have h1 : (P.totient : ℝ) * ((N : ℝ) / P) < ε / 2 * N := by
    have := mul_lt_mul_of_pos_right hPε hNpos
    calc (P.totient : ℝ) * ((N : ℝ) / P) = P.totient / P * N := by ring
      _ < _ := this
  have h2 : (P.totient : ℝ) < ε / 2 * N := by
    have hNN : (N₀ : ℝ) < N := by exact_mod_cast (show N₀ < N by omega)
    have := hN₀.trans hNN
    rwa [div_lt_iff₀ (half_pos hε), mul_comm] at this
  linarith

lemma DensityZero.mono {A B : Set ℕ} (hAB : A ⊆ B) (hB : DensityZero B) : DensityZero A := by
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) hB
  have : (A ∩ Set.Iio N).ncard ≤ (B ∩ Set.Iio N).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_left _ hAB) ((Set.finite_Iio N).inter_of_right _)
  gcongr

/-! ## Part 3: the conjecture -/

/-- If `-1` is a square modulo `n`, then `n` has no prime factor `p ≡ 3 (mod 4)`. -/
lemma mem_E_of_square {n a : ℕ} (h : (a * a + 1) % n = 0) : n ∈ E := by
  intro p hp h3 hpn
  have := Fact.mk hp
  have hdvd : p ∣ a * a + 1 := hpn.trans (Nat.dvd_of_mod_eq_zero h)
  have hz : ((a : ZMod p)) ^ 2 = -1 := by
    have := (ZMod.natCast_eq_zero_iff (a * a + 1) p).2 hdvd
    push_cast at this
    linear_combination this
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hz h3

/-- **The Khan-Shparlinski-Yankov conjecture.** The `n ≥ 3` at which the congruence
`v(n) ≡ 2 (τ(n-1) - 1) (mod 4)` fails form a set of natural density 0. -/
theorem khan_shparlinski_yankov :
    DensityZero {n : ℕ | 3 ≤ n ∧ ¬ (Hull.v n ≡ 2 * (Hull.numDiv (n - 1) - 1) [MOD 4])} := by
  refine densityZero_E.mono fun n hn => ?_
  by_contra hE
  exact hn.2 (Hull.theorem3_step1 hn.1 fun ⟨a, ha⟩ => hE (mem_E_of_square ha))

end HullDensity

#print axioms HullDensity.khan_shparlinski_yankov
