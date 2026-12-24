import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Basic

/-!
# Corners of the convex hull of the modular hyperbola `x y ≡ 1 (mod n)`

`P n` is the set of points `(x, y)` with `1 ≤ x, y ≤ n - 1` and `x y ≡ 1 (mod n)`, placed in the
real plane. `C n` is its convex hull and `V n` the set of corners (extreme points) of `C n`.
`v n` is the number of corners (OEIS A403031). `numDiv m` is the number of divisors of `m`.
`lin (-1) 1 p` is `y - x` at the point `p = (x, y)`.

Main results (all checked by Lean's kernel; no `sorry`, no `native_decide`):
* `counterexample`: `v 294002` is not congruent to `2 (numDiv 294001 - 1)` modulo 4.
* `lemma2`: for `n ≥ 3`, `v n = 2 + 2 e + 4 s` with `e ≤ 1`, where `e` counts the corners on
  `x + y = n` with `x < y`.
* `lemma3`: for `n ≥ 3`, there is such a corner exactly when the largest value of `y - x` on
  `P n` is reached at one point only.
* `theorem1`: for `n ≥ 3`, the congruence `v n ≡ 2 (τ(n-1) - 1) (mod 4)` holds exactly when
  (that largest value is reached at one point only) ↔ (`n - 1` is a perfect square).
* `theorem2`: the congruence holds at every `n = k^2 + 1`, `k ≥ 2`.
* `theorem3_step1`: the congruence holds at every `n ≥ 3` for which `-1` is not a square mod `n`.
-/

open Set

namespace Hull

/-! ## Definitions -/

/-- The points `(x, y)` with `1 ≤ x, y ≤ n - 1` and `x y ≡ 1 (mod n)`. -/
def P (n : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ x y : ℕ, 1 ≤ x ∧ x ≤ n - 1 ∧ 1 ≤ y ∧ y ≤ n - 1 ∧ x * y % n = 1 ∧
    p = ((x : ℝ), (y : ℝ))}

/-- The convex hull of `P n`. -/
abbrev C (n : ℕ) : Set (ℝ × ℝ) := convexHull ℝ (P n)

/-- The corners of the hull: its extreme points. -/
abbrev V (n : ℕ) : Set (ℝ × ℝ) := (C n).extremePoints ℝ

/-- The number of corners of the convex hull of `P n` (OEIS A403031). -/
noncomputable def v (n : ℕ) : ℕ := (V n).ncard

/-- The number of positive divisors of `m`. -/
def numDiv (m : ℕ) : ℕ := m.divisors.card

/-! ## Basic facts -/

lemma P_finite (n : ℕ) : (P n).Finite := by
  apply (((Set.finite_Iio n).prod (Set.finite_Iio n)).image
    (fun xy : ℕ × ℕ => ((xy.1 : ℝ), (xy.2 : ℝ)))).subset
  rintro p ⟨x, y, hx1, hxn, hy1, hyn, -, rfl⟩
  exact ⟨(x, y), ⟨by simp; omega, by simp; omega⟩, rfl⟩

lemma V_subset_P (n : ℕ) : V n ⊆ P n := extremePoints_convexHull_subset

lemma V_finite (n : ℕ) : (V n).Finite := (P_finite n).subset (V_subset_P n)

lemma P_subset_C (n : ℕ) : P n ⊆ C n := subset_convexHull ℝ _

/-- the linear function `u ↦ a u₁ + b u₂` -/
def lin (a b : ℝ) (u : ℝ × ℝ) : ℝ := a * u.1 + b * u.2

lemma lin_comb (a b s t : ℝ) (x y : ℝ × ℝ) :
    lin a b (s • x + t • y) = s * lin a b x + t * lin a b y := by
  simp only [lin, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A point of `P n` at which a linear function is strictly larger than at every other point
of `P n` is a corner of the hull. -/
lemma mem_V_of_strict {n : ℕ} {p : ℝ × ℝ} (hp : p ∈ P n) (a b : ℝ)
    (h : ∀ q ∈ P n, q ≠ p → lin a b q < lin a b p) : p ∈ V n := by
  have hT : Convex ℝ {u : ℝ × ℝ | lin a b u < lin a b p ∨ u = p} := by
    rw [convex_iff_forall_pos]
    intro x hx y hy s t hs ht hst
    simp only [mem_ofPred_eq] at hx hy ⊢
    have e : lin a b p = s * lin a b p + t * lin a b p := by rw [← add_mul, hst, one_mul]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · left; rw [lin_comb]
      have := mul_lt_mul_of_pos_left hx hs
      have := mul_lt_mul_of_pos_left hy ht
      linarith
    · left; rw [lin_comb, hy]
      have := mul_lt_mul_of_pos_left hx hs
      linarith
    · left; rw [lin_comb, hx]
      have := mul_lt_mul_of_pos_left hy ht
      linarith
    · right; rw [hx, hy, ← add_smul, hst, one_smul]
  have hsub : C n ⊆ {u | lin a b u < lin a b p ∨ u = p} := by
    refine convexHull_min (fun q hq => ?_) hT
    by_cases hqp : q = p
    · exact Or.inr hqp
    · exact Or.inl (h q hq hqp)
  refine ⟨P_subset_C n hp, ?_⟩
  rintro x1 hx1 x2 hx2 ⟨s, t, hs, ht, hst, hpx⟩
  have key : lin a b p = s * lin a b x1 + t * lin a b x2 := by rw [← hpx, lin_comb]
  have e : lin a b p = s * lin a b p + t * lin a b p := by rw [← add_mul, hst, one_mul]
  rcases hsub hx1 with h1 | h1
  · exfalso
    have h1' := mul_lt_mul_of_pos_left h1 hs
    rcases hsub hx2 with h2 | h2
    · have h2' := mul_lt_mul_of_pos_left h2 ht
      linarith
    · rw [h2] at key
      linarith
  · exact h1

/-- A point in an open segment between two points of the hull, other than an end, is not
a corner. -/
lemma not_mem_V_of_openSegment {n : ℕ} {p x1 x2 : ℝ × ℝ} (h1 : x1 ∈ C n) (h2 : x2 ∈ C n)
    (hp : p ∈ openSegment ℝ x1 x2) (hne : x1 ≠ p) : p ∉ V n :=
  fun hV => hne (hV.2 h1 h2 hp)

/-! ## Symmetries -/

/-- A map that respects affine combinations, squares to the identity and maps `P n` into
itself maps the hull into itself and corners to corners. -/
lemma C_invariant {n : ℕ} (g : ℝ × ℝ → ℝ × ℝ)
    (hg : ∀ x y : ℝ × ℝ, ∀ s t : ℝ, s + t = 1 → g (s • x + t • y) = s • g x + t • g y)
    (hP : ∀ p ∈ P n, g p ∈ P n) : ∀ u ∈ C n, g u ∈ C n := by
  intro u hu
  have hconv : Convex ℝ (g ⁻¹' C n) := by
    rw [convex_iff_forall_pos]
    intro x hx y hy s t hs ht hst
    simp only [mem_preimage] at hx hy ⊢
    rw [hg x y s t hst]
    exact convex_convexHull ℝ _ hx hy hs.le ht.le hst
  exact convexHull_min (fun p hp => show g p ∈ C n from P_subset_C n (hP p hp)) hconv hu

lemma V_invariant {n : ℕ} (g : ℝ × ℝ → ℝ × ℝ)
    (hg : ∀ x y : ℝ × ℝ, ∀ s t : ℝ, s + t = 1 → g (s • x + t • y) = s • g x + t • g y)
    (hgg : ∀ u, g (g u) = u) (hP : ∀ p ∈ P n, g p ∈ P n) : ∀ p ∈ V n, g p ∈ V n := by
  intro p hp
  refine ⟨C_invariant g hg hP p hp.1, ?_⟩
  rintro x1 hx1 x2 hx2 ⟨s, t, hs, ht, hst, hx⟩
  have hp' : p ∈ openSegment ℝ (g x1) (g x2) :=
    ⟨s, t, hs, ht, hst, by rw [← hg x1 x2 s t hst, hx, hgg]⟩
  have := hp.2 (C_invariant g hg hP x1 hx1) (C_invariant g hg hP x2 hx2) hp'
  rw [← this, hgg]

/-- reflection in the line `y = x` -/
def σ (u : ℝ × ℝ) : ℝ × ℝ := (u.2, u.1)

/-- reflection in the line `x + y = n` -/
def ρ (n : ℕ) (u : ℝ × ℝ) : ℝ × ℝ := ((n : ℝ) - u.2, (n : ℝ) - u.1)

lemma σ_affine : ∀ x y : ℝ × ℝ, ∀ s t : ℝ, s + t = 1 → σ (s • x + t • y) = s • σ x + t • σ y := by
  intro x y s t _
  ext <;> simp [σ]

lemma ρ_affine (n : ℕ) :
    ∀ x y : ℝ × ℝ, ∀ s t : ℝ, s + t = 1 → ρ n (s • x + t • y) = s • ρ n x + t • ρ n y := by
  intro x y s t hst
  ext <;> simp [ρ] <;> linear_combination (-(n : ℝ)) * hst

lemma σσ (u : ℝ × ℝ) : σ (σ u) = u := rfl

lemma ρρ (n : ℕ) (u : ℝ × ℝ) : ρ n (ρ n u) = u := by
  ext <;> simp [ρ]

lemma σ_P {n : ℕ} : ∀ p ∈ P n, σ p ∈ P n := by
  rintro p ⟨x, y, hx1, hxn, hy1, hyn, hmod, rfl⟩
  exact ⟨y, x, hy1, hyn, hx1, hxn, by rw [Nat.mul_comm]; exact hmod, rfl⟩

lemma ρ_P {n : ℕ} : ∀ p ∈ P n, ρ n p ∈ P n := by
  rintro p ⟨x, y, hx1, hxn, hy1, hyn, hmod, rfl⟩
  have hxle : x ≤ n := by omega
  have hyle : y ≤ n := by omega
  refine ⟨n - y, n - x, by omega, by omega, by omega, by omega, ?_, ?_⟩
  · have key : (n - y) * (n - x) + n * (x + y) = n * n + x * y := by
      zify [hxle, hyle]; ring
    have h1 : ((n - y) * (n - x) + n * (x + y)) % n = (n - y) * (n - x) % n := by
      rw [Nat.add_comm, Nat.mul_add_mod]
    have h2 : (n * n + x * y) % n = x * y % n := Nat.mul_add_mod _ _ _
    rw [← h1, key, h2, hmod]
  · simp [ρ, Nat.cast_sub hxle, Nat.cast_sub hyle]

lemma σ_V {n : ℕ} : ∀ p ∈ V n, σ p ∈ V n := V_invariant σ σ_affine σσ σ_P

lemma ρ_V {n : ℕ} : ∀ p ∈ V n, ρ n p ∈ V n := V_invariant (ρ n) (ρ_affine n) (ρρ n) ρ_P

end Hull

namespace Arith


/-! ## AM–GM for natural numbers -/

theorem expand (x z : Nat) : (x + z) * (x + z) = x * x + z * z + 2 * (x * z) := by
  simp only [Nat.mul_add, Nat.add_mul]
  rw [Nat.mul_comm z x]
  omega

theorem gap (x d : Nat) :
    (x + (x + d)) * (x + (x + d)) = 4 * (x * (x + d)) + d * d := by
  simp only [Nat.mul_add, Nat.add_mul]
  rw [Nat.mul_comm d x]
  omega

theorem amgm_four (x z : Nat) : 4 * (x * z) ≤ (x + z) * (x + z) := by
  rcases Nat.le_total x z with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [gap]; omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.mul_comm (z + d) z, Nat.add_comm (z + d) z, gap]; omega

theorem amgm_eq (x z : Nat) (h : 4 * (x * z) = (x + z) * (x + z)) : x = z := by
  rcases Nat.le_total x z with hxz | hxz
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxz
    rw [gap] at h
    have hd : d * d = 0 := by omega
    have : d = 0 := by
      cases d with
      | zero => rfl
      | succ d => simp [Nat.succ_mul] at hd
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxz
    rw [Nat.mul_comm (z + d) z, Nat.add_comm (z + d) z, gap] at h
    have hd : d * d = 0 := by omega
    have : d = 0 := by
      cases d with
      | zero => rfl
      | succ d => simp [Nat.succ_mul] at hd
    omega

/-- if `s ≤ t` then `s * s ≤ t * t` -/
theorem msq_le {s t : Nat} (h : s ≤ t) : s * s ≤ t * t := Nat.mul_le_mul h h

/-- if `s * s ≤ t * t` then `s ≤ t` -/
theorem mle_of_sq_le {s t : Nat} (h : s * s ≤ t * t) : s ≤ t := by
  apply Nat.le_of_not_lt
  intro hlt
  have : (t + 1) * (t + 1) ≤ s * s := Nat.mul_le_mul hlt hlt
  simp only [Nat.add_mul, Nat.mul_add] at this
  omega

/-! ## Theorem 2: moduli of the form k^2 + 1 -/

theorem four_sq (k : Nat) : (2 * k) * (2 * k) = 4 * (k * k) := by
  rw [Nat.mul_mul_mul_comm]

theorem square_plus_one (k x z : Nat) (hx : 1 ≤ x) (hz : 1 ≤ z)
    (hpt : (x * z + 1) % (k * k + 1) = 0) :
    2 * k ≤ x + z ∧ (x + z = 2 * k → x = k ∧ z = k) := by
  -- x * z + 1 is a positive multiple of k * k + 1, so x * z ≥ k * k
  have hpos : 0 < x * z := Nat.mul_pos hx hz
  have hdvd : k * k + 1 ∣ x * z + 1 := Nat.dvd_of_mod_eq_zero hpt
  have hle : k * k + 1 ≤ x * z + 1 := Nat.le_of_dvd (by omega) hdvd
  have hxz : k * k ≤ x * z := by omega
  have h4 := amgm_four x z
  have hsq : (2 * k) * (2 * k) ≤ (x + z) * (x + z) := by
    have := four_sq k
    omega
  refine ⟨mle_of_sq_le hsq, ?_⟩
  intro hs
  have h4' : 4 * (x * z) = (x + z) * (x + z) := by
    have e : (x + z) * (x + z) = 4 * (k * k) := by rw [hs]; exact four_sq k
    omega
  have hxeq := amgm_eq x z h4'
  subst hxeq
  constructor <;> omega

/-! ## The counterexample modulus 294002 -/

def N0 : Nat := 294002

theorem diag : 1955 * 1955 + 1 = 13 * N0 := by decide

theorem diag_point : (1955 * 1955 + 1) % N0 = 0 := by decide

/-- checker: for level `k` and every `x` in `1..m`, if `x` divides `k N0 - 1` then
    `x + (k N0 - 1)/x > 3910` -/
def okx (k x : Nat) : Bool :=
  x == 0 || (k * 294002 - 1) % x != 0 || decide (3910 < x + (k * 294002 - 1) / x)

def allx (k : Nat) : Nat → Bool
  | 0 => true
  | m + 1 => okx k (m + 1) && allx k m

def allk : Nat → Bool
  | 0 => true
  | k + 1 => allx (k + 1) 3909 && allk k

set_option maxRecDepth 200000 in
theorem allk_true : allk 12 = true := by decide +kernel

theorem allx_sound (k : Nat) : ∀ m, allx k m = true → ∀ x, 1 ≤ x → x ≤ m → okx k x = true := by
  intro m
  induction m with
  | zero => intro _ x hx hxm; omega
  | succ m ih =>
    intro h x hx hxm
    simp only [allx, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge x (m + 1) with hlt | hge
    · exact ih h.2 x hx (by omega)
    · have : x = m + 1 := by omega
      subst this; exact h.1

theorem allk_sound : ∀ K, allk K = true → ∀ k, 1 ≤ k → k ≤ K → allx k 3909 = true := by
  intro K
  induction K with
  | zero => intro _ k hk hkK; omega
  | succ K ih =>
    intro h k hk hkK
    simp only [allk, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge k (K + 1) with hlt | hge
    · exact ih h.2 k hk (by omega)
    · have : k = K + 1 := by omega
      subst this; exact h.1

/-- The smallest value of `x + z` over the points mod 294002 is 3910, reached only at (1955, 1955). -/
theorem counterexample_min (x z : Nat) (hx : 1 ≤ x) (hz : 1 ≤ z)
    (hpt : (x * z + 1) % N0 = 0) (hs : x + z ≤ 3910) : x = 1955 ∧ z = 1955 := by
  have hn : N0 = 294002 := rfl
  -- level k with x z + 1 = k N0
  have hdiv : x * z + 1 = N0 * ((x * z + 1) / N0) := by
    have := Nat.mod_add_div (x * z + 1) N0
    omega
  generalize hk : (x * z + 1) / N0 = k at hdiv
  rw [hn] at hdiv
  -- 4 x z ≤ (x+z)^2 ≤ 3910^2, so k ≤ 13
  have h4 := amgm_four x z
  have hsq : (x + z) * (x + z) ≤ 3910 * 3910 := msq_le hs
  have hk13 : k ≤ 13 := by omega
  have hk1 : 1 ≤ k := by omega
  rcases Nat.lt_or_ge k 13 with hlt | hge
  · -- levels 1..12: the kernel check rules them out
    have hxle : x ≤ 3909 := by omega
    have hall := allk_sound 12 allk_true k hk1 (by omega)
    have hok := allx_sound k 3909 hall x hx hxle
    have hkn : k * 294002 - 1 = x * z := by omega
    have hmod : (k * 294002 - 1) % x = 0 := by
      rw [hkn, Nat.mul_comm]; exact Nat.mul_mod_left z x
    have hq : (k * 294002 - 1) / x = z := by
      rw [hkn]; exact Nat.mul_div_cancel_left z (by omega)
    have hx0 : (x == 0) = false := by simp; omega
    have hm : ((k * 294002 - 1) % x != 0) = false := by rw [hmod]; rfl
    unfold okx at hok
    rw [hx0, hm, hq] at hok
    simp only [Bool.false_or, decide_eq_true_eq] at hok
    omega
  · -- level 13: x z = 1955^2 and x + z ≤ 3910 force x = z = 1955
    have hkeq : k = 13 := by omega
    subst hkeq
    have hxz : x * z = 3822025 := by omega
    have h4' : 4 * (x * z) = (x + z) * (x + z) := by
      have : 15288100 ≤ (x + z) * (x + z) := by omega
      omega
    have hxeq := amgm_eq x z h4'
    subst hxeq
    have hx1955 : x = 1955 := by
      rcases Nat.lt_or_ge x 1955 with h1 | h1
      · have : x * x ≤ 1954 * 1954 := Nat.mul_le_mul (by omega) (by omega)
        omega
      · rcases Nat.lt_or_ge 1955 x with h2 | h2
        · have : 1956 * 1956 ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
          omega
        · omega
    exact ⟨hx1955, hx1955⟩

/-! ## 294001 is prime -/

def noDiv (p : Nat) : Nat → Bool
  | 0 => true
  | d + 1 => (decide (d + 1 < 2) || p % (d + 1) != 0) && noDiv p d

set_option maxRecDepth 200000 in
theorem noDiv_true : noDiv 294001 542 = true := by decide +kernel

theorem noDiv_sound (p : Nat) : ∀ m, noDiv p m = true → ∀ d, 2 ≤ d → d ≤ m → p % d ≠ 0 := by
  intro m
  induction m with
  | zero => intro _ d hd hdm; omega
  | succ m ih =>
    intro h d hd hdm
    simp only [noDiv, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at h
    rcases Nat.lt_or_ge d (m + 1) with hlt | hge
    · exact ih h.2 d hd (by omega)
    · have : d = m + 1 := by omega
      subst this
      rcases h.1 with h1 | h1
      · omega
      · exact h1

theorem prime_294001 (d : Nat) (h : d ∣ 294001) : d = 1 ∨ d = 294001 := by
  obtain ⟨e, he⟩ := h
  have hd0 : d ≠ 0 := by intro h0; subst h0; omega
  have he0 : e ≠ 0 := by intro h0; subst h0; omega
  rcases Nat.lt_or_ge d 2 with hd | hd
  · left; omega
  rcases Nat.lt_or_ge e 2 with he2 | he2
  · right; have : e = 1 := by omega
    subst this; omega
  -- both factors at least 2: one of them is at most 542
  have hsmall : d ≤ 542 ∨ e ≤ 542 := by
    apply Classical.byContradiction
    intro hc
    have h1 : 543 ≤ d := by omega
    have h2 : 543 ≤ e := by omega
    have : 543 * 543 ≤ d * e := Nat.mul_le_mul h1 h2
    omega
  rcases hsmall with hs | hs
  · have := noDiv_sound 294001 542 noDiv_true d hd hs
    exact absurd (by rw [he]; exact Nat.mul_mod_right d e) this
  · have := noDiv_sound 294001 542 noDiv_true e he2 hs
    exact absurd (by rw [he, Nat.mul_comm]; exact Nat.mul_mod_right e d) this

/-! ## The corner on the line x + y = N0 for N0 = 294002

`inP m x y` says that `(x, y)` is in the point set: `1 ≤ x, y ≤ m - 1` and `x y ≡ 1 (mod m)`.
The point `(1955, 292047)` lies on `x + y = 294002`, and every other point of the set has a
strictly smaller value of `y - x`. So the line `y - x = 290092` touches the set at this one
point only: it is a corner of the convex hull, with a strict supporting line. -/

def inPN (m x y : Nat) : Prop := 1 ≤ x ∧ x < m ∧ 1 ≤ y ∧ y < m ∧ (x * y) % m = 1

theorem corner_294002 :
    inPN N0 1955 292047 ∧ 1955 + 292047 = N0 ∧
    ∀ x y, inPN N0 x y → (x, y) ≠ (1955, 292047) → (y : Int) - x < 292047 - 1955 := by
  refine ⟨by unfold inPN N0; decide, by decide, ?_⟩
  intro x y hP hne
  unfold inPN at hP
  have hn : N0 = 294002 := rfl
  rw [hn] at hP
  obtain ⟨hx1, hxn, hy1, hyn, hmod⟩ := hP
  apply Int.lt_of_not_ge
  intro hge
  -- z = N0 - y
  have hz : 1 ≤ 294002 - y := by omega
  have hs : x + (294002 - y) ≤ 3910 := by omega
  have hxy : x * y ≤ x * 294002 := Nat.mul_le_mul_left x (by omega)
  have hxz : x * (294002 - y) = x * 294002 - x * y := Nat.mul_sub x 294002 y
  have hpt : (x * (294002 - y) + 1) % N0 = 0 := by
    rw [hxz, hn]; omega
  have := counterexample_min x (294002 - y) hx1 hz hpt hs
  apply hne
  have : y = 292047 := by omega
  subst this
  rw [this.1]

end Arith

namespace Hull

/-! ## The corners on the line y = x -/

lemma lo_mem {n : ℕ} (hn : 3 ≤ n) : ((1 : ℝ), (1 : ℝ)) ∈ P n :=
  ⟨1, 1, le_refl _, by omega, le_refl _, by omega,
    by rw [one_mul]; exact Nat.mod_eq_of_lt (by omega), by simp⟩

/-- the corner `(n - 1, n - 1)` -/
def top (n : ℕ) : ℝ × ℝ := (((n - 1 : ℕ) : ℝ), ((n - 1 : ℕ) : ℝ))

lemma top_mem {n : ℕ} (hn : 3 ≤ n) : top n ∈ P n := by
  refine ⟨n - 1, n - 1, by omega, le_refl _, by omega, le_refl _, ?_, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have e : m + 3 - 1 = m + 2 := by omega
  rw [e, show (m + 2) * (m + 2) = (m + 3) * (m + 1) + 1 by ring, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by omega)

lemma lo_V {n : ℕ} (hn : 3 ≤ n) : ((1 : ℝ), (1 : ℝ)) ∈ V n := by
  refine mem_V_of_strict (lo_mem hn) (-1) (-1) ?_
  rintro q ⟨x, y, hx1, hxn, hy1, hyn, hmod, rfl⟩ hne
  have h : ¬ (x = 1 ∧ y = 1) := by
    rintro ⟨rfl, rfl⟩; exact hne (by simp)
  have h3 : 3 ≤ x + y := by omega
  have h3' : (3 : ℝ) ≤ x + y := by exact_mod_cast h3
  simp only [lin]; linarith

lemma top_V {n : ℕ} (hn : 3 ≤ n) : top n ∈ V n := by
  refine mem_V_of_strict (top_mem hn) 1 1 ?_
  rintro q ⟨x, y, hx1, hxn, hy1, hyn, hmod, rfl⟩ hne
  have h : ¬ (x = n - 1 ∧ y = n - 1) := by
    rintro ⟨rfl, rfl⟩; exact hne rfl
  have h3 : x + y + 1 ≤ (n - 1) + (n - 1) := by omega
  have h3' : (x : ℝ) + y + 1 ≤ ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h3
  simp only [lin, top]; linarith

lemma cast_pred {n : ℕ} (hn : 3 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub (by omega)]; simp

/-- The only corners on the line `y = x` are `(1, 1)` and `(n - 1, n - 1)`. -/
lemma V_diag {n : ℕ} (hn : 3 ≤ n) {p : ℝ × ℝ} (hp : p ∈ V n) (hd : p.1 = p.2) :
    p = ((1 : ℝ), (1 : ℝ)) ∨ p = top n := by
  obtain ⟨x, y, hx1, hxn, hy1, hyn, hmod, rfl⟩ := V_subset_P n hp
  have hxy : x = y := by simp only at hd; exact_mod_cast hd
  subst hxy
  by_cases h1 : x = 1
  · left; subst h1; simp
  by_cases h2 : x = n - 1
  · right; subst h2; rfl
  exfalso
  have hN := cast_pred hn
  have hx2 : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hx3 : (x : ℝ) < (n : ℝ) - 1 := by
    have h : x < n - 1 := by omega
    have h' : (x : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  refine not_mem_V_of_openSegment (P_subset_C n (lo_mem hn)) (P_subset_C n (top_mem hn))
    ?_ ?_ hp
  · refine ⟨((n : ℝ) - 1 - x) / ((n : ℝ) - 2), ((x : ℝ) - 1) / ((n : ℝ) - 2), ?_, ?_, ?_, ?_⟩
    · apply div_pos <;> linarith
    · apply div_pos <;> linarith
    · field_simp [hn2.ne']; ring
    · simp only [top, hN]
      ext <;> simp <;> field_simp [hn2.ne'] <;> ring
  · intro h
    have h' := congrArg Prod.fst h
    simp at h'
    linarith

/-! ## Splitting the corners by the two symmetry lines -/

def L1 : Set (ℝ × ℝ) := {u | u.1 = u.2}
def L2 (n : ℕ) : Set (ℝ × ℝ) := {u | u.1 + u.2 = n}
def R1 (n : ℕ) : Set (ℝ × ℝ) := {u | u.1 < u.2 ∧ u.1 + u.2 < n}
def R2 (n : ℕ) : Set (ℝ × ℝ) := {u | u.2 < u.1 ∧ u.1 + u.2 < n}
def R3 (n : ℕ) : Set (ℝ × ℝ) := {u | u.1 < u.2 ∧ n < u.1 + u.2}
def R4 (n : ℕ) : Set (ℝ × ℝ) := {u | u.2 < u.1 ∧ n < u.1 + u.2}

lemma ncard_eq_of_inv {A B : Set (ℝ × ℝ)} (g : ℝ × ℝ → ℝ × ℝ) (hgg : ∀ u, g (g u) = u)
    (hAB : ∀ u ∈ A, g u ∈ B) (hBA : ∀ u ∈ B, g u ∈ A) : A.ncard = B.ncard := by
  have hinj : Function.Injective g := fun a b h => by rw [← hgg a, h, hgg]
  have hB : g '' A = B := by
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hAB w hw
    · intro hu; exact ⟨g u, hBA u hu, hgg u⟩
  rw [← hB, ncard_image_of_injective A hinj]

lemma V_decomp (n : ℕ) : V n = (V n ∩ L1) ∪ (V n ∩ L2 n) ∪ (V n ∩ R1 n) ∪ (V n ∩ R2 n) ∪
    (V n ∩ R3 n) ∪ (V n ∩ R4 n) := by
  ext u
  simp only [mem_union, mem_inter_iff, L1, L2, R1, R2, R3, R4, mem_ofPred_eq]
  constructor
  · intro hu
    rcases lt_trichotomy u.1 u.2 with h | h | h <;>
    rcases lt_trichotomy (u.1 + u.2) n with k | k | k <;> tauto
  · intro h; tauto

lemma disj {n : ℕ} {S T : Set (ℝ × ℝ)} (h : ∀ u, u ∈ S → u ∈ T → False) :
    Disjoint (V n ∩ S) (V n ∩ T) :=
  Set.disjoint_left.2 fun u hu hu' => h u hu.2 hu'.2

/-- disjointness of two pieces that are separated by their coordinates -/
macro "coord_disj" : tactic =>
  `(tactic| (apply disj; intro u h h'
             simp only [L1, L2, R1, R2, R3, R4, mem_ofPred_eq] at h h'
             first
             | linarith [h.1, h.2, h'.1, h'.2]
             | linarith [h, h'.1, h'.2]))

/-- Counting the corners: those on `y = x`, those on `x + y = n`, and four equal groups. -/
lemma v_eq {n : ℕ} (hn : 3 ≤ n) :
    v n = (V n ∩ L1).ncard + (V n ∩ L2 n).ncard + 4 * (V n ∩ R1 n).ncard := by
  have hf : ∀ S : Set (ℝ × ℝ), (V n ∩ S).Finite := fun S => (V_finite n).subset inter_subset_left
  have e2 : (V n ∩ R1 n).ncard = (V n ∩ R2 n).ncard := by
    refine ncard_eq_of_inv σ σσ ?_ ?_ <;>
    · rintro u ⟨hu, hR⟩
      refine ⟨σ_V u hu, ?_⟩
      simp only [R1, R2, R3, R4, σ, ρ, mem_ofPred_eq] at hR ⊢
      obtain ⟨h1, h2⟩ := hR
      constructor <;> linarith
  have e3 : (V n ∩ R1 n).ncard = (V n ∩ R3 n).ncard := by
    refine ncard_eq_of_inv (ρ n) (ρρ n) ?_ ?_ <;>
    · rintro u ⟨hu, hR⟩
      refine ⟨ρ_V u hu, ?_⟩
      simp only [R1, R2, R3, R4, σ, ρ, mem_ofPred_eq] at hR ⊢
      obtain ⟨h1, h2⟩ := hR
      constructor <;> linarith
  have e4 : (V n ∩ R3 n).ncard = (V n ∩ R4 n).ncard := by
    refine ncard_eq_of_inv σ σσ ?_ ?_ <;>
    · rintro u ⟨hu, hR⟩
      refine ⟨σ_V u hu, ?_⟩
      simp only [R1, R2, R3, R4, σ, ρ, mem_ofPred_eq] at hR ⊢
      obtain ⟨h1, h2⟩ := hR
      constructor <;> linarith
  have d12 : Disjoint (V n ∩ L1) (V n ∩ L2 n) := by
    rw [Set.disjoint_left]
    rintro u ⟨hu, h1⟩ ⟨-, h2⟩
    simp only [L1, L2, mem_ofPred_eq] at h1 h2
    rcases V_diag hn hu h1 with rfl | rfl
    · have : (n : ℝ) = 2 := by linarith
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · simp only [top, cast_pred hn] at h2
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
  have hd2 : Disjoint ((V n ∩ L1) ∪ (V n ∩ L2 n)) (V n ∩ R1 n) := by
    simp only [disjoint_union_left]; refine ⟨?_, ?_⟩ <;> coord_disj
  have hd3 : Disjoint ((V n ∩ L1) ∪ (V n ∩ L2 n) ∪ (V n ∩ R1 n)) (V n ∩ R2 n) := by
    simp only [disjoint_union_left]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> coord_disj
  have hd4 : Disjoint ((V n ∩ L1) ∪ (V n ∩ L2 n) ∪ (V n ∩ R1 n) ∪ (V n ∩ R2 n)) (V n ∩ R3 n) := by
    simp only [disjoint_union_left]; refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> coord_disj
  have hd5 : Disjoint ((V n ∩ L1) ∪ (V n ∩ L2 n) ∪ (V n ∩ R1 n) ∪ (V n ∩ R2 n) ∪ (V n ∩ R3 n))
      (V n ∩ R4 n) := by
    simp only [disjoint_union_left]; refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> coord_disj
  unfold v
  conv_lhs => rw [V_decomp n]
  rw [
    ncard_union_eq hd5 ((hf _).union (hf _) |>.union (hf _) |>.union (hf _) |>.union (hf _)) (hf _),
    ncard_union_eq hd4 ((hf _).union (hf _) |>.union (hf _) |>.union (hf _)) (hf _),
    ncard_union_eq hd3 ((hf _).union (hf _) |>.union (hf _)) (hf _),
    ncard_union_eq hd2 ((hf _).union (hf _)) (hf _),
    ncard_union_eq d12 (hf _) (hf _), ← e4, ← e3, ← e2]
  ring

end Hull

namespace Hull

/-! ## The line y = x in general -/

lemma lo_ne_top {n : ℕ} (hn : 3 ≤ n) : ((1 : ℝ), (1 : ℝ)) ≠ top n := by
  intro h
  have h' := congrArg Prod.fst h
  simp only [top, cast_pred hn] at h'
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

lemma VL1 {n : ℕ} (hn : 3 ≤ n) : V n ∩ L1 = {((1 : ℝ), (1 : ℝ)), top n} := by
  ext p
  simp only [mem_inter_iff, L1, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hp, hd⟩; exact V_diag hn hp hd
  · rintro (rfl | rfl)
    · exact ⟨lo_V hn, rfl⟩
    · exact ⟨top_V hn, rfl⟩

lemma VL1_card {n : ℕ} (hn : 3 ≤ n) : (V n ∩ L1).ncard = 2 := by
  rw [VL1 hn, ncard_pair (lo_ne_top hn)]

/-- A corner on `x + y = n` is not on `y = x`. -/
lemma VL2_off_diag {n : ℕ} (hn : 3 ≤ n) {p : ℝ × ℝ} (hp : p ∈ V n) (h2 : p.1 + p.2 = n) :
    p.1 ≠ p.2 := by
  intro hd
  have : (3 : ℝ) ≤ n := by exact_mod_cast hn
  rcases V_diag hn hp hd with rfl | rfl
  · simp only at h2; linarith
  · simp only [top, cast_pred hn] at h2; linarith

/-! ## The counterexample `n = 294002` -/

def A : ℝ × ℝ := ((1955 : ℝ), (292047 : ℝ))
def B : ℝ × ℝ := ((292047 : ℝ), (1955 : ℝ))

lemma A_mem : A ∈ P 294002 :=
  ⟨1955, 292047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp [A]⟩

lemma to_inPN {x y : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ 294002 - 1) (hy1 : 1 ≤ y)
    (hyn : y ≤ 294002 - 1) (hmod : x * y % 294002 = 1) : Arith.inPN Arith.N0 x y :=
  ⟨hx1, by unfold Arith.N0; omega, hy1, by unfold Arith.N0; omega, hmod⟩

/-- `(1955, 292047)` is the only point of `P 294002` with the largest value of `y - x`. -/
lemma A_strict : ∀ q ∈ P 294002, q ≠ A → lin (-1) 1 q < lin (-1) 1 A := by
  rintro q ⟨x, y, hx1, hxn, hy1, hyn, hmod, rfl⟩ hne
  have hne' : (x, y) ≠ (1955, 292047) := by
    intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hne (by simp [A])
  have h := Arith.corner_294002.2.2 x y (to_inPN hx1 hxn hy1 hyn hmod) hne'
  have h' : ((y : ℝ) - (x : ℝ)) < 290092 := by
    have : (y : ℤ) - x < 290092 := by omega
    exact_mod_cast this
  simp only [lin, A]
  linarith

lemma A_V : A ∈ V 294002 := mem_V_of_strict A_mem (-1) 1 A_strict

lemma B_V : B ∈ V 294002 := σ_V A A_V

lemma A_ne_B : A ≠ B := by
  intro h
  have := congrArg Prod.fst h
  simp [A, B] at this

/-- The only corners of the hull for `n = 294002` on the line `x + y = n` are `A` and `B`. -/
lemma VL2_294002 : V 294002 ∩ L2 294002 = {A, B} := by
  ext p
  simp only [mem_inter_iff, L2, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hp, h2⟩
    obtain ⟨x, y, hx1, hxn, hy1, hyn, hmod, rfl⟩ := V_subset_P _ hp
    have hs : x + y = 294002 := by simp only at h2; exact_mod_cast h2
    by_cases hA : (x, y) = (1955, 292047)
    · left
      simp only [Prod.mk.injEq] at hA
      obtain ⟨rfl, rfl⟩ := hA
      simp [A]
    by_cases hB : (y, x) = (1955, 292047)
    · right
      simp only [Prod.mk.injEq] at hB
      obtain ⟨rfl, rfl⟩ := hB
      simp [B]
    exfalso
    have c1 := Arith.corner_294002.2.2 x y (to_inPN hx1 hxn hy1 hyn hmod) hA
    have c2 := Arith.corner_294002.2.2 y x
      (to_inPN hy1 hyn hx1 hxn (by rw [Nat.mul_comm]; exact hmod)) hB
    have hx1955 : 1955 < x := by omega
    have hx2 : x < 292047 := by omega
    have r1 : (1955 : ℝ) < x := by exact_mod_cast hx1955
    have r2 : (x : ℝ) < 292047 := by exact_mod_cast hx2
    have hy : (y : ℝ) = 294002 - x := by
      have : ((x + y : ℕ) : ℝ) = 294002 := by exact_mod_cast hs
      push_cast at this
      linarith
    refine not_mem_V_of_openSegment (P_subset_C _ A_mem) (P_subset_C _ (V_subset_P _ B_V))
      ?_ ?_ hp
    · refine ⟨((292047 : ℝ) - x) / 290092, ((x : ℝ) - 1955) / 290092, ?_, ?_, ?_, ?_⟩
      · apply div_pos <;> linarith
      · apply div_pos <;> linarith
      · field_simp; ring
      · ext <;> simp only [A, B, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul, hy] <;> field_simp <;> ring
    · intro h
      have := congrArg Prod.fst h
      simp only [A] at this
      linarith
  · rintro (rfl | rfl)
    · exact ⟨A_V, by simp [A]; norm_num⟩
    · exact ⟨B_V, by simp [B]; norm_num⟩

lemma v_294002_mod : v 294002 % 4 = 0 := by
  rw [v_eq (by norm_num), VL1_card (by norm_num), VL2_294002, ncard_pair A_ne_B]
  omega

lemma numDiv_294001 : numDiv 294001 = 2 := by
  have hp : Nat.Prime 294001 := by norm_num
  rw [numDiv, Nat.Prime.divisors hp, Finset.card_pair (by norm_num)]

/-- **The every-`n` form of the congruence is false at `n = 294002`.**
`v 294002` is not congruent to `2 (τ(294001) - 1)` modulo 4. -/
theorem counterexample : ¬ (v 294002 ≡ 2 * (numDiv (294002 - 1) - 1) [MOD 4]) := by
  intro h
  unfold Nat.ModEq at h
  rw [v_294002_mod, show 294002 - 1 = 294001 from rfl, numDiv_294001] at h
  norm_num at h

end Hull

namespace Hull

/-! ## Lemma 2 in general -/

/-- points above the line `y = x` -/
def Up : Set (ℝ × ℝ) := {u | u.1 < u.2}

lemma VL2_split {n : ℕ} (hn : 3 ≤ n) :
    (V n ∩ L2 n).ncard = 2 * (V n ∩ L2 n ∩ Up).ncard := by
  have hf : ∀ S : Set (ℝ × ℝ), (V n ∩ L2 n ∩ S).Finite :=
    fun S => (V_finite n).subset (fun u hu => hu.1.1)
  have hsplit : (V n ∩ L2 n ∩ Up) ∪ (V n ∩ L2 n ∩ {u | u.2 < u.1}) = V n ∩ L2 n := by
    ext u
    simp only [mem_union, mem_inter_iff, Up, mem_ofPred_eq]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · rintro ⟨hu, h2⟩
      rcases lt_trichotomy u.1 u.2 with h | h | h
      · exact Or.inl ⟨⟨hu, h2⟩, h⟩
      · exact absurd h (VL2_off_diag hn hu h2)
      · exact Or.inr ⟨⟨hu, h2⟩, h⟩
  have hdis : Disjoint (V n ∩ L2 n ∩ Up) (V n ∩ L2 n ∩ {u | u.2 < u.1}) := by
    rw [Set.disjoint_left]
    rintro u ⟨-, h⟩ ⟨-, h'⟩
    simp only [Up, mem_ofPred_eq] at h h'
    linarith
  have heq : (V n ∩ L2 n ∩ Up).ncard = (V n ∩ L2 n ∩ {u | u.2 < u.1}).ncard := by
    refine ncard_eq_of_inv σ σσ ?_ ?_ <;>
    · rintro u ⟨⟨hu, h2⟩, h⟩
      refine ⟨⟨σ_V u hu, ?_⟩, ?_⟩
      · simp only [L2, σ, mem_ofPred_eq] at h2 ⊢; linarith
      · simp only [Up, σ, mem_ofPred_eq] at h ⊢; linarith
  have hu := ncard_union_eq hdis (hf _) (hf _)
  rw [hsplit] at hu
  rw [hu, ← heq]
  ring

lemma VL2_up_le_one {n : ℕ} (hn : 3 ≤ n) : (V n ∩ L2 n ∩ Up).ncard ≤ 1 := by
  rw [ncard_le_one ((V_finite n).subset (fun u hu => hu.1.1))]
  have key : ∀ a b : ℝ × ℝ, a ∈ V n → b ∈ V n → a.1 + a.2 = n → b.1 + b.2 = n →
      a.1 < a.2 → b.1 < b.2 → a.1 < b.1 → False := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb ha2 hb2 hau hbu hab
    simp only at ha2 hb2 hau hbu hab
    have hden : 0 < a2 - a1 := by linarith
    have hb2' : b2 = a1 + a2 - b1 := by linarith
    refine not_mem_V_of_openSegment ha.1 (σ_V _ ha).1 ?_ ?_ hb
    · refine ⟨(a2 - b1) / (a2 - a1), (b1 - a1) / (a2 - a1), ?_, ?_, ?_, ?_⟩
      · apply div_pos <;> linarith
      · apply div_pos <;> linarith
      · field_simp; ring
      · simp only [σ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq, hb2']
        constructor <;> field_simp <;> ring
    · intro h
      simp only [Prod.mk.injEq] at h
      linarith
  rintro p ⟨⟨hp, hp2⟩, hpu⟩ q ⟨⟨hq, hq2⟩, hqu⟩
  simp only [L2, Up, mem_ofPred_eq] at hp2 hpu hq2 hqu
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact (key p q hp hq hp2 hq2 hpu hqu h).elim
  · exact Prod.ext h (by linarith)
  · exact (key q p hq hp hq2 hp2 hqu hpu h).elim

/-- **Lemma 2.** For every `n ≥ 3`, `v n = 2 + 2 e + 4 s` where `e ≤ 1` is the number of
corners on the line `x + y = n` with `x < y` (by symmetry, the corners on that line number `2 e`),
and `s` is the number of corners with `x < y` and `x + y < n`. -/
theorem lemma2 {n : ℕ} (hn : 3 ≤ n) :
    v n = 2 + 2 * (V n ∩ L2 n ∩ Up).ncard + 4 * (V n ∩ R1 n).ncard ∧
      (V n ∩ L2 n ∩ Up).ncard ≤ 1 ∧ (V n ∩ L2 n).ncard = 2 * (V n ∩ L2 n ∩ Up).ncard :=
  ⟨by rw [v_eq hn, VL1_card hn, VL2_split hn], VL2_up_le_one hn, VL2_split hn⟩

/-! ## Lemma 3 in general -/

/-- **Lemma 3.** For every `n ≥ 3`, the hull has a corner on `x + y = n` exactly when the
largest value of `y - x` on `P n` is reached at only one point. -/
theorem lemma3 {n : ℕ} (hn : 3 ≤ n) :
    (V n ∩ L2 n ∩ Up).Nonempty ↔
      ∃ p ∈ P n, ∀ q ∈ P n, q ≠ p → lin (-1) 1 q < lin (-1) 1 p := by
  constructor
  · rintro ⟨c, ⟨hc, hc2⟩, hcu⟩
    simp only [L2, Up, mem_ofPred_eq] at hc2 hcu
    have hcP := V_subset_P n hc
    obtain ⟨p1, hp1', hmax'⟩ := (P_finite n).toFinset.exists_max_image (lin (-1) 1)
      ⟨c, (P_finite n).mem_toFinset.2 hcP⟩
    have hp1 : p1 ∈ P n := (P_finite n).mem_toFinset.1 hp1'
    have hmax : ∀ q ∈ P n, lin (-1) 1 q ≤ lin (-1) 1 p1 :=
      fun q hq => hmax' q ((P_finite n).mem_toFinset.2 hq)
    have hM : lin (-1) 1 c ≤ lin (-1) 1 p1 := hmax c hcP
    have step_a : lin (-1) 1 c = lin (-1) 1 p1 := by
      by_contra hne
      have hlt : lin (-1) 1 c < lin (-1) 1 p1 := lt_of_le_of_ne hM hne
      have hm1C : (1/2 : ℝ) • p1 + (1/2 : ℝ) • ρ n p1 ∈ C n :=
        convex_convexHull ℝ _ (P_subset_C n hp1) (P_subset_C n (ρ_P p1 hp1))
          (by norm_num) (by norm_num) (by norm_num)
      have hm2C : σ ((1/2 : ℝ) • p1 + (1/2 : ℝ) • ρ n p1) ∈ C n :=
        C_invariant σ σ_affine σ_P _ hm1C
      obtain ⟨c1, c2⟩ := c
      obtain ⟨a1, a2⟩ := p1
      simp only [lin] at hlt hM
      simp only at hc2 hcu
      have hc2' : c2 = n - c1 := by linarith
      subst hc2'
      have hMpos : 0 < a2 - a1 := by linarith
      refine not_mem_V_of_openSegment hm1C hm2C ?_ ?_ hc
      · refine ⟨((a2 - a1) + (n - 2 * c1)) / (2 * (a2 - a1)),
          ((a2 - a1) - (n - 2 * c1)) / (2 * (a2 - a1)), ?_, ?_, ?_, ?_⟩
        · apply div_pos <;> linarith
        · apply div_pos <;> linarith
        · field_simp; ring
        · simp only [σ, ρ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
          constructor <;> field_simp <;> ring
      · intro h
        simp only [ρ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        linarith
    refine ⟨c, hcP, fun q hq hqc => ?_⟩
    by_contra hge
    push Not at hge
    have hq_le : lin (-1) 1 q ≤ lin (-1) 1 c := by rw [step_a]; exact hmax q hq
    have hqM : lin (-1) 1 q = lin (-1) 1 c := le_antisymm hq_le hge
    obtain ⟨c1, c2⟩ := c
    obtain ⟨q1, q2⟩ := q
    simp only [lin] at hqM
    simp only at hc2
    by_cases hρ : ρ n (q1, q2) = (q1, q2)
    · apply hqc
      simp only [ρ, Prod.mk.injEq] at hρ
      obtain ⟨e1, e2⟩ := hρ
      exact Prod.ext (by simp only; linarith) (by simp only; linarith)
    · refine not_mem_V_of_openSegment (P_subset_C n hq) (P_subset_C n (ρ_P _ hq)) ?_ hqc hc
      refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
      simp only [ρ, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      constructor <;> linarith
  · rintro ⟨p, hp, hstrict⟩
    have hpV : p ∈ V n := mem_V_of_strict hp (-1) 1 hstrict
    have hρp : ρ n p = p := by
      by_contra hne
      have := hstrict (ρ n p) (ρ_P p hp) hne
      simp only [lin, ρ] at this
      linarith
    have h2 : p.1 + p.2 = n := by
      have := congrArg Prod.fst hρp
      simp only [ρ] at this
      linarith
    have hup : p.1 < p.2 := by
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact h
      · exact absurd h (VL2_off_diag hn hpV h2)
      · exfalso
        by_cases h11 : ((1 : ℝ), (1 : ℝ)) = p
        · rw [← h11] at h; norm_num at h
        · have := hstrict _ (lo_mem hn) h11
          simp only [lin] at this
          linarith
    exact ⟨p, ⟨hpV, h2⟩, hup⟩

end Hull

namespace Hull

/-! ## Divisor counts and squares -/

/-- A number `m ≥ 1` has an odd number of divisors exactly when it is a perfect square. -/
lemma numDiv_odd_iff {m : ℕ} (hm : 0 < m) : Odd (numDiv m) ↔ IsSquare m := by
  classical
  have hm0 : m ≠ 0 := hm.ne'
  set D := m.divisors with hD
  set lo := D.filter (fun d => d * d < m) with hlo
  set rest := D.filter (fun d => ¬ d * d < m) with hrest
  set mid := rest.filter (fun d => d * d = m) with hmid
  set hi := rest.filter (fun d => ¬ d * d = m) with hhi
  have h1 : lo.card + rest.card = D.card := Finset.card_filter_add_card_filter_not _
  have h2 : mid.card + hi.card = rest.card := Finset.card_filter_add_card_filter_not _
  have key : ∀ d, d ∣ m → d * (m / d) = m := fun d hd => Nat.mul_div_cancel' hd
  have hlohi : lo.card = hi.card := by
    apply Finset.card_nbij' (fun d => m / d) (fun d => m / d)
    · intro d hd
      rw [Finset.mem_coe] at hd ⊢
      simp only [hlo, hhi, hrest, hD, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdm, -⟩, hlt⟩ := hd
      have he := key d hdm
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
      have hde : d < m / d := by nlinarith
      refine ⟨⟨⟨Nat.div_dvd_of_dvd hdm, hm0⟩, ?_⟩, ?_⟩ <;> nlinarith
    · intro d hd
      rw [Finset.mem_coe] at hd ⊢
      simp only [hlo, hhi, hrest, hD, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨⟨hdm, -⟩, hlt⟩, hne⟩ := hd
      have he := key d hdm
      have hgt : m < d * d := by omega
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
      have hde : m / d < d := by nlinarith
      refine ⟨⟨Nat.div_dvd_of_dvd hdm, hm0⟩, ?_⟩
      nlinarith
    · intro d hd
      rw [Finset.mem_coe] at hd
      simp only [hlo, hD, Finset.mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hm0
    · intro d hd
      rw [Finset.mem_coe] at hd
      simp only [hhi, hrest, hD, Finset.mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1.1 hm0
  have hmid_le : mid.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [hmid, Finset.mem_filter] at ha hb
    exact Nat.mul_self_inj.mp (ha.2.trans hb.2.symm)
  have hmid_sq : 1 ≤ mid.card ↔ IsSquare m := by
    constructor
    · intro h
      obtain ⟨d, hd⟩ := Finset.card_pos.mp h
      simp only [hmid, Finset.mem_filter] at hd
      exact ⟨d, hd.2.symm⟩
    · rintro ⟨r, hr⟩
      apply Finset.card_pos.mpr
      refine ⟨r, ?_⟩
      simp only [hmid, hrest, hD, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨⟨⟨r, hr⟩, hm0⟩, by omega⟩, hr.symm⟩
  rw [Nat.odd_iff, ← hmid_sq]
  unfold numDiv
  rw [← hD]
  omega

lemma numDiv_pos {m : ℕ} (hm : 0 < m) : 1 ≤ numDiv m :=
  Finset.card_pos.2 ⟨m, Nat.mem_divisors_self _ hm.ne'⟩

/-- If `x y ≡ 1 (mod n)` then `x (n - y) ≡ -1 (mod n)`. -/
lemma neg_point {n x y : ℕ} (hy : y ≤ n) (h : x * y % n = 1) : (x * (n - y) + 1) % n = 0 := by
  have hq := Nat.div_add_mod (x * y) n
  rw [h] at hq
  have h1 : x * (n - y) = x * n - x * y := Nat.mul_sub x n y
  have hxyle : x * y ≤ x * n := Nat.mul_le_mul_left x hy
  have e : x * (n - y) + 1 = n * (x - x * y / n) := by
    rw [h1, Nat.mul_sub n x (x * y / n), Nat.mul_comm x n]
    rw [Nat.mul_comm x n] at hxyle
    omega
  rw [e, Nat.mul_mod_right]

/-! ## Theorem 1: the exact rule -/

/-- **Theorem 1.** For every `n ≥ 3`: `v n ≡ 2 (τ(n-1) - 1) (mod 4)` exactly when
"the largest value of `y - x` on `P n` is reached at only one point" holds exactly when
`n - 1` is a perfect square. -/
theorem theorem1 {n : ℕ} (hn : 3 ≤ n) :
    (v n ≡ 2 * (numDiv (n - 1) - 1) [MOD 4]) ↔
      ((∃ p ∈ P n, ∀ q ∈ P n, q ≠ p → lin (-1) 1 q < lin (-1) 1 p) ↔ IsSquare (n - 1)) := by
  obtain ⟨hv, hle, -⟩ := lemma2 hn
  have hfin : (V n ∩ L2 n ∩ Up).Finite := (V_finite n).subset (fun u hu => hu.1.1)
  rw [← lemma3 hn, ← numDiv_odd_iff (by omega : 0 < n - 1), ← Set.ncard_pos hfin, Nat.odd_iff]
  have hτ := numDiv_pos (by omega : 0 < n - 1)
  unfold Nat.ModEq
  rw [hv]
  generalize (V n ∩ L2 n ∩ Up).ncard = e at hle ⊢
  generalize numDiv (n - 1) = t at hτ ⊢
  generalize (V n ∩ R1 n).ncard = s
  omega

/-! ## Theorem 2: moduli `k^2 + 1` -/

/-- **Theorem 2.** The congruence holds for every `n = k^2 + 1` with `k ≥ 2`. -/
theorem theorem2 {k : ℕ} (hk : 2 ≤ k) :
    v (k * k + 1) ≡ 2 * (numDiv (k * k + 1 - 1) - 1) [MOD 4] := by
  have hkk : 2 * k ≤ k * k := by nlinarith
  have hn : 3 ≤ k * k + 1 := by omega
  rw [theorem1 hn]
  have hsq : IsSquare (k * k + 1 - 1) := ⟨k, by omega⟩
  simp only [hsq, iff_true]
  have hle : k ≤ k * k + 1 := by omega
  have hmod : k * (k * k + 1 - k) % (k * k + 1) = 1 := by
    have e : k * (k * k + 1 - k) = (k * k + 1) * (k - 1) + 1 := by
      zify [hle, (by omega : 1 ≤ k)]
      ring
    rw [e, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨((k : ℝ), ((k * k + 1 - k : ℕ) : ℝ)),
    ⟨k, k * k + 1 - k, by omega, by omega, by omega, by omega, hmod, rfl⟩, ?_⟩
  rintro q ⟨x, y, hx1, hxn, hy1, hyn, hxy, rfl⟩ hne
  have hz := neg_point (show y ≤ k * k + 1 by omega) hxy
  obtain ⟨hsum, heq⟩ := Arith.square_plus_one k x (k * k + 1 - y) hx1 (by omega) hz
  have hstrict : 2 * k < x + (k * k + 1 - y) := by
    rcases Nat.lt_or_ge (2 * k) (x + (k * k + 1 - y)) with h | h
    · exact h
    · exfalso
      obtain ⟨hxk, h2⟩ := heq (by omega)
      apply hne
      have hy' : y = k * k + 1 - k := by omega
      rw [hxk, hy']
  have hr : (x : ℝ) + ((k * k + 1 : ℕ) : ℝ) - y > 2 * k := by
    have h' : ((2 * k : ℕ) : ℝ) < ((x + (k * k + 1 - y) : ℕ) : ℝ) := by exact_mod_cast hstrict
    push_cast [Nat.cast_sub (show y ≤ k * k + 1 by omega)] at h'
    push_cast
    linarith
  simp only [lin]
  push_cast [Nat.cast_sub hle] at hr ⊢
  linarith

/-! ## Theorem 3, step 1 -/

/-- **Theorem 3, step 1.** If `-1` is not a square modulo `n`, the congruence holds at `n`.
(Such `n` include every `n` with a prime factor `≡ 3 (mod 4)`; the set of the other `n`
has density 0, a classical fact that is not formalised here.) -/
theorem theorem3_step1 {n : ℕ} (hn : 3 ≤ n) (h : ¬ ∃ a : ℕ, (a * a + 1) % n = 0) :
    v n ≡ 2 * (numDiv (n - 1) - 1) [MOD 4] := by
  rw [theorem1 hn]
  refine iff_of_false ?_ ?_
  · intro hmax
    obtain ⟨c, ⟨hc, hc2⟩, -⟩ := (lemma3 hn).2 hmax
    obtain ⟨a, b, ha1, han, hb1, hbn, hab, rfl⟩ := V_subset_P n hc
    simp only [L2, mem_ofPred_eq] at hc2
    have hs : a + b = n := by exact_mod_cast hc2
    have := neg_point (show b ≤ n by omega) hab
    rw [show n - b = a by omega] at this
    exact h ⟨a, this⟩
  · rintro ⟨r, hr⟩
    apply h
    refine ⟨r, ?_⟩
    rw [← hr, Nat.sub_add_cancel (by omega), Nat.mod_self]

end Hull

#print axioms Hull.counterexample
#print axioms Hull.lemma2
#print axioms Hull.lemma3
#print axioms Hull.theorem1
#print axioms Hull.theorem2
#print axioms Hull.theorem3_step1
