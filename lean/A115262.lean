import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# OEIS A115262: Peter Bala's Conjecture 1 (6 Dec 2026)

A115262 ("Correlation triangle for n+1") is the triangle
`T(n,k) = Sum_{j=0..n} [j<=k]*(k-j+1)*[j<=n-k]*(n-k-j+1)`, `0 <= k <= n`.
Its row polynomials are `R_n(y) = Sum_{k=0..n} T(n,k) y^k`.

**Conjecture 1 (Bala).** All zeros of every row polynomial lie on the unit circle.

**Main theorem.** `A115262.bala_conjecture_1 : ∀ n (y : ℂ), (R n).eval y = 0 → ‖y‖ = 1`.

Proof outline.
1. `key_identity`: `(X - 1) * R n = 2 * X * P' - (n + 1) * P`, where
   `P = (1 + X + ... + X^(a-1)) * (1 + X + ... + X^(b-1))`,
   `a = ⌊(n+3)/2⌋`, `b = ⌊(n+4)/2⌋`.
   It is proved by multiplying both sides by `(X - 1)^3` and checking closed forms.
2. Every zero of `P` is a root of unity, so it lies on the unit circle.
3. `unit_circle_lemma`: if all zeros `w` of `P` have `|w| = 1`, then every zero `y` of
   `2 y P'(y) - N P(y)` (`N = deg P`) has `|y| = 1`, because
   `2 y P'(y) / P(y) - N = Σ (y + w)/(y - w)` and `Re((y + w)/(y - w)) = (|y|^2 - 1)/|y - w|^2`.
-/

open Polynomial Finset

namespace A115262

/-! ## Definitions, exactly as in the OEIS entry -/

/-- `T(n,k) = Sum_{j=0..n} [j<=k]*(k-j+1)*[j<=n-k]*(n-k-j+1)` (OEIS A115262). -/
def T (n k : ℕ) : ℕ :=
  ∑ j ∈ range (n + 1), if j ≤ k ∧ j ≤ n - k then (k - j + 1) * (n - k - j + 1) else 0

/-- The first 30 terms of the OEIS entry, read by rows. -/
theorem oeis_data :
    ((List.range 8).flatMap fun n => (List.range (n + 1)).map (T n)).take 30 =
      [1, 2, 2, 3, 5, 3, 4, 8, 8, 4, 5, 11, 14, 11, 5, 6, 14, 20, 20, 14, 6,
        7, 17, 26, 30, 26, 17, 7, 8, 20] := by
  decide

/-- Row polynomial `R_n(y) = Sum_{k=0..n} T(n,k) y^k`, over `ℂ`. -/
noncomputable def R (n : ℕ) : ℂ[X] :=
  ∑ k ∈ range (n + 1), C (T n k : ℂ) * X ^ k

/-! ## Step 1: a recurrence for the rows -/

/-- `B s = Sum_{i=0..s} (i+1)(s+1-i) X^i`. -/
noncomputable def B (s : ℕ) : ℂ[X] :=
  ∑ i ∈ range (s + 1), C (((i + 1) * (s + 1 - i) : ℕ) : ℂ) * X ^ i

/-- `A t = Sum_{i=0..t} (i+1) X^i`. -/
noncomputable def A (t : ℕ) : ℂ[X] :=
  ∑ i ∈ range (t + 1), C (((i + 1 : ℕ)) : ℂ) * X ^ i

lemma coeff_sum_C_mul_X_pow (f : ℕ → ℂ) (N k : ℕ) :
    (∑ i ∈ range N, C (f i) * X ^ i).coeff k = if k < N then f k else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

lemma T_zero (n : ℕ) : T n 0 = n + 1 := by
  unfold T
  rw [Finset.sum_range_succ']
  rw [Finset.sum_eq_zero]
  · simp
  · intro j _
    simp

lemma T_self (n : ℕ) : T n n = n + 1 := by
  unfold T
  rw [Finset.sum_range_succ']
  rw [Finset.sum_eq_zero]
  · simp
  · intro j _
    simp

lemma T_succ_succ (n k : ℕ) (hk : k ≤ n) :
    T (n + 2) (k + 1) = T n k + (k + 2) * (n + 2 - k) := by
  unfold T
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have hlast : (if n + 1 + 1 ≤ k + 1 ∧ n + 1 + 1 ≤ n + 2 - (k + 1) then
      (k + 1 - (n + 1 + 1) + 1) * (n + 2 - (k + 1) - (n + 1 + 1) + 1) else 0) = 0 := by
    rw [if_neg]; omega
  have hfirst : (if 0 ≤ k + 1 ∧ 0 ≤ n + 2 - (k + 1) then
      (k + 1 - 0 + 1) * (n + 2 - (k + 1) - 0 + 1) else 0) = (k + 2) * (n + 2 - k) := by
    rw [if_pos (by omega)]
    have e1 : k + 1 - 0 + 1 = k + 2 := by omega
    have e2 : n + 2 - (k + 1) - 0 + 1 = n + 2 - k := by omega
    rw [e1, e2]
  rw [hlast, hfirst, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j ≤ k ∧ j ≤ n - k
  · rw [if_pos (by omega), if_pos h]
    have e1 : k + 1 - (j + 1) + 1 = k - j + 1 := by omega
    have e2 : n + 2 - (k + 1) - (j + 1) + 1 = n - k - j + 1 := by omega
    rw [e1, e2]
  · rw [if_neg (by omega), if_neg h]

lemma coeff_R (n k : ℕ) : (R n).coeff k = if k < n + 1 then (T n k : ℂ) else 0 :=
  coeff_sum_C_mul_X_pow (fun k => (T n k : ℂ)) (n + 1) k

lemma coeff_B (s k : ℕ) :
    (B s).coeff k = if k < s + 1 then (((k + 1) * (s + 1 - k) : ℕ) : ℂ) else 0 :=
  coeff_sum_C_mul_X_pow (fun i => (((i + 1) * (s + 1 - i) : ℕ) : ℂ)) (s + 1) k

/-- `R_{n+2} = X R_n + B_{n+2}`. -/
lemma R_rec (n : ℕ) : R (n + 2) = X * R n + B (n + 2) := by
  ext k
  rw [coeff_add]
  rcases k with _ | k
  · rw [coeff_X_mul_zero, coeff_R, coeff_B, if_pos (by omega), if_pos (by omega), T_zero]
    push_cast
    ring
  · rw [coeff_X_mul, coeff_R, coeff_R, coeff_B]
    by_cases hk : k ≤ n
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), T_succ_succ n k hk]
      have e : n + 2 + 1 - (k + 1) = n + 2 - k := by omega
      rw [e]
      push_cast
      ring
    · by_cases hk2 : k = n + 1
      · subst hk2
        rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        have h1 : T (n + 2) (n + 1 + 1) = n + 3 := by
          rw [show n + 1 + 1 = n + 2 by omega, T_self]
        rw [h1]
        have e : n + 2 + 1 - (n + 1 + 1) = 1 := by omega
        rw [e]
        push_cast
        ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp

/-- `B_{s+1} = B_s + A_{s+1}`. -/
lemma B_succ (s : ℕ) : B (s + 1) = B s + A (s + 1) := by
  unfold B A
  rw [Finset.sum_range_succ (fun i => C (((i + 1) * (s + 1 + 1 - i) : ℕ) : ℂ) * X ^ i) (s + 1)]
  rw [Finset.sum_range_succ (fun i => C (((i + 1 : ℕ)) : ℂ) * X ^ i) (s + 1)]
  have h1 : ∀ i ∈ range (s + 1),
      C (((i + 1) * (s + 1 + 1 - i) : ℕ) : ℂ) * X ^ i =
        C (((i + 1) * (s + 1 - i) : ℕ) : ℂ) * X ^ i + C (((i + 1 : ℕ)) : ℂ) * X ^ i := by
    intro i hi
    rw [Finset.mem_range] at hi
    have e : (i + 1) * (s + 1 + 1 - i) = (i + 1) * (s + 1 - i) + (i + 1) := by
      have : s + 1 + 1 - i = (s + 1 - i) + 1 := by omega
      rw [this]; ring
    rw [e, Nat.cast_add, C_add, add_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have e2 : s + 1 + 1 - (s + 1) = 1 := by omega
  have hterm : C (((s + 1 + 1) * (s + 1 + 1 - (s + 1)) : ℕ) : ℂ) * X ^ (s + 1) =
      C (((s + 1 + 1 : ℕ)) : ℂ) * X ^ (s + 1) := by
    rw [e2, mul_one]
  rw [hterm]
  ring

/-! ## Step 2: closed forms after multiplying by powers of `(X - 1)` -/

lemma A_closed (t : ℕ) :
    (X - 1) ^ 2 * A t = 1 - ((t : ℂ[X]) + 2) * X ^ (t + 1) + ((t : ℂ[X]) + 1) * X ^ (t + 2) := by
  induction t with
  | zero =>
    simp [A]
    ring
  | succ t ih =>
    have hA : A (t + 1) = A t + C (((t + 1 + 1 : ℕ)) : ℂ) * X ^ (t + 1) := by
      unfold A
      rw [Finset.sum_range_succ]
    rw [hA, mul_add, ih]
    push_cast
    simp only [map_add, map_natCast, map_one]
    ring

lemma B_closed (s : ℕ) :
    (X - 1) ^ 4 * B s = (X - 1) * (3 * X - 1) + (s : ℂ[X]) * (X - 1) ^ 2 +
      X ^ (s + 2) * (((s : ℂ[X]) + 1) * X ^ 2 - (2 * (s : ℂ[X]) + 4) * X + ((s : ℂ[X]) + 3)) := by
  induction s with
  | zero =>
    simp [B]
    ring
  | succ s ih =>
    rw [B_succ, mul_add, ih]
    have h2 : (X - 1) ^ 4 * A (s + 1) = (X - 1) ^ 2 * ((X - 1) ^ 2 * A (s + 1)) := by ring
    rw [h2, A_closed]
    push_cast
    ring

/-- The common right-hand side `E(n)`, with `Xa = X^a`, `Xb = X^b`, `N = n + 1`. -/
noncomputable def E (a b : ℕ) (N : ℂ[X]) : ℂ[X] :=
  2 * (X - 1) * ((a : ℂ[X]) * X ^ a * (X ^ b - 1) + (b : ℂ[X]) * X ^ b * (X ^ a - 1)) -
    4 * X * (X ^ a - 1) * (X ^ b - 1) - N * (X - 1) * (X ^ a - 1) * (X ^ b - 1)

lemma R_closed_even (m : ℕ) :
    (X - 1) ^ 4 * R (2 * m) = E (m + 1) (m + 2) (2 * (m : ℂ[X]) + 1) := by
  induction m with
  | zero =>
    have h0 : R 0 = 1 := by
      simp [R, T]
    simp only [Nat.mul_zero, h0, E]
    push_cast
    ring
  | succ m ih =>
    have e : 2 * (m + 1) = 2 * m + 2 := by ring
    rw [e, R_rec, mul_add, B_closed]
    have h2 : (X - 1) ^ 4 * (X * R (2 * m)) = X * ((X - 1) ^ 4 * R (2 * m)) := by ring
    rw [h2, ih]
    simp only [E]
    push_cast
    ring

lemma R_closed_odd (m : ℕ) :
    (X - 1) ^ 4 * R (2 * m + 1) = E (m + 2) (m + 2) (2 * (m : ℂ[X]) + 2) := by
  induction m with
  | zero =>
    have h1 : R 1 = 2 + 2 * X := by
      have t0 : T 1 0 = 2 := by decide
      have t1 : T 1 1 = 2 := by decide
      simp [R, Finset.sum_range_succ, t0, t1]
    simp only [Nat.mul_zero, Nat.zero_add, h1, E]
    push_cast
    ring
  | succ m ih =>
    have e : 2 * (m + 1) + 1 = 2 * m + 1 + 2 := by ring
    rw [e, R_rec, mul_add, B_closed]
    have h2 : (X - 1) ^ 4 * (X * R (2 * m + 1)) = X * ((X - 1) ^ 4 * R (2 * m + 1)) := by ring
    rw [h2, ih]
    simp only [E]
    push_cast
    ring

/-! ## Step 3: the key identity `(X - 1) R_n = 2 X P' - (n + 1) P` -/

/-- `g a = 1 + X + ... + X^(a-1)`. -/
noncomputable def g (a : ℕ) : ℂ[X] := ∑ i ∈ range a, X ^ i

/-- `P n = g(⌊(n+3)/2⌋) * g(⌊(n+4)/2⌋)`. -/
noncomputable def P (n : ℕ) : ℂ[X] := g ((n + 3) / 2) * g ((n + 4) / 2)

/-- `Q n = 2 X P' - (n + 1) P`. -/
noncomputable def Q (n : ℕ) : ℂ[X] := 2 * X * derivative (P n) - ((n : ℂ[X]) + 1) * P n

lemma g_mul (a : ℕ) : (X - 1) * g a = X ^ a - 1 := by
  rw [mul_comm]; exact geom_sum_mul X a

lemma g_deriv (m : ℕ) : g (m + 1) + (X - 1) * derivative (g (m + 1)) = ((m : ℂ[X]) + 1) * X ^ m := by
  have h := congrArg derivative (g_mul (m + 1))
  rw [derivative_mul, derivative_sub, derivative_X, derivative_one, derivative_sub,
    derivative_X_pow, derivative_one] at h
  simp only [sub_zero, one_mul, Nat.add_sub_cancel] at h
  rw [h, map_natCast]
  push_cast
  ring

/-- The general certificate: `(X - 1)^3 * (2 X (gA' gB + gA gB') - N gA gB) = E`. -/
lemma cube_mul_Q_aux (ma mb : ℕ) (N : ℂ[X]) :
    (X - 1) ^ 3 * (2 * X * derivative (g (ma + 1) * g (mb + 1)) - N * (g (ma + 1) * g (mb + 1))) =
      E (ma + 1) (mb + 1) N := by
  have hA := g_mul (ma + 1)
  have hB := g_mul (mb + 1)
  have hA' := g_deriv ma
  have hB' := g_deriv mb
  rw [derivative_mul]
  simp only [E]
  push_cast
  set gA := g (ma + 1)
  set gB := g (mb + 1)
  set dA := derivative gA
  set dB := derivative gB
  linear_combination (2 * X * (X - 1) ^ 2 * gB) * hA' + (2 * X * (X - 1) ^ 2 * gA) * hB' +
    ((X - 1) * (-gB * N * X + gB * N - 4 * gB * X + 2 * X * X ^ mb * ((mb : ℂ[X]) + 1))) * hA +
    (-N * X * X ^ (ma + 1) + N * X + N * X ^ (ma + 1) - N + 2 * X ^ 2 * X ^ ma * ((ma : ℂ[X]) + 1)
      - 4 * X * X ^ (ma + 1) - 2 * X * X ^ ma * ((ma : ℂ[X]) + 1) + 4 * X) * hB

lemma cube_mul_Q (n : ℕ) : (X - 1) ^ 3 * Q n = (X - 1) ^ 4 * R n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have ha : (2 * m + 3) / 2 = m + 1 := by omega
    have hb : (2 * m + 4) / 2 = m + 1 + 1 := by omega
    rw [R_closed_even]
    unfold Q P
    rw [ha, hb, cube_mul_Q_aux]
    push_cast
    ring_nf
  · have ha : (2 * m + 1 + 3) / 2 = m + 1 + 1 := by omega
    have hb : (2 * m + 1 + 4) / 2 = m + 1 + 1 := by omega
    rw [R_closed_odd]
    unfold Q P
    rw [ha, hb, cube_mul_Q_aux]
    push_cast
    ring_nf

/-- **Key identity.** `(X - 1) * R_n = 2 X P_n' - (n + 1) P_n`. -/
theorem key_identity (n : ℕ) : (X - 1) * R n = Q n := by
  have h := cube_mul_Q n
  have hne : ((X - 1 : ℂ[X]) ^ 3) ≠ 0 := pow_ne_zero 3 (by simpa using X_sub_C_ne_zero (1 : ℂ))
  apply mul_left_cancel₀ hne
  rw [h]
  ring

/-! ## Step 5: the unit-circle lemma for `2 X F' - (deg F) F` -/

/-- `F s = ∏_{w ∈ s} (X - w)`. -/
noncomputable def F (s : Multiset ℂ) : ℂ[X] := (s.map fun a => X - C a).prod

/-- `G s = 2 X F' - (card s) F`. -/
noncomputable def G (s : Multiset ℂ) : ℂ[X] :=
  2 * X * derivative (F s) - (Multiset.card s : ℂ[X]) * F s

lemma G_cons (w : ℂ) (s : Multiset ℂ) :
    G (w ::ₘ s) = (X - C w) * G s + (X + C w) * F s := by
  simp only [G, F, Multiset.map_cons, Multiset.prod_cons, derivative_mul, derivative_sub,
    derivative_X, derivative_C, sub_zero, one_mul, Multiset.card_cons]
  push_cast
  ring

lemma eval_F (s : Multiset ℂ) (y : ℂ) : (F s).eval y = (s.map fun w => y - w).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [F]
  | cons w s ih =>
    simp only [F, Multiset.map_cons, Multiset.prod_cons, eval_mul, eval_sub, eval_X, eval_C] at ih ⊢
    rw [ih]

lemma eval_G (s : Multiset ℂ) (y : ℂ) (hy : ∀ w ∈ s, y ≠ w) :
    (G s).eval y = (F s).eval y * (s.map fun w => (y + w) / (y - w)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [G, F]
  | cons w s ih =>
    have hyw : y - w ≠ 0 := sub_ne_zero.mpr (hy w (Multiset.mem_cons_self w s))
    have ih' := ih (fun w' hw' => hy w' (Multiset.mem_cons_of_mem hw'))
    rw [G_cons, eval_add, eval_mul, eval_mul, ih']
    simp only [F, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, eval_mul, eval_sub,
      eval_add, eval_X, eval_C]
    field_simp
    ring

lemma re_term_pos (y w : ℂ) (hw : ‖w‖ = 1) (hy : 1 < ‖y‖) :
    0 < ((y + w) / (y - w)).re := by
  have hyw : y - w ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h] at hy
    linarith
  have hn : 0 < Complex.normSq (y - w) := Complex.normSq_pos.mpr hyw
  rw [Complex.div_re, ← add_div]
  apply div_pos _ hn
  have hw2 : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hw]; norm_num
  have hy2 : 1 < y.re * y.re + y.im * y.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    nlinarith [norm_nonneg y]
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
  nlinarith

lemma re_term_neg (y w : ℂ) (hw : ‖w‖ = 1) (hy : ‖y‖ < 1) :
    ((y + w) / (y - w)).re < 0 := by
  have hyw : y - w ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h] at hy
    linarith
  have hn : 0 < Complex.normSq (y - w) := Complex.normSq_pos.mpr hyw
  rw [Complex.div_re, ← add_div]
  apply div_neg_of_neg_of_pos _ hn
  have hw2 : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hw]; norm_num
  have hy2 : y.re * y.re + y.im * y.im < 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    nlinarith [norm_nonneg y]
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
  nlinarith

lemma re_msum (s : Multiset ℂ) (f : ℂ → ℂ) :
    (s.map f).sum.re = (s.map fun w => (f w).re).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

lemma msum_nonneg (t : Multiset ℝ) (h : ∀ x ∈ t, 0 ≤ x) : 0 ≤ t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons]
    have h1 := h a (Multiset.mem_cons_self a t)
    have h2 := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    linarith

lemma msum_nonpos (t : Multiset ℝ) (h : ∀ x ∈ t, x ≤ 0) : t.sum ≤ 0 := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons]
    have h1 := h a (Multiset.mem_cons_self a t)
    have h2 := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    linarith

lemma sum_re_ne_zero (s : Multiset ℂ) (hs : s ≠ 0) (hw : ∀ w ∈ s, ‖w‖ = 1) (y : ℂ)
    (hy : ‖y‖ ≠ 1) : (s.map fun w => (y + w) / (y - w)).sum ≠ 0 := by
  intro h0
  have hre : (s.map fun w => ((y + w) / (y - w)).re).sum = 0 := by
    rw [← re_msum s (fun w => (y + w) / (y - w)), h0, Complex.zero_re]
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hs
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.map_cons, Multiset.sum_cons] at hre
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have h1 := re_term_neg y x (hw x (Multiset.mem_cons_self x t)) hlt
    have h2 : (t.map fun w => ((y + w) / (y - w)).re).sum ≤ 0 := by
      apply msum_nonpos
      intro z hz
      obtain ⟨w, hwt, rfl⟩ := Multiset.mem_map.mp hz
      exact (re_term_neg y w (hw w (Multiset.mem_cons_of_mem hwt)) hlt).le
    linarith
  · have h1 := re_term_pos y x (hw x (Multiset.mem_cons_self x t)) hgt
    have h2 : 0 ≤ (t.map fun w => ((y + w) / (y - w)).re).sum := by
      apply msum_nonneg
      intro z hz
      obtain ⟨w, hwt, rfl⟩ := Multiset.mem_map.mp hz
      exact (re_term_pos y w (hw w (Multiset.mem_cons_of_mem hwt)) hgt).le
    linarith

/-- If all zeros of `F = ∏ (X - w)` lie on the unit circle, so do all zeros of `2 X F' - deg(F) F`. -/
theorem unit_circle_lemma (s : Multiset ℂ) (hs : s ≠ 0) (hw : ∀ w ∈ s, ‖w‖ = 1) (y : ℂ)
    (hy : (G s).eval y = 0) : ‖y‖ = 1 := by
  by_contra hne
  have hys : ∀ w ∈ s, y ≠ w := fun w hws h => hne (h ▸ hw w hws)
  rw [eval_G s y hys] at hy
  rcases mul_eq_zero.mp hy with h | h
  · rw [eval_F] at h
    rw [Multiset.prod_eq_zero_iff] at h
    obtain ⟨w, hws, hw0⟩ := Multiset.mem_map.mp h
    exact hys w hws (sub_eq_zero.mp hw0)
  · exact sum_re_ne_zero s hs hw y hne h

/-! ## Step 6: `P` is a product of linear factors at roots of unity -/

/-- The `k`-th roots of unity other than `1`, as a multiset. -/
noncomputable def U (k : ℕ) : Multiset ℂ := (nthRoots k (1 : ℂ)).erase 1

lemma card_nthRoots_one_eq (k : ℕ) (hk : k ≠ 0) : Multiset.card (nthRoots k (1 : ℂ)) = k :=
  (Complex.isPrimitiveRoot_exp k hk).card_nthRoots_one

lemma one_mem_nthRoots' (k : ℕ) (hk : 0 < k) : (1 : ℂ) ∈ nthRoots k (1 : ℂ) := by
  rw [mem_nthRoots hk, one_pow]

lemma F_add (s t : Multiset ℂ) : F (s + t) = F s * F t := by
  simp [F, Multiset.map_add, Multiset.prod_add]

lemma F_cons (w : ℂ) (s : Multiset ℂ) : F (w ::ₘ s) = (X - C w) * F s := by
  simp [F]

lemma X_pow_sub_one_eq_F (k : ℕ) (hk : 0 < k) : (X ^ k - 1 : ℂ[X]) = F (nthRoots k (1 : ℂ)) := by
  have hmonic : (X ^ k - C (1 : ℂ)).Monic := monic_X_pow_sub_C 1 hk.ne'
  have hcard : Multiset.card (X ^ k - C (1 : ℂ)).roots = (X ^ k - C (1 : ℂ)).natDegree := by
    rw [natDegree_X_pow_sub_C]
    exact card_nthRoots_one_eq k hk.ne'
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmonic hcard
  rw [F]
  rw [← C_1]
  exact h.symm

lemma g_eq_F (k : ℕ) (hk : 0 < k) : g k = F (U k) := by
  have hX1 : (X - 1 : ℂ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℂ)
  apply mul_left_cancel₀ hX1
  rw [g_mul, X_pow_sub_one_eq_F k hk, U]
  conv_lhs => rw [← Multiset.cons_erase (one_mem_nthRoots' k hk)]
  rw [F_cons, C_1]

lemma U_norm (k : ℕ) (hk : 0 < k) (w : ℂ) (hw : w ∈ U k) : ‖w‖ = 1 := by
  have hw' : w ^ k = 1 := (mem_nthRoots hk).mp (Multiset.mem_of_mem_erase hw)
  have h2 : ‖w‖ ^ k = 1 := by rw [← norm_pow, hw', norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) hk.ne').mp h2

lemma card_U (k : ℕ) (hk : 0 < k) : Multiset.card (U k) = k - 1 := by
  rw [U, Multiset.card_erase_of_mem (one_mem_nthRoots' k hk), card_nthRoots_one_eq k hk.ne']
  rfl

/-! ## Main theorem -/

/-- **Bala's Conjecture 1 for OEIS A115262.** Every complex zero of every row polynomial
`R_n(y) = Sum_{k=0..n} T(n,k) y^k` lies on the unit circle. -/
theorem bala_conjecture_1 (n : ℕ) (y : ℂ) (hy : (R n).eval y = 0) : ‖y‖ = 1 := by
  have ha : 0 < (n + 3) / 2 := by omega
  have hb : 0 < (n + 4) / 2 := by omega
  have hP : P n = F (U ((n + 3) / 2) + U ((n + 4) / 2)) := by
    rw [P, g_eq_F _ ha, g_eq_F _ hb, F_add]
  have hcard : Multiset.card (U ((n + 3) / 2) + U ((n + 4) / 2)) = n + 1 := by
    rw [Multiset.card_add, card_U _ ha, card_U _ hb]
    omega
  have hQ : Q n = G (U ((n + 3) / 2) + U ((n + 4) / 2)) := by
    rw [Q, G, hP, hcard]
    push_cast
    ring
  have hGy : (G (U ((n + 3) / 2) + U ((n + 4) / 2))).eval y = 0 := by
    rw [← hQ, ← key_identity, eval_mul, hy, mul_zero]
  have hs0 : U ((n + 3) / 2) + U ((n + 4) / 2) ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  have hw : ∀ w ∈ U ((n + 3) / 2) + U ((n + 4) / 2), ‖w‖ = 1 := by
    intro w hw
    rcases Multiset.mem_add.mp hw with h | h
    · exact U_norm _ ha w h
    · exact U_norm _ hb w h
  exact unit_circle_lemma _ hs0 hw y hGy

end A115262

#print axioms A115262.bala_conjecture_1
#print axioms A115262.key_identity
#print axioms A115262.unit_circle_lemma
#print axioms A115262.oeis_data
