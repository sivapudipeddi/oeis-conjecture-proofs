/-
OEIS A403966 (Peter Luschny, 20 Dec 2026):

    a(n) = n# * Sum_{k=0..n-1} k# * Bernoulli(k, 1),

where k# is the primorial (product of the primes <= k) and Bernoulli(k, x) is
the k-th Bernoulli polynomial.  The entry conjectures that a(n) is squarefree
for n >= 7.

This file proves that the conjecture is false: 1709^2 divides a(1589).

Layout
  Part 1  the definition of a(n), from Mathlib's `primorial` and `Polynomial.bernoulli`;
          a(n) is an integer for every n; the 26 terms listed in the OEIS entry
  Part 2  congruences modulo M = 1709^3 for rational numbers
  Part 3  the recurrence for B_{2j}/(2j)! and the check of the residue tables
  Part 4  the sum, the primorial, and the residue of a(1589)
  Part 5  the counterexample
-/
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

set_option maxRecDepth 100000

open Finset

namespace A403966

/-! ## Part 1: the sequence -/

/-- The formula in the OEIS entry, read literally as a rational number:
`n# * Sum_{k=0..n-1} k# * Bernoulli(k, 1)`. -/
noncomputable def aRat (n : ℕ) : ℚ :=
  (primorial n : ℚ) * ∑ k ∈ range n, (primorial k : ℚ) * (Polynomial.bernoulli k).eval 1

/-- OEIS A403966 as an integer sequence.  `a_cast` below shows that nothing is lost:
the rational number `aRat n` is an integer for every `n`. -/
noncomputable def a (n : ℕ) : ℤ := (aRat n).num

theorem aRat_eq (n : ℕ) :
    aRat n = (primorial n : ℚ) * ∑ k ∈ range n, (primorial k : ℚ) * bernoulli' k := by
  simp only [aRat, Polynomial.bernoulli_eval_one]

/-- `n# * B_k(1)` is an integer for `k < n` (by the von Staudt–Clausen theorem). -/
theorem primorial_mul_bernoulli_int {n k : ℕ} (hk : k < n) :
    ∃ z : ℤ, (primorial n : ℚ) * bernoulli' k = z := by
  have key : ∀ p : ℕ, p.Prime → p ≤ n → ∃ z : ℤ, (primorial n : ℚ) * (1 / (p : ℚ)) = z := by
    intro p hp hpn
    obtain ⟨c, hc⟩ := (hp.dvd_primorial_iff).2 hpn
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    refine ⟨c, ?_⟩
    rw [hc]
    push_cast
    field_simp
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
    rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)] at hz
    have hsum : ∃ w : ℤ, (primorial n : ℚ) *
        ∑ p ∈ range (2 * m + 2) with p.Prime ∧ (p - 1) ∣ 2 * m, (1 : ℚ) / p = w := by
      rw [mul_sum]
      refine Finset.sum_induction _ (fun x : ℚ => ∃ w : ℤ, x = w) ?_ ⟨0, by simp⟩ ?_
      · rintro x y ⟨u, rfl⟩ ⟨v, rfl⟩
        exact ⟨u + v, by push_cast; ring⟩
      · intro p hp
        simp only [mem_filter, mem_range] at hp
        exact key p hp.2.1 (by omega)
    obtain ⟨w, hw⟩ := hsum
    refine ⟨primorial n * z - w, ?_⟩
    push_cast
    rw [← hw, hz]
    ring
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using key 2 Nat.prime_two (by omega)
    · exact ⟨0, by rw [bernoulli'_eq_zero_of_odd ⟨m, rfl⟩ (by omega)]; simp⟩

/-- The formula always gives an integer. -/
theorem aRat_int (n : ℕ) : ∃ z : ℤ, aRat n = z := by
  rw [aRat_eq, mul_sum]
  refine Finset.sum_induction _ (fun x : ℚ => ∃ w : ℤ, x = w) ?_ ⟨0, by simp⟩ ?_
  · rintro x y ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, by push_cast; ring⟩
  · intro k hk
    obtain ⟨z, hz⟩ := primorial_mul_bernoulli_int (mem_range.1 hk)
    refine ⟨primorial k * z, ?_⟩
    push_cast
    rw [← hz]
    ring

/-- `a n` is exactly the value of the OEIS formula. -/
theorem a_cast (n : ℕ) : (a n : ℚ) = aRat n := by
  obtain ⟨z, hz⟩ := aRat_int n
  rw [a, hz, Rat.num_intCast]

theorem a_eq_of_aRat {n : ℕ} {z : ℤ} (h : aRat n = z) : a n = z := by
  rw [a, h, Rat.num_intCast]

/-! ### Primorials by trial division -/

/-- Trial division by the primes below 41; decides primality below `41^2 = 1681`. -/
def isp (k : ℕ) : Bool :=
  Nat.ble 2 k && [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].all
    (fun q => !(Nat.beq (k % q) 0) || Nat.beq k q)

theorem isp_iff {k : ℕ} (hk : k < 1681) : isp k = true ↔ k.Prime := by
  constructor
  · intro h
    simp only [isp, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Nat.beq_eq] at h
    obtain ⟨h2, hall⟩ := h
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hlt : k.minFac < 41 := by nlinarith
    have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
    have hd : k.minFac ∣ k := Nat.minFac_dvd k
    have hmem : k.minFac ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] := by
      generalize k.minFac = q at hlt hp
      interval_cases q <;> first | decide | (exfalso; revert hp; norm_num)
    rcases hall _ hmem with h' | h'
    · rw [Nat.mod_eq_zero_of_dvd hd] at h'
      simp at h'
    · exact hnp (h' ▸ hp)
  · intro h
    simp only [isp, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Nat.beq_eq]
    refine ⟨h.two_le, fun q hq => ?_⟩
    by_cases hd : q ∣ k
    · right
      have hq1 : q ≠ 1 := by
        rintro rfl
        simp at hq
      exact ((Nat.dvd_prime h).1 hd).resolve_left hq1 |>.symm
    · left
      have : k % q ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
      rw [← Bool.not_eq_true, Nat.beq_eq]
      exact this

/-- The factor by which the primorial grows at `k`. -/
def qf (k : ℕ) : ℕ := bif isp k then k else 1

theorem primorial_step {k : ℕ} (hk : k + 1 < 1681) :
    primorial (k + 1) = qf (k + 1) * primorial k := by
  unfold primorial qf
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases hp : (k + 1).Prime
  · rw [if_pos hp, Finset.prod_insert (by simp), (isp_iff hk).2 hp]
    rfl
  · have : isp (k + 1) = false := by
      rw [← Bool.not_eq_true, isp_iff hk]
      exact hp
    rw [if_neg hp, this]
    simp

/-- The primorial as a recursive function. -/
def pr : ℕ → ℕ
  | 0 => 1
  | k + 1 => qf (k + 1) * pr k

theorem primorial_eq_pr : ∀ {k : ℕ}, k < 1681 → primorial k = pr k
  | 0, _ => by simp [pr]
  | k + 1, h => by rw [primorial_step h, primorial_eq_pr (by omega : k < 1681), pr]

/-! ## Part 2: congruences modulo `M = 1709^3` for rational numbers -/

/-- The modulus `1709^3`. -/
def M : ℕ := 4991443829

theorem M_eq : M = 1709 ^ 3 := by norm_num [M]

/-- `Rep x c` says that `x ≡ c (mod M)` among the fractions whose denominator is
coprime to `M`: `x = c + M * u / v` with `v` coprime to `M`. -/
def Rep (x : ℚ) (c : ℕ) : Prop :=
  ∃ (u : ℤ) (v : ℕ), Nat.Coprime v M ∧ x * v = c * v + M * u

theorem Rep.nat (n : ℕ) : Rep n n := ⟨0, 1, by simp, by simp⟩

theorem Rep.add {x y : ℚ} {b c : ℕ} (hx : Rep x b) (hy : Rep y c) : Rep (x + y) (b + c) := by
  obtain ⟨u, v, hv, h⟩ := hx
  obtain ⟨u', v', hv', h'⟩ := hy
  refine ⟨u * v' + u' * v, v * v', hv.mul_left hv', ?_⟩
  push_cast
  linear_combination (v' : ℚ) * h + (v : ℚ) * h'

theorem Rep.mul {x y : ℚ} {b c : ℕ} (hx : Rep x b) (hy : Rep y c) : Rep (x * y) (b * c) := by
  obtain ⟨u, v, hv, h⟩ := hx
  obtain ⟨u', v', hv', h'⟩ := hy
  refine ⟨u * c * v' + b * v * u' + M * u * u', v * v', hv.mul_left hv', ?_⟩
  push_cast
  linear_combination (y * v' : ℚ) * h + (b * v + M * u : ℚ) * h'

theorem Rep.of_mul {x : ℚ} {b c d : ℕ} (hd : Nat.Coprime d M) (h : Rep (x * d) b)
    (hc : c * d % M = b % M) : Rep x c := by
  obtain ⟨u, v, hv, h⟩ := h
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd (n := M)).1 hc
  have ht' : (b : ℚ) - c * d = M * t := by exact_mod_cast ht
  refine ⟨u + t * v, d * v, hd.mul_left hv, ?_⟩
  push_cast
  linear_combination h + (v : ℚ) * ht'

theorem Rep.congr {x : ℚ} {b c : ℕ} (h : Rep x b) (hc : c % M = b % M) : Rep x c :=
  Rep.of_mul (d := 1) (by simp) (by simpa using h) (by simpa using hc)

theorem Rep.of_add {x y : ℚ} {b c e : ℕ} (hy : Rep y b) (hs : Rep (x + y) c)
    (he : (e + b) % M = c % M) : Rep x e := by
  obtain ⟨u, v, hv, h⟩ := hy
  obtain ⟨u', v', hv', h'⟩ := hs
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd (n := M)).1 he
  have ht' : (c : ℚ) - (e + b) = M * t := by exact_mod_cast ht
  refine ⟨u' * v - u * v' + t * v * v', v * v', hv.mul_left hv', ?_⟩
  push_cast
  linear_combination (v : ℚ) * h' - (v' : ℚ) * h + (v * v' : ℚ) * ht'

/-- An integer which is `≡ c` in the sense of `Rep` is `≡ c` in the usual sense. -/
theorem Rep.int_dvd {z : ℤ} {c : ℕ} (h : Rep (z : ℚ) c) : (M : ℤ) ∣ z - c := by
  obtain ⟨u, v, hv, h⟩ := h
  have h' : (z - c) * (v : ℤ) = M * u := by
    have : ((z : ℚ) - c) * v = M * u := by linear_combination h
    exact_mod_cast this
  exact IsCoprime.dvd_of_dvd_mul_right (Nat.isCoprime_iff_coprime.2 hv.symm) ⟨u, h'⟩

/-! ## Part 3: the recurrence and the residue tables -/

/-- `h j = B_{2j}(1) / (2j)!`. -/
noncomputable def h (j : ℕ) : ℚ := bernoulli' (2 * j) / (2 * j).factorial

/-- `od i = 1 / (2i+1)!`. -/
def od (i : ℕ) : ℚ := 1 / (2 * i + 1).factorial

/-- `ev i = 1 / (2 (2i)!)`. -/
def ev (i : ℕ) : ℚ := 1 / (2 * (2 * i).factorial)

/-- Right-hand sides of the recurrence. -/
def rhs (t : ℕ) : ℚ := if t = 0 then 1 else ev t

theorem sum_even_odd (f : ℕ → ℚ) (t : ℕ) :
    ∑ k ∈ range (2 * t + 1), f k
      = ∑ j ∈ range (t + 1), f (2 * j) + ∑ j ∈ range t, f (2 * j + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun j => f (2 * j)) (t + 1), sum_range_succ (fun j => f (2 * j + 1)) t]
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring]
    ring

/-- A sum over odd indices in which only `B_1(1) = 1/2` survives. -/
theorem sum_odd (g : ℕ → ℚ) (t : ℕ) :
    ∑ j ∈ range (t + 1), g (2 * j + 1) * bernoulli' (2 * j + 1) = g 1 / 2 := by
  rw [sum_range_succ', sum_eq_zero]
  · simp [div_eq_mul_inv]
  · intro j _
    rw [bernoulli'_eq_zero_of_odd ⟨j + 1, rfl⟩ (by omega), mul_zero]

/-- The recurrence `∑_{j ≤ t} h_j / (2(t-j)+1)! = 1/(2 (2t)!)` for `t ≥ 1` (and `= 1` for `t = 0`). -/
theorem recurrence (t : ℕ) : ∑ j ∈ range (t + 1), h j * od (t - j) = rhs t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [h, od, rhs]
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have H := sum_bernoulli' (2 * (s + 1) + 1)
  rw [sum_even_odd, sum_odd (fun k => ((2 * (s + 1) + 1).choose k : ℚ))] at H
  have hF : ((2 * (s + 1) + 1).factorial : ℚ) ≠ 0 := by positivity
  have hE : ∑ j ∈ range (s + 1 + 1), h j * od (s + 1 - j)
      = (∑ j ∈ range (s + 1 + 1), ((2 * (s + 1) + 1).choose (2 * j) : ℚ) * bernoulli' (2 * j))
        / (2 * (s + 1) + 1).factorial := by
    rw [sum_div]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ s + 1 := by simpa [Nat.lt_succ_iff] using hj
    rw [Nat.cast_choose ℚ (by omega : 2 * j ≤ 2 * (s + 1) + 1), h, od,
      show 2 * (s + 1) + 1 - 2 * j = 2 * (s + 1 - j) + 1 by omega]
    have h1 : ((2 * j).factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((2 * (s + 1 - j) + 1).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [hE, eq_sub_of_add_eq H, rhs, if_neg (by omega), ev, Nat.factorial_succ (2 * (s + 1)),
    Nat.choose_one_right]
  have h3 : ((2 * (s + 1)).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  have h4 : (2 * ((s : ℚ) + 1) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- `RepL f i l`: the list `l` holds residues of `f i, f (i+1), …`. -/
def RepL (f : ℕ → ℚ) : ℕ → List ℕ → Prop
  | _, [] => True
  | i, b :: l => Rep (f i) b ∧ RepL f (i + 1) l

/-- `RepR f l`: the list `l` holds residues of `f (m-1), …, f 1, f 0`, where `m` is its length. -/
def RepR (f : ℕ → ℚ) : List ℕ → Prop
  | [] => True
  | b :: l => Rep (f l.length) b ∧ RepR f l

/-- Dot product of two lists (stopping at the end of the shorter one). -/
noncomputable def dot (as : List ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0)
    (fun x _ ih bs => List.rec (motive := fun _ => ℕ) 0
      (fun y bs' _ => Nat.add (Nat.mul x y) (ih bs')) bs) as

theorem dot_nil (l : List ℕ) : dot [] l = 0 := rfl

theorem dot_cons (x y : ℕ) (as bs : List ℕ) : dot (x :: as) (y :: bs) = x * y + dot as bs := rfl

theorem dot_rep (f g : ℕ → ℚ) : ∀ (gr : List ℕ) (i : ℕ) (os : List ℕ), RepR f gr → RepL g i os →
    gr.length ≤ os.length →
    Rep (∑ j ∈ range gr.length, f (gr.length - 1 - j) * g (i + j)) (dot gr os)
  | [], _, _, _, _, _ => by simpa [dot_nil] using Rep.nat 0
  | _ :: _, _, [], _, _, hl => by simp at hl
  | x :: gr, i, y :: os, hr, hL, hl => by
    have ih := dot_rep f g gr (i + 1) os hr.2 hL.2 (by simpa using hl)
    rw [dot_cons, List.length_cons, sum_range_succ', add_comm (x * y)]
    refine Rep.add ?_ (by simpa using hr.1.mul hL.1)
    convert ih using 1
    refine sum_congr rfl fun j _ => ?_
    rw [show gr.length + 1 - 1 - (j + 1) = gr.length - 1 - j by omega,
      show i + (j + 1) = i + 1 + j by ring]

/-- Checks the tables of `1/(2i+1)!` and `1/(2 (2i)!)`; `e` is the entry for `1/(2 (2i)!)`. -/
def chkF : ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, [], _ => true
  | _, _, _ :: _, [] => false
  | i, e, o :: os, e' :: es =>
    Nat.beq (o * (2 * i + 1) % M) (2 * e % M) && Nat.beq (e' * (4 * i + 4) % M) (o % M) &&
      Nat.beq (Nat.gcd ((2 * i + 1) * (4 * i + 4)) M) 1 && chkF (i + 1) e' os es

theorem chkF_sound : ∀ (os : List ℕ) (i e : ℕ) (es : List ℕ), chkF i e os es = true →
    os.length = es.length → Rep (ev i) e → RepL od i os ∧ RepL ev (i + 1) es
  | [], _, _, [], _, _, _ => ⟨trivial, trivial⟩
  | [], _, _, _ :: _, _, hl, _ => by simp at hl
  | _ :: _, _, _, [], hc, _, _ => by simp [chkF] at hc
  | o :: os, i, e, e' :: es, hc, hl, he => by
    simp only [chkF, Bool.and_eq_true, Nat.beq_eq] at hc
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
    have c1 : Nat.Coprime (2 * i + 1) M := Nat.Coprime.coprime_mul_right h3
    have c2 : Nat.Coprime (4 * i + 4) M := Nat.Coprime.coprime_mul_left h3
    have ho : Rep (od i) o := by
      refine Rep.of_mul (b := 2 * e) c1 ?_ h1
      have := (Rep.nat 2).mul he
      convert this using 1
      rw [od, ev, Nat.factorial_succ]
      have : ((2 * i).factorial : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
    have he' : Rep (ev (i + 1)) e' := by
      refine Rep.of_mul (b := o) c2 ?_ h2
      convert ho using 1
      rw [od, ev, show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Nat.factorial_succ (2 * i + 1)]
      have : ((2 * i + 1).factorial : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    have ih := chkF_sound os (i + 1) e' es h4 (by simpa using hl) he'
    exact ⟨⟨ho, ih.1⟩, ⟨he', ih.2⟩⟩

/-- Checks the table of `h j` against the recurrence.  `os` holds `1/3!, 1/5!, …`, the next list
the right-hand sides, the next the entries still to check, and `gr` the checked ones, newest first. -/
noncomputable def chkH (os : List ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | [], _ :: _, _ => false
  | c :: cs, w :: ws, gr =>
    Nat.beq (Nat.mod (Nat.add w (dot gr os)) M) (Nat.mod c M) && chkH os cs ws (w :: gr)

theorem chkH_sound (os : List ℕ) (hos : RepL od 1 os) : ∀ (ws cs gr : List ℕ),
    chkH os cs ws gr = true → gr.length + ws.length ≤ os.length + 1 →
    RepL rhs gr.length cs → RepR h gr → RepL h gr.length ws
  | [], _, _, _, _, _, _ => trivial
  | _ :: _, [], _, hc, _, _, _ => by simp [chkH] at hc
  | w :: ws, c :: cs, gr, hc, hl, hcs, hgr => by
    simp only [chkH, Bool.and_eq_true, Nat.beq_eq] at hc
    simp only [List.length_cons] at hl
    have hd := dot_rep h od gr 1 os hgr hos (by omega)
    have hw : Rep (h gr.length) w := by
      refine Rep.of_add hd ?_ hc.1
      have hr := recurrence gr.length
      convert hcs.1 using 1
      rw [← hr, sum_range_succ, Nat.sub_self, add_comm]
      congr 1
      · rw [← sum_range_reflect]
        refine sum_congr rfl fun j hj => ?_
        have hj' := mem_range.1 hj
        rw [show gr.length - 1 - (gr.length - 1 - j) = j by omega,
          show 1 + (gr.length - 1 - j) = gr.length - j by omega]
      · simp [od]
    exact ⟨hw, chkH_sound os hos ws cs (w :: gr) hc.2 (by simp only [List.length_cons]; omega)
      hcs.2 ⟨hw, hgr⟩⟩

/-- `E[i]` is the residue of `1/(2·(2i)!)` modulo `1709^3`, for `i = 0, …, 795`. -/
def E : List ℕ :=
  [nat_lit 2495721915, nat_lit 3743582872, nat_lit 1975779849, nat_lit 1563292477, nat_lit 2077973224, nat_lit 1908745149,
  nat_lit 1942972579, nat_lit 4371332645, nat_lit 1993993735, nat_lit 1686642837, nat_lit 1409924033, nat_lit 4465100055,
  nat_lit 632019428, nat_lit 2058983024, nat_lit 2590879582, nat_lit 4604286012, nat_lit 3808604658, nat_lit 3259844463,
  nat_lit 3936320291, nat_lit 3655854922, nat_lit 2376478959, nat_lit 3123206436, nat_lit 1827273962, nat_lit 222724689,
  nat_lit 2449357732, nat_lit 1920158957, nat_lit 4606328510, nat_lit 3280405565, nat_lit 2877627663, nat_lit 1364232125,
  nat_lit 4195172210, nat_lit 2664444426, nat_lit 988550749, nat_lit 2744942784, nat_lit 4531904438, nat_lit 350236008,
  nat_lit 4850908290, nat_lit 4105302554, nat_lit 590936569, nat_lit 3351828821, nat_lit 4890091863, nat_lit 2586637806,
  nat_lit 949690355, nat_lit 775135217, nat_lit 2542112673, nat_lit 4675823366, nat_lit 974760516, nat_lit 1065546665,
  nat_lit 347657059, nat_lit 3719203061, nat_lit 1609233986, nat_lit 1913979068, nat_lit 4534974358, nat_lit 4829506031,
  nat_lit 2982930871, nat_lit 4109551707, nat_lit 2846561684, nat_lit 2179376390, nat_lit 108673020, nat_lit 1854716465,
  nat_lit 2654892899, nat_lit 3951880431, nat_lit 1020343712, nat_lit 2605756921, nat_lit 1064710969, nat_lit 4407832819,
  nat_lit 4139874149, nat_lit 634035308, nat_lit 4618479401, nat_lit 4940733463, nat_lit 2804542452, nat_lit 4710375799,
  nat_lit 2824883708, nat_lit 3100157220, nat_lit 2841383551, nat_lit 811041339, nat_lit 3521578118, nat_lit 922090023,
  nat_lit 1790393483, nat_lit 1579844227, nat_lit 4139389556, nat_lit 2471575991, nat_lit 2571810094, nat_lit 4943062951,
  nat_lit 3379933044, nat_lit 565455557, nat_lit 3355989636, nat_lit 2837583642, nat_lit 3290231500, nat_lit 1504540114,
  nat_lit 1037064852, nat_lit 4410539252, nat_lit 920980625, nat_lit 3760653945, nat_lit 2441450600, nat_lit 1637472842,
  nat_lit 1354344011, nat_lit 2496024709, nat_lit 754789375, nat_lit 3823772954, nat_lit 774396934, nat_lit 135494446,
  nat_lit 3093560630, nat_lit 3923019518, nat_lit 4538252117, nat_lit 701453004, nat_lit 2352238607, nat_lit 4271282936,
  nat_lit 2160041483, nat_lit 2017367239, nat_lit 1932076657, nat_lit 1747787404, nat_lit 3741619365, nat_lit 30994030,
  nat_lit 2698636143, nat_lit 3691558954, nat_lit 1738952602, nat_lit 2794661848, nat_lit 3806003810, nat_lit 1681226392,
  nat_lit 1335954095, nat_lit 4961940174, nat_lit 1368412095, nat_lit 1059679645, nat_lit 3645899682, nat_lit 1867700491,
  nat_lit 3115617870, nat_lit 1229617370, nat_lit 4889768114, nat_lit 3665103068, nat_lit 703333593, nat_lit 1904484576,
  nat_lit 1999710595, nat_lit 1555384642, nat_lit 1368490419, nat_lit 2746859244, nat_lit 3213814182, nat_lit 3390397207,
  nat_lit 2815837165, nat_lit 2856281175, nat_lit 3637234975, nat_lit 4401967471, nat_lit 2795057128, nat_lit 488584639,
  nat_lit 2850145942, nat_lit 4611625447, nat_lit 3946180315, nat_lit 925243549, nat_lit 4835914816, nat_lit 688545208,
  nat_lit 4482179555, nat_lit 4355358874, nat_lit 1880508936, nat_lit 3218867661, nat_lit 3697691154, nat_lit 1391014712,
  nat_lit 683153651, nat_lit 2095019765, nat_lit 4830749812, nat_lit 4176766270, nat_lit 2515810754, nat_lit 3173412430,
  nat_lit 3942837872, nat_lit 1610396185, nat_lit 1228376690, nat_lit 2882148310, nat_lit 3108028042, nat_lit 834942089,
  nat_lit 758258111, nat_lit 1185488808, nat_lit 2348405357, nat_lit 48769554, nat_lit 737007451, nat_lit 999842091,
  nat_lit 3323214659, nat_lit 181010462, nat_lit 16565276, nat_lit 55202317, nat_lit 1560349949, nat_lit 3510925827,
  nat_lit 3802585082, nat_lit 447754910, nat_lit 2452056025, nat_lit 4809686795, nat_lit 1993456903, nat_lit 161716469,
  nat_lit 3740618371, nat_lit 1270626245, nat_lit 4782414005, nat_lit 895268236, nat_lit 698572678, nat_lit 3090445953,
  nat_lit 2512135357, nat_lit 4350173895, nat_lit 692021873, nat_lit 2180137990, nat_lit 3020894179, nat_lit 339493909,
  nat_lit 1049826429, nat_lit 3822201771, nat_lit 1000845966, nat_lit 3215731866, nat_lit 2005340863, nat_lit 708006141,
  nat_lit 1450491581, nat_lit 2001795214, nat_lit 2392209590, nat_lit 4523672346, nat_lit 741514667, nat_lit 380721187,
  nat_lit 994915649, nat_lit 128372425, nat_lit 2604122167, nat_lit 2617096893, nat_lit 3725680477, nat_lit 1841256052,
  nat_lit 4392561955, nat_lit 4286664349, nat_lit 2558617865, nat_lit 3541767250, nat_lit 1090249311, nat_lit 3107232000,
  nat_lit 2636275283, nat_lit 1964273561, nat_lit 1275662492, nat_lit 4105861039, nat_lit 4669257618, nat_lit 647598358,
  nat_lit 376694983, nat_lit 3147382979, nat_lit 4168038351, nat_lit 4002863071, nat_lit 2158682401, nat_lit 1234245745,
  nat_lit 571853421, nat_lit 3734493851, nat_lit 2117033636, nat_lit 3323631294, nat_lit 3457467083, nat_lit 3023415131,
  nat_lit 2936893424, nat_lit 1957561510, nat_lit 1845526468, nat_lit 4906916239, nat_lit 1714459030, nat_lit 2729979668,
  nat_lit 4750366897, nat_lit 4036776073, nat_lit 4319001866, nat_lit 4076607264, nat_lit 3360668444, nat_lit 1012345538,
  nat_lit 609856707, nat_lit 543175707, nat_lit 780649226, nat_lit 4337804009, nat_lit 4976102531, nat_lit 416947408,
  nat_lit 903247414, nat_lit 3862526443, nat_lit 1481708174, nat_lit 1940810484, nat_lit 1310795653, nat_lit 114655220,
  nat_lit 4544493180, nat_lit 1998231622, nat_lit 1598480508, nat_lit 4205962838, nat_lit 3601352878, nat_lit 1018149108,
  nat_lit 2105032520, nat_lit 1533518337, nat_lit 2027779247, nat_lit 4480967026, nat_lit 3664152610, nat_lit 3372439542,
  nat_lit 4514386635, nat_lit 3943532661, nat_lit 4477899832, nat_lit 916636506, nat_lit 4462804000, nat_lit 287232499,
  nat_lit 1683386290, nat_lit 120502923, nat_lit 1968968552, nat_lit 4980861569, nat_lit 2939555886, nat_lit 1415117910,
  nat_lit 2987184470, nat_lit 1671057413, nat_lit 2855021071, nat_lit 299561204, nat_lit 3145352893, nat_lit 1073880873,
  nat_lit 794325201, nat_lit 422876729, nat_lit 1083497986, nat_lit 1516274482, nat_lit 1043587910, nat_lit 1336037582,
  nat_lit 2486587151, nat_lit 3976681157, nat_lit 1542771243, nat_lit 353746905, nat_lit 4158892796, nat_lit 3386303215,
  nat_lit 4188792217, nat_lit 2883158691, nat_lit 3237528910, nat_lit 3213227711, nat_lit 3498896304, nat_lit 2108794638,
  nat_lit 4719582275, nat_lit 1792785594, nat_lit 886471469, nat_lit 1016870203, nat_lit 2721182542, nat_lit 3015653659,
  nat_lit 1455554806, nat_lit 1864005213, nat_lit 2603413065, nat_lit 269820985, nat_lit 581953253, nat_lit 2646759200,
  nat_lit 2015651661, nat_lit 3115335434, nat_lit 4776835971, nat_lit 664431357, nat_lit 970305793, nat_lit 1603904195,
  nat_lit 73049487, nat_lit 4925957118, nat_lit 4544026489, nat_lit 1974081270, nat_lit 662511512, nat_lit 404256869,
  nat_lit 201369134, nat_lit 330296999, nat_lit 2519996173, nat_lit 956403649, nat_lit 598679122, nat_lit 3496253832,
  nat_lit 3823691163, nat_lit 402512406, nat_lit 3137901643, nat_lit 3169128789, nat_lit 4443455537, nat_lit 781248836,
  nat_lit 2204070986, nat_lit 283995201, nat_lit 4779575828, nat_lit 721631002, nat_lit 2311581987, nat_lit 1667599967,
  nat_lit 1202652152, nat_lit 2129211782, nat_lit 265060530, nat_lit 2703064401, nat_lit 1883238407, nat_lit 2142333917,
  nat_lit 471370068, nat_lit 2921656573, nat_lit 2143529056, nat_lit 4544659862, nat_lit 3324437534, nat_lit 3749559117,
  nat_lit 508571004, nat_lit 580023822, nat_lit 3813727681, nat_lit 2380520442, nat_lit 4104459687, nat_lit 4943163867,
  nat_lit 472514449, nat_lit 4834265885, nat_lit 3431396256, nat_lit 4717207085, nat_lit 3490559725, nat_lit 904812048,
  nat_lit 3248296598, nat_lit 983513366, nat_lit 335620144, nat_lit 1639593152, nat_lit 1234428969, nat_lit 4758726543,
  nat_lit 1823372707, nat_lit 1989541860, nat_lit 3027011475, nat_lit 4442458644, nat_lit 3691418300, nat_lit 228462512,
  nat_lit 1692336583, nat_lit 2357605151, nat_lit 1071200770, nat_lit 2830355300, nat_lit 1732533529, nat_lit 4083015203,
  nat_lit 525043828, nat_lit 2078462391, nat_lit 3029488347, nat_lit 3561907857, nat_lit 1577924972, nat_lit 4884655827,
  nat_lit 4510848304, nat_lit 3116545607, nat_lit 2439087858, nat_lit 3995489634, nat_lit 1439063763, nat_lit 3049504320,
  nat_lit 1309560581, nat_lit 4597668248, nat_lit 3050764709, nat_lit 4042650809, nat_lit 1662409835, nat_lit 3527120943,
  nat_lit 3268743503, nat_lit 2656031468, nat_lit 2191961769, nat_lit 2153397732, nat_lit 2174112014, nat_lit 1636505195,
  nat_lit 841010605, nat_lit 4608079360, nat_lit 4495541453, nat_lit 3595497860, nat_lit 4330283504, nat_lit 4073768403,
  nat_lit 2435111656, nat_lit 4623959073, nat_lit 1266915620, nat_lit 1973523629, nat_lit 4031312814, nat_lit 2939218000,
  nat_lit 2143983409, nat_lit 2424187123, nat_lit 4517961754, nat_lit 509456357, nat_lit 1829613594, nat_lit 1452803128,
  nat_lit 2426162684, nat_lit 3104838526, nat_lit 4027294895, nat_lit 3994556747, nat_lit 4637348105, nat_lit 2728841388,
  nat_lit 4914869946, nat_lit 3804773242, nat_lit 3161368104, nat_lit 1207528445, nat_lit 616805085, nat_lit 3346399657,
  nat_lit 4645773052, nat_lit 233246278, nat_lit 944698010, nat_lit 496874843, nat_lit 3068223711, nat_lit 491798416,
  nat_lit 863773085, nat_lit 1529270054, nat_lit 3599041621, nat_lit 2257314996, nat_lit 2203941077, nat_lit 973759774,
  nat_lit 4826950404, nat_lit 4031819549, nat_lit 3926562372, nat_lit 2033984541, nat_lit 1778064565, nat_lit 2729893171,
  nat_lit 2758204165, nat_lit 4065398195, nat_lit 4658962608, nat_lit 648798015, nat_lit 3771849265, nat_lit 235319051,
  nat_lit 43061776, nat_lit 3811092398, nat_lit 2147806139, nat_lit 4766651636, nat_lit 4444160508, nat_lit 733984019,
  nat_lit 4060260375, nat_lit 100250949, nat_lit 2796053238, nat_lit 31905318, nat_lit 2107809716, nat_lit 2284692499,
  nat_lit 112908735, nat_lit 1703339240, nat_lit 27487252, nat_lit 2439936183, nat_lit 3986898922, nat_lit 4419785985,
  nat_lit 3715458476, nat_lit 2248422597, nat_lit 4354378742, nat_lit 2900181611, nat_lit 2139175029, nat_lit 4567767819,
  nat_lit 2476582129, nat_lit 3538383075, nat_lit 873506212, nat_lit 4903738787, nat_lit 64625205, nat_lit 4859996565,
  nat_lit 1458542228, nat_lit 3101025726, nat_lit 4863500900, nat_lit 1343208702, nat_lit 3036967963, nat_lit 796435660,
  nat_lit 2555991899, nat_lit 4381559082, nat_lit 91175109, nat_lit 2603481941, nat_lit 3260674461, nat_lit 2625735085,
  nat_lit 3820882932, nat_lit 2660008418, nat_lit 3157712387, nat_lit 3523704285, nat_lit 2990615172, nat_lit 1079148788,
  nat_lit 476293387, nat_lit 4675889229, nat_lit 1308881277, nat_lit 1913227114, nat_lit 636967770, nat_lit 2785194767,
  nat_lit 3408981035, nat_lit 597049370, nat_lit 2707112009, nat_lit 2288576975, nat_lit 3478595713, nat_lit 3378382520,
  nat_lit 1402759713, nat_lit 4673206310, nat_lit 4513368137, nat_lit 3385460844, nat_lit 2037074717, nat_lit 4858311008,
  nat_lit 1938842485, nat_lit 4291144947, nat_lit 1513888553, nat_lit 2330549028, nat_lit 1227317352, nat_lit 1799731472,
  nat_lit 1053566977, nat_lit 3410180625, nat_lit 1928815821, nat_lit 4268615859, nat_lit 4607578120, nat_lit 1864668872,
  nat_lit 4270769463, nat_lit 2965157115, nat_lit 2306505769, nat_lit 1503484815, nat_lit 1543199799, nat_lit 1688723114,
  nat_lit 2906257633, nat_lit 4671612376, nat_lit 1659899356, nat_lit 4670535379, nat_lit 3739679629, nat_lit 4178941781,
  nat_lit 2956286544, nat_lit 4627756255, nat_lit 1721803234, nat_lit 4412240921, nat_lit 3627568595, nat_lit 2916826412,
  nat_lit 366624230, nat_lit 4451450257, nat_lit 3968549995, nat_lit 4749724136, nat_lit 3914354300, nat_lit 3545595862,
  nat_lit 3344744959, nat_lit 1926977689, nat_lit 3963978254, nat_lit 4533150994, nat_lit 4886653760, nat_lit 3581333731,
  nat_lit 4137633676, nat_lit 1135234169, nat_lit 1690280360, nat_lit 3035821510, nat_lit 2084002714, nat_lit 430988194,
  nat_lit 2250499216, nat_lit 2529934490, nat_lit 3341802918, nat_lit 4893336677, nat_lit 4116050952, nat_lit 4283799025,
  nat_lit 1711202801, nat_lit 1929929026, nat_lit 2885012239, nat_lit 1651779915, nat_lit 4834931953, nat_lit 1761749421,
  nat_lit 4590932683, nat_lit 4395154244, nat_lit 2400783539, nat_lit 3242927145, nat_lit 702128986, nat_lit 1877258862,
  nat_lit 4773257419, nat_lit 4213838679, nat_lit 2739205629, nat_lit 1126107830, nat_lit 3848183171, nat_lit 3806432544,
  nat_lit 126203093, nat_lit 2558064778, nat_lit 3383529565, nat_lit 2338155570, nat_lit 4092934665, nat_lit 4717818311,
  nat_lit 1094523137, nat_lit 1546445908, nat_lit 1132650307, nat_lit 4432315625, nat_lit 2885942597, nat_lit 4179204661,
  nat_lit 4616517962, nat_lit 2899666555, nat_lit 1237760426, nat_lit 1506377646, nat_lit 2120436770, nat_lit 3410180199,
  nat_lit 4426800577, nat_lit 3583134043, nat_lit 2262731208, nat_lit 2404100230, nat_lit 2584457097, nat_lit 4837012738,
  nat_lit 932071872, nat_lit 2779293887, nat_lit 1404248353, nat_lit 460921690, nat_lit 3209748187, nat_lit 3108717797,
  nat_lit 3337493572, nat_lit 3117731095, nat_lit 4805106977, nat_lit 1170940901, nat_lit 2258083408, nat_lit 1481997240,
  nat_lit 2202360376, nat_lit 4486378643, nat_lit 2003830743, nat_lit 1986531011, nat_lit 4132799928, nat_lit 3674645542,
  nat_lit 3491165508, nat_lit 3864225269, nat_lit 2045106737, nat_lit 1943479014, nat_lit 2826739980, nat_lit 2880156558,
  nat_lit 978113414, nat_lit 1303017543, nat_lit 2468409591, nat_lit 2034906475, nat_lit 4308404795, nat_lit 1609471060,
  nat_lit 2550955823, nat_lit 1350214917, nat_lit 2994506037, nat_lit 4109621137, nat_lit 2642544304, nat_lit 515620521,
  nat_lit 76531488, nat_lit 3903581136, nat_lit 1948246336, nat_lit 3038654703, nat_lit 761546143, nat_lit 1608076988,
  nat_lit 1216954967, nat_lit 1931567746, nat_lit 4921892411, nat_lit 3854362620, nat_lit 612485801, nat_lit 3940470026,
  nat_lit 431031070, nat_lit 1959765953, nat_lit 3202717589, nat_lit 1897804045, nat_lit 2516551379, nat_lit 956742997,
  nat_lit 2052338407, nat_lit 4549338510, nat_lit 3646826855, nat_lit 2062524080, nat_lit 3014599216, nat_lit 766555339,
  nat_lit 3323590104, nat_lit 2139109669, nat_lit 1961748583, nat_lit 2469510891, nat_lit 3126269496, nat_lit 2633550949,
  nat_lit 2644054233, nat_lit 2763327690, nat_lit 2742033139, nat_lit 4642062482, nat_lit 3422174252, nat_lit 310408361,
  nat_lit 4305996110, nat_lit 989106461, nat_lit 3773150839, nat_lit 3125175780, nat_lit 4191287922, nat_lit 4739010814,
  nat_lit 4744180884, nat_lit 3631814048, nat_lit 1890892400, nat_lit 967085541, nat_lit 1943111568, nat_lit 407373460,
  nat_lit 2079431225, nat_lit 1105892328, nat_lit 864012067, nat_lit 1846770370, nat_lit 2040239515, nat_lit 113950950,
  nat_lit 2582546498, nat_lit 4642621269, nat_lit 2841320944, nat_lit 1204692760, nat_lit 3820055298, nat_lit 3277122592,
  nat_lit 4529549110, nat_lit 4771888321, nat_lit 2654539932, nat_lit 215064425, nat_lit 4320383951, nat_lit 975399379,
  nat_lit 1372983382, nat_lit 2193440347, nat_lit 3085225084, nat_lit 957931841, nat_lit 692685480, nat_lit 1835088959,
  nat_lit 3645573319, nat_lit 4391059784, nat_lit 3731116176, nat_lit 4387166575, nat_lit 3883149845, nat_lit 2635808671,
  nat_lit 1145471489, nat_lit 4861170979, nat_lit 3232826458, nat_lit 354513674, nat_lit 3484146361, nat_lit 3170808998,
  nat_lit 4873837908, nat_lit 385022037, nat_lit 86902849, nat_lit 2619801102, nat_lit 1405119120, nat_lit 4775590594,
  nat_lit 2428172175, nat_lit 2119404792, nat_lit 605890998, nat_lit 2679821631, nat_lit 78342924, nat_lit 4200020023,
  nat_lit 1252208997, nat_lit 2310883872, nat_lit 1584864315, nat_lit 1472811660, nat_lit 362887178, nat_lit 3269698138,
  nat_lit 2764709268, nat_lit 128704500, nat_lit 3985695173, nat_lit 1810958003, nat_lit 2383463759, nat_lit 1009322421,
  nat_lit 851140471, nat_lit 1369014694, nat_lit 4958851882, nat_lit 1374247351, nat_lit 2700407636, nat_lit 4098811457,
  nat_lit 2058899579, nat_lit 3216801231, nat_lit 4097926005, nat_lit 2553538723, nat_lit 1871943514, nat_lit 1728383133,
  nat_lit 251184095, nat_lit 3758172234, nat_lit 3640285697, nat_lit 1803467265]

/-- `O[i]` is the residue of `1/(2i+1)!` modulo `1709^3`, for `i = 0, …, 794`. -/
def O : List ℕ :=
  [nat_lit 1, nat_lit 831907305, nat_lit 3785178237, nat_lit 3298908610, nat_lit 3234796177, nat_lit 1708347435,
  nat_lit 2602662164, nat_lit 3910473572, nat_lit 821816184, nat_lit 1491079201, nat_lit 1798093089, nat_lit 388269570,
  nat_lit 2246796839, nat_lit 337385551, nat_lit 1727750125, nat_lit 4161394320, nat_lit 2045895008, nat_lit 3894206528,
  nat_lit 3315563477, nat_lit 443451218, nat_lit 2794261516, nat_lit 1073906128, nat_lit 524896072, nat_lit 540482309,
  nat_lit 2341030198, nat_lit 4871001285, nat_lit 4882732990, nat_lit 2841893200, nat_lit 3516167801, nat_lit 4276282300,
  nat_lit 955816110, nat_lit 1748400147, nat_lit 2948491800, nat_lit 2391412601, nat_lit 4110046659, nat_lit 4720101529,
  nat_lit 3620074683, nat_lit 4967813395, nat_lit 3775137860, nat_lit 3749460756, nat_lit 4927318548, nat_lit 4813220941,
  nat_lit 3545717770, nat_lit 3173329667, nat_lit 3085642608, nat_lit 4655400929, nat_lit 665019860, nat_lit 1861385551,
  nat_lit 213000922, nat_lit 2394392144, nat_lit 1119111210, nat_lit 4883226612, nat_lit 609293627, nat_lit 416814195,
  nat_lit 650042491, nat_lit 3716450933, nat_lit 2744877849, nat_lit 254921495, nat_lit 3457472617, nat_lit 3260929477,
  nat_lit 910166167, nat_lit 3473049126, nat_lit 2771602493, nat_lit 3028041298, nat_lit 2995896099, nat_lit 4792020614,
  nat_lit 212372358, nat_lit 3373995993, nat_lit 978270471, nat_lit 1615205407, nat_lit 39780744, nat_lit 4952607606,
  nat_lit 1794575191, nat_lit 2486967824, nat_lit 3723097908, nat_lit 2390768466, nat_lit 4482872660, nat_lit 4552501677,
  nat_lit 86392832, nat_lit 1872043235, nat_lit 2159608444, nat_lit 4991147560, nat_lit 3903323820, nat_lit 2599753601,
  nat_lit 2580023878, nat_lit 1436910285, nat_lit 4164673103, nat_lit 146519672, nat_lit 1531790881, nat_lit 3976503374,
  nat_lit 3182818619, nat_lit 4494133457, nat_lit 1358995420, nat_lit 4551204893, nat_lit 3300645164, nat_lit 957942008,
  nat_lit 117484266, nat_lit 1382249089, nat_lit 1806609597, nat_lit 289256202, nat_lit 4825317894, nat_lit 4328892132,
  nat_lit 4047684649, nat_lit 1147113310, nat_lit 115075769, nat_lit 4051847397, nat_lit 1240655194, nat_lit 4729368462,
  nat_lit 1078002300, nat_lit 1568278150, nat_lit 2343813881, nat_lit 4111792805, nat_lit 4026413902, nat_lit 2682899274,
  nat_lit 1026216980, nat_lit 3251550859, nat_lit 143461666, nat_lit 4505463709, nat_lit 1632749952, nat_lit 2353155488,
  nat_lit 694562467, nat_lit 3923073103, nat_lit 2252227124, nat_lit 1463576174, nat_lit 450249477, nat_lit 2958044174,
  nat_lit 715145335, nat_lit 2847916039, nat_lit 4427415726, nat_lit 1358068843, nat_lit 4652595853, nat_lit 2652546241,
  nat_lit 3876397759, nat_lit 4760065550, nat_lit 845174547, nat_lit 1309574858, nat_lit 1120565048, nat_lit 2003084261,
  nat_lit 813195678, nat_lit 342503768, nat_lit 1962070631, nat_lit 313311082, nat_lit 4941002913, nat_lit 4490486680,
  nat_lit 4320310745, nat_lit 3513698791, nat_lit 4967273280, nat_lit 2764257055, nat_lit 1074549990, nat_lit 3910952998,
  nat_lit 145862013, nat_lit 308796247, nat_lit 3318139906, nat_lit 1679364840, nat_lit 3900782852, nat_lit 2015152759,
  nat_lit 2922685393, nat_lit 3261701665, nat_lit 975230692, nat_lit 2873969622, nat_lit 2177078859, nat_lit 4331144437,
  nat_lit 1775108530, nat_lit 2192652171, nat_lit 477785751, nat_lit 2264318511, nat_lit 3691050433, nat_lit 422180034,
  nat_lit 2759421568, nat_lit 4645061309, nat_lit 3409711962, nat_lit 2925299559, nat_lit 3071478570, nat_lit 1918909837,
  nat_lit 1921227675, nat_lit 1679066646, nat_lit 4143133633, nat_lit 2868633650, nat_lit 3126646145, nat_lit 2550040748,
  nat_lit 4722149784, nat_lit 3151339247, nat_lit 1722834495, nat_lit 4691238711, nat_lit 4866978993, nat_lit 2785855271,
  nat_lit 2054103750, nat_lit 2535774880, nat_lit 2977869501, nat_lit 1822189406, nat_lit 147776975, nat_lit 2622636182,
  nat_lit 4083993852, nat_lit 2924483745, nat_lit 3416730340, nat_lit 2436661390, nat_lit 2974677355, nat_lit 2882856154,
  nat_lit 2683317855, nat_lit 2045760160, nat_lit 4871960671, nat_lit 3087616708, nat_lit 884946157, nat_lit 628942623,
  nat_lit 4278499568, nat_lit 4551833534, nat_lit 2017830738, nat_lit 2992611977, nat_lit 3821951105, nat_lit 2158025717,
  nat_lit 3526006291, nat_lit 2077425198, nat_lit 3582605102, nat_lit 4641325410, nat_lit 1192510927, nat_lit 1676219080,
  nat_lit 2199002327, nat_lit 4930830546, nat_lit 2901493191, nat_lit 1062178512, nat_lit 1498982050, nat_lit 25295503,
  nat_lit 135232433, nat_lit 4944399820, nat_lit 1606501640, nat_lit 3238851167, nat_lit 4020381071, nat_lit 4127644124,
  nat_lit 2939719431, nat_lit 1166422248, nat_lit 4977044144, nat_lit 1688292699, nat_lit 2284953670, nat_lit 1170312353,
  nat_lit 1439208153, nat_lit 1902220784, nat_lit 1201410613, nat_lit 2147179705, nat_lit 338888245, nat_lit 4243367484,
  nat_lit 323528278, nat_lit 4524174071, nat_lit 2693727613, nat_lit 1178330565, nat_lit 4957626125, nat_lit 2369602704,
  nat_lit 171140753, nat_lit 1791045790, nat_lit 2257001967, nat_lit 1426747083, nat_lit 3131822865, nat_lit 787969689,
  nat_lit 634994294, nat_lit 4491488634, nat_lit 2140856686, nat_lit 4256286164, nat_lit 4349209959, nat_lit 3742779054,
  nat_lit 3430887919, nat_lit 3611801628, nat_lit 4671394551, nat_lit 1066791369, nat_lit 822639544, nat_lit 2207278411,
  nat_lit 1753335824, nat_lit 3692358652, nat_lit 4660308713, nat_lit 2264205399, nat_lit 2402241657, nat_lit 2328179405,
  nat_lit 183082251, nat_lit 5648318, nat_lit 1601039972, nat_lit 2790422044, nat_lit 1040731253, nat_lit 2421903698,
  nat_lit 1920838013, nat_lit 2955115671, nat_lit 4711799580, nat_lit 1905207171, nat_lit 3396923820, nat_lit 2111080100,
  nat_lit 1640325453, nat_lit 581439680, nat_lit 2910555087, nat_lit 3610236667, nat_lit 2336116255, nat_lit 2131711259,
  nat_lit 53607605, nat_lit 2497183733, nat_lit 4279617255, nat_lit 69520880, nat_lit 744538248, nat_lit 726440353,
  nat_lit 4841601149, nat_lit 60551371, nat_lit 4414306176, nat_lit 1087275299, nat_lit 638922792, nat_lit 4012615287,
  nat_lit 1129481017, nat_lit 1859113327, nat_lit 4468523395, nat_lit 881041159, nat_lit 3365875717, nat_lit 868861225,
  nat_lit 1585197787, nat_lit 471997749, nat_lit 3351606741, nat_lit 1066729559, nat_lit 2832519447, nat_lit 134960980,
  nat_lit 3409284467, nat_lit 316191197, nat_lit 3446835556, nat_lit 469934907, nat_lit 402866598, nat_lit 4631496502,
  nat_lit 2543389184, nat_lit 3075689257, nat_lit 2040520539, nat_lit 839215514, nat_lit 473863535, nat_lit 1759430089,
  nat_lit 1875118881, nat_lit 4663651421, nat_lit 564988710, nat_lit 223024021, nat_lit 4348624782, nat_lit 1587890089,
  nat_lit 3141583558, nat_lit 4803031960, nat_lit 3976797586, nat_lit 1629822299, nat_lit 2628270928, nat_lit 1102149330,
  nat_lit 1001853871, nat_lit 2870134518, nat_lit 4099396333, nat_lit 598261793, nat_lit 2061370153, nat_lit 4767822021,
  nat_lit 3188199842, nat_lit 153748683, nat_lit 892934616, nat_lit 283665880, nat_lit 1230073475, nat_lit 3320301506,
  nat_lit 2133238105, nat_lit 2871428340, nat_lit 4898273350, nat_lit 286061188, nat_lit 3681109945, nat_lit 873101543,
  nat_lit 3657213895, nat_lit 3087907545, nat_lit 1589884811, nat_lit 1417731164, nat_lit 1662106148, nat_lit 4927981005,
  nat_lit 1102055907, nat_lit 4143455279, nat_lit 157377686, nat_lit 3671979203, nat_lit 3733874236, nat_lit 822819335,
  nat_lit 2929519766, nat_lit 3424282636, nat_lit 4663160605, nat_lit 13196867, nat_lit 3224193827, nat_lit 4299364052,
  nat_lit 88367515, nat_lit 2164542764, nat_lit 2934721807, nat_lit 3794362121, nat_lit 1792403067, nat_lit 4835172269,
  nat_lit 3556001814, nat_lit 1015348322, nat_lit 3018049148, nat_lit 4433141099, nat_lit 2861073536, nat_lit 500489883,
  nat_lit 4139397223, nat_lit 1714293456, nat_lit 3707828379, nat_lit 3895129737, nat_lit 1095156813, nat_lit 4562727768,
  nat_lit 3608910362, nat_lit 2517680816, nat_lit 1942079961, nat_lit 153067241, nat_lit 2218593672, nat_lit 3089747938,
  nat_lit 1253905939, nat_lit 1210709610, nat_lit 4541862370, nat_lit 4000821555, nat_lit 3412578807, nat_lit 876189295,
  nat_lit 2479026510, nat_lit 3316797447, nat_lit 3782004696, nat_lit 1043839140, nat_lit 3097866934, nat_lit 864909380,
  nat_lit 4670847254, nat_lit 1827406102, nat_lit 2506193597, nat_lit 4340189788, nat_lit 1788849393, nat_lit 2314130332,
  nat_lit 1567335873, nat_lit 3670388446, nat_lit 3019303925, nat_lit 1344179896, nat_lit 2480044699, nat_lit 319212793,
  nat_lit 3301931974, nat_lit 1479352584, nat_lit 4003795398, nat_lit 1746950325, nat_lit 2273694277, nat_lit 1540439925,
  nat_lit 1257959206, nat_lit 2672919654, nat_lit 2367631302, nat_lit 742561599, nat_lit 896345565, nat_lit 1152009634,
  nat_lit 887836847, nat_lit 1623349585, nat_lit 2968503447, nat_lit 1313501205, nat_lit 3846402612, nat_lit 2918323889,
  nat_lit 1439790388, nat_lit 188778020, nat_lit 3470858989, nat_lit 2880682422, nat_lit 3789313064, nat_lit 3765211004,
  nat_lit 4098538636, nat_lit 4540614595, nat_lit 2757125532, nat_lit 2205626111, nat_lit 435413856, nat_lit 1723080025,
  nat_lit 1495003876, nat_lit 940212562, nat_lit 1877326296, nat_lit 1442946012, nat_lit 1604671729, nat_lit 3217300905,
  nat_lit 297114472, nat_lit 4738395392, nat_lit 1531954586, nat_lit 2199192532, nat_lit 3684688645, nat_lit 494224169,
  nat_lit 4721280393, nat_lit 191772092, nat_lit 4688267707, nat_lit 4985090533, nat_lit 3176294019, nat_lit 2205277694,
  nat_lit 4752286937, nat_lit 3857226974, nat_lit 4423165984, nat_lit 3452512166, nat_lit 985143711, nat_lit 1782026032,
  nat_lit 3482004150, nat_lit 1430392705, nat_lit 360665050, nat_lit 1797494338, nat_lit 3717664455, nat_lit 4056102931,
  nat_lit 3207960374, nat_lit 31307544, nat_lit 1743748428, nat_lit 2710001883, nat_lit 4892771737, nat_lit 4862496193,
  nat_lit 3786137064, nat_lit 3740677614, nat_lit 694873424, nat_lit 2712294735, nat_lit 338855909, nat_lit 4548515112,
  nat_lit 1487241132, nat_lit 3994676825, nat_lit 2199186430, nat_lit 1396002886, nat_lit 1286099221, nat_lit 1805097916,
  nat_lit 4711043494, nat_lit 7083850, nat_lit 3931073676, nat_lit 4981315915, nat_lit 74627769, nat_lit 460716367,
  nat_lit 4801404954, nat_lit 598590812, nat_lit 3690360851, nat_lit 1694328172, nat_lit 4315203164, nat_lit 3156116484,
  nat_lit 1256534382, nat_lit 2043201559, nat_lit 1500045902, nat_lit 437629469, nat_lit 3280608293, nat_lit 4812565657,
  nat_lit 326308866, nat_lit 3988649874, nat_lit 2744886175, nat_lit 1140546826, nat_lit 2796351142, nat_lit 1203270085,
  nat_lit 3721806057, nat_lit 3112494471, nat_lit 4656100884, nat_lit 2473241908, nat_lit 1252625932, nat_lit 2105944502,
  nat_lit 521178183, nat_lit 3908499559, nat_lit 4262649283, nat_lit 140478857, nat_lit 58087393, nat_lit 1428449568,
  nat_lit 2799513913, nat_lit 3243145126, nat_lit 4427677888, nat_lit 1297109122, nat_lit 2469380006, nat_lit 78395069,
  nat_lit 1952143368, nat_lit 2731787251, nat_lit 628446210, nat_lit 220109437, nat_lit 139759366, nat_lit 4926116428,
  nat_lit 4258126974, nat_lit 211356469, nat_lit 4940359331, nat_lit 4040891130, nat_lit 1771922621, nat_lit 1021581323,
  nat_lit 170347074, nat_lit 4969747037, nat_lit 3451811528, nat_lit 2954442453, nat_lit 3917894755, nat_lit 2881502985,
  nat_lit 3624782468, nat_lit 4540348664, nat_lit 3640793405, nat_lit 1208397956, nat_lit 2105273147, nat_lit 813487720,
  nat_lit 1654314545, nat_lit 4836335156, nat_lit 4108975512, nat_lit 962086161, nat_lit 76621142, nat_lit 2332124957,
  nat_lit 4532751144, nat_lit 606063609, nat_lit 28728663, nat_lit 2758580600, nat_lit 3842709843, nat_lit 4494557389,
  nat_lit 88054573, nat_lit 426853204, nat_lit 1771329717, nat_lit 1467787541, nat_lit 2282727901, nat_lit 3916051587,
  nat_lit 1900852738, nat_lit 262852221, nat_lit 997764733, nat_lit 3270296854, nat_lit 3688626054, nat_lit 2243697292,
  nat_lit 741726614, nat_lit 173636660, nat_lit 2672552635, nat_lit 3510300128, nat_lit 3583095285, nat_lit 2782578370,
  nat_lit 1102759200, nat_lit 4651025243, nat_lit 1209812110, nat_lit 4973323612, nat_lit 3381577211, nat_lit 2121908597,
  nat_lit 4055660412, nat_lit 994807930, nat_lit 347793697, nat_lit 4244172145, nat_lit 752561650, nat_lit 209188034,
  nat_lit 3731906991, nat_lit 3162021842, nat_lit 2896011759, nat_lit 661094891, nat_lit 3861284109, nat_lit 4467098095,
  nat_lit 3121386432, nat_lit 4186080184, nat_lit 1719411192, nat_lit 2274479980, nat_lit 3528582320, nat_lit 298639346,
  nat_lit 562651365, nat_lit 3781329462, nat_lit 3738369555, nat_lit 2528955234, nat_lit 2426187918, nat_lit 2576475820,
  nat_lit 1589947792, nat_lit 4656932724, nat_lit 4463601444, nat_lit 666600697, nat_lit 4712882462, nat_lit 4651940054,
  nat_lit 4325550213, nat_lit 4981309619, nat_lit 2611754809, nat_lit 417450515, nat_lit 2069091351, nat_lit 255023593,
  nat_lit 3773474554, nat_lit 4776571463, nat_lit 135095996, nat_lit 1038816186, nat_lit 4408080424, nat_lit 374438503,
  nat_lit 2545586966, nat_lit 4166320661, nat_lit 1204008035, nat_lit 4881134000, nat_lit 1979996448, nat_lit 3297798045,
  nat_lit 1600504171, nat_lit 3884018153, nat_lit 1790945800, nat_lit 1814985413, nat_lit 4619116366, nat_lit 3538205687,
  nat_lit 1622119568, nat_lit 557961713, nat_lit 1215811725, nat_lit 2728322150, nat_lit 106622979, nat_lit 1642953367,
  nat_lit 1082141682, nat_lit 2548624807, nat_lit 821192551, nat_lit 2733879452, nat_lit 3525658147, nat_lit 2391261203,
  nat_lit 3542397847, nat_lit 35672977, nat_lit 1195407325, nat_lit 4151385198, nat_lit 1295537731, nat_lit 1067442755,
  nat_lit 1451158067, nat_lit 1473213748, nat_lit 3425487053, nat_lit 2745913124, nat_lit 2133464616, nat_lit 1037499535,
  nat_lit 130533857, nat_lit 495008542, nat_lit 2277404493, nat_lit 3719026242, nat_lit 3811215708, nat_lit 1320263876,
  nat_lit 3956595045, nat_lit 3315925176, nat_lit 4098158184, nat_lit 2416804185, nat_lit 1301358020, nat_lit 4156701234,
  nat_lit 924636389, nat_lit 1717312402, nat_lit 2113565555, nat_lit 2867566212, nat_lit 4668771266, nat_lit 3729434399,
  nat_lit 4053825346, nat_lit 1588163323, nat_lit 1585635729, nat_lit 3553556563, nat_lit 2131437905, nat_lit 2227312541,
  nat_lit 3790866356, nat_lit 4793159790, nat_lit 3050479602, nat_lit 784834704, nat_lit 4332174833, nat_lit 483709273,
  nat_lit 4905935327, nat_lit 4109925726, nat_lit 3229902700, nat_lit 2245806717, nat_lit 3820396425, nat_lit 2602052798,
  nat_lit 4785012960, nat_lit 4790722964, nat_lit 3350006493, nat_lit 182222474, nat_lit 3608214974, nat_lit 4020777029,
  nat_lit 4852311050, nat_lit 4536378825, nat_lit 15013010, nat_lit 3655585733, nat_lit 1022462286, nat_lit 2566399034,
  nat_lit 3878536636, nat_lit 3104164275, nat_lit 3899076373, nat_lit 3675956174, nat_lit 3725751157, nat_lit 253540427,
  nat_lit 159504485, nat_lit 2085423283, nat_lit 3367487046, nat_lit 1011475452, nat_lit 405723788, nat_lit 4985998345,
  nat_lit 4915575690, nat_lit 2915485399, nat_lit 4169881852, nat_lit 4407090921, nat_lit 3227724880, nat_lit 2818756927,
  nat_lit 2783880511, nat_lit 2730930514, nat_lit 1322231146, nat_lit 3294546157, nat_lit 418640838, nat_lit 2301112648,
  nat_lit 2984421091, nat_lit 1009406772, nat_lit 4617650511, nat_lit 1196164731, nat_lit 2253909938, nat_lit 3743650584,
  nat_lit 2840315879, nat_lit 3934359060, nat_lit 2346126075, nat_lit 3877651005, nat_lit 1813338088, nat_lit 3749034822,
  nat_lit 4503666629, nat_lit 4768673158, nat_lit 4303423642, nat_lit 453415344, nat_lit 2744907915, nat_lit 3374290454,
  nat_lit 462777776, nat_lit 4741469267, nat_lit 4928718879, nat_lit 2512187968, nat_lit 2232888971, nat_lit 4205170822,
  nat_lit 4659887509, nat_lit 2800008730, nat_lit 3100278041, nat_lit 53688114, nat_lit 439051566, nat_lit 110152492,
  nat_lit 4125986432, nat_lit 2872710193, nat_lit 1518122734, nat_lit 2989612512, nat_lit 2325783818, nat_lit 4269073992,
  nat_lit 3842189976, nat_lit 3797582137, nat_lit 2777869782, nat_lit 480566875, nat_lit 2973240057, nat_lit 2111644149,
  nat_lit 1354462596, nat_lit 1363465708, nat_lit 4848387008]

/-- `H[j]` is the residue of `B_{2j}(1)/(2j)!` modulo `1709^3`, for `j = 0, …, 794`. -/
def H : List ℕ :=
  [nat_lit 1, nat_lit 2911675567, nat_lit 1864858875, nat_lit 3877447321, nat_lit 3521860593, nat_lit 3919344777,
  nat_lit 3225317066, nat_lit 3544517733, nat_lit 2741816194, nat_lit 1575717734, nat_lit 2267306030, nat_lit 1684440573,
  nat_lit 4909955821, nat_lit 2182713799, nat_lit 3213156604, nat_lit 4542627052, nat_lit 4056947775, nat_lit 2091668768,
  nat_lit 2986924865, nat_lit 2245025607, nat_lit 3556364855, nat_lit 3420745628, nat_lit 2136915109, nat_lit 476801466,
  nat_lit 4508861525, nat_lit 3962683543, nat_lit 4476960346, nat_lit 1637104264, nat_lit 3175841470, nat_lit 4926905754,
  nat_lit 4368495856, nat_lit 4764861110, nat_lit 295405335, nat_lit 4241048186, nat_lit 2585284994, nat_lit 466269219,
  nat_lit 1542139745, nat_lit 1553079332, nat_lit 3177997234, nat_lit 2308628577, nat_lit 2620360723, nat_lit 1560965639,
  nat_lit 4986381409, nat_lit 4608352266, nat_lit 1878523229, nat_lit 1577318964, nat_lit 1421193097, nat_lit 2029882238,
  nat_lit 265707709, nat_lit 400990963, nat_lit 1489245451, nat_lit 1253946530, nat_lit 3545344982, nat_lit 4953502214,
  nat_lit 3358428078, nat_lit 1773039896, nat_lit 340737964, nat_lit 2183724292, nat_lit 998175340, nat_lit 203475300,
  nat_lit 1132181533, nat_lit 2215865584, nat_lit 203781569, nat_lit 612014249, nat_lit 763352390, nat_lit 3697958327,
  nat_lit 3405016018, nat_lit 378400651, nat_lit 3551445809, nat_lit 2378213539, nat_lit 633907410, nat_lit 3970007563,
  nat_lit 2363340083, nat_lit 3327897278, nat_lit 3189978743, nat_lit 556891102, nat_lit 3542055986, nat_lit 1908955973,
  nat_lit 732183227, nat_lit 227229186, nat_lit 3828300804, nat_lit 2108235290, nat_lit 1667350804, nat_lit 2655084094,
  nat_lit 1138116232, nat_lit 1805178266, nat_lit 4119700748, nat_lit 3060983013, nat_lit 3880958880, nat_lit 4242452273,
  nat_lit 2466607226, nat_lit 3441432354, nat_lit 3729865351, nat_lit 1633749021, nat_lit 4729443416, nat_lit 4691216367,
  nat_lit 1059665243, nat_lit 2039506358, nat_lit 421442799, nat_lit 4045452122, nat_lit 4217753603, nat_lit 4290213127,
  nat_lit 1702655239, nat_lit 1576374404, nat_lit 2384529268, nat_lit 1853746888, nat_lit 3271772027, nat_lit 3758110737,
  nat_lit 3869316977, nat_lit 674851198, nat_lit 1715388983, nat_lit 1471386728, nat_lit 436534366, nat_lit 4836440834,
  nat_lit 987281758, nat_lit 2319441086, nat_lit 1329790105, nat_lit 3852430875, nat_lit 2311803485, nat_lit 2874655380,
  nat_lit 3129012816, nat_lit 1172067680, nat_lit 4185744451, nat_lit 3740166897, nat_lit 1205919204, nat_lit 3777298940,
  nat_lit 2082976207, nat_lit 1921354169, nat_lit 1124199349, nat_lit 3587147465, nat_lit 1094929344, nat_lit 2715828716,
  nat_lit 4065212309, nat_lit 2976143250, nat_lit 2240982960, nat_lit 1297734101, nat_lit 3633810359, nat_lit 1624769171,
  nat_lit 513854114, nat_lit 4856445442, nat_lit 2031261324, nat_lit 3101019061, nat_lit 793351950, nat_lit 615082584,
  nat_lit 1202696001, nat_lit 2054663314, nat_lit 1373095153, nat_lit 4883860183, nat_lit 3631312982, nat_lit 2958066529,
  nat_lit 4492656569, nat_lit 2047158345, nat_lit 4883146792, nat_lit 4092844388, nat_lit 2344895307, nat_lit 3441988993,
  nat_lit 59964266, nat_lit 114250621, nat_lit 4325682425, nat_lit 1347858970, nat_lit 4420209394, nat_lit 4967629990,
  nat_lit 3820644480, nat_lit 402628057, nat_lit 2970314165, nat_lit 1697519419, nat_lit 434834249, nat_lit 189156160,
  nat_lit 2344989623, nat_lit 367607581, nat_lit 3678240103, nat_lit 4499543377, nat_lit 3353309075, nat_lit 2223839176,
  nat_lit 245849409, nat_lit 8926614, nat_lit 2199003533, nat_lit 3176346148, nat_lit 1325611365, nat_lit 4434735316,
  nat_lit 1290364861, nat_lit 3592976127, nat_lit 2290529809, nat_lit 4942924896, nat_lit 2827531931, nat_lit 1853701775,
  nat_lit 4559763293, nat_lit 2688414999, nat_lit 2184625957, nat_lit 2706776577, nat_lit 1607966673, nat_lit 1761920037,
  nat_lit 2268288711, nat_lit 4078892064, nat_lit 2110187345, nat_lit 4817412471, nat_lit 4730818775, nat_lit 3907237332,
  nat_lit 3736314160, nat_lit 4965963228, nat_lit 4610300075, nat_lit 394143824, nat_lit 348342994, nat_lit 2415302869,
  nat_lit 3143862575, nat_lit 1885082602, nat_lit 2741309497, nat_lit 4479912129, nat_lit 2777608907, nat_lit 4051651068,
  nat_lit 870753771, nat_lit 1610626768, nat_lit 1113971158, nat_lit 3828694886, nat_lit 905949745, nat_lit 1628245193,
  nat_lit 3306962206, nat_lit 4185594897, nat_lit 187689538, nat_lit 873009941, nat_lit 263896552, nat_lit 2374840638,
  nat_lit 1748268652, nat_lit 3231442168, nat_lit 759435602, nat_lit 1822514535, nat_lit 2681372088, nat_lit 816770864,
  nat_lit 4171668224, nat_lit 2110499294, nat_lit 141190200, nat_lit 630529114, nat_lit 4063925050, nat_lit 3837078576,
  nat_lit 2803296630, nat_lit 3899880532, nat_lit 3734138902, nat_lit 2150274263, nat_lit 2421577619, nat_lit 3563944788,
  nat_lit 4678609757, nat_lit 1055154805, nat_lit 135154927, nat_lit 3101312621, nat_lit 2547292987, nat_lit 3872500522,
  nat_lit 494320402, nat_lit 4486106996, nat_lit 1637015347, nat_lit 4591994810, nat_lit 2770419485, nat_lit 2777507531,
  nat_lit 4943978047, nat_lit 1003963983, nat_lit 1852099987, nat_lit 2909392884, nat_lit 3848352892, nat_lit 2467866823,
  nat_lit 950671475, nat_lit 402624198, nat_lit 3842109702, nat_lit 1922636251, nat_lit 2952972811, nat_lit 4863698184,
  nat_lit 870216503, nat_lit 1180353097, nat_lit 4444210917, nat_lit 2119215153, nat_lit 4468413498, nat_lit 1441532705,
  nat_lit 3315016914, nat_lit 4831160820, nat_lit 4725104190, nat_lit 3274786112, nat_lit 3220030681, nat_lit 4824823516,
  nat_lit 2343400889, nat_lit 4903642955, nat_lit 2281383252, nat_lit 2063675314, nat_lit 3543661074, nat_lit 2113845380,
  nat_lit 1626941487, nat_lit 2177566635, nat_lit 717248589, nat_lit 1409257356, nat_lit 1671049437, nat_lit 2041208671,
  nat_lit 3026328065, nat_lit 3641496673, nat_lit 2179219902, nat_lit 1215639452, nat_lit 3340584579, nat_lit 963818078,
  nat_lit 3492069261, nat_lit 4022272828, nat_lit 4468048603, nat_lit 4117459863, nat_lit 4078568770, nat_lit 2421572530,
  nat_lit 1135451155, nat_lit 207374885, nat_lit 1463885427, nat_lit 4351425594, nat_lit 2438731225, nat_lit 815308700,
  nat_lit 1887288817, nat_lit 2377331760, nat_lit 3474808593, nat_lit 1974003441, nat_lit 108461476, nat_lit 1969533349,
  nat_lit 1244949364, nat_lit 3823598277, nat_lit 4162873965, nat_lit 4705562856, nat_lit 2835112371, nat_lit 199587385,
  nat_lit 2844654136, nat_lit 4383357379, nat_lit 3443552701, nat_lit 1589153373, nat_lit 3314989500, nat_lit 1247831083,
  nat_lit 3437265394, nat_lit 4658432756, nat_lit 1612507141, nat_lit 3804816529, nat_lit 2876047491, nat_lit 4240855634,
  nat_lit 4800571338, nat_lit 925169814, nat_lit 3891016851, nat_lit 760159256, nat_lit 3366200003, nat_lit 303914450,
  nat_lit 1415589740, nat_lit 2620482987, nat_lit 1830293636, nat_lit 3207726008, nat_lit 468607680, nat_lit 646026815,
  nat_lit 4855353048, nat_lit 2698977117, nat_lit 3221904088, nat_lit 892157018, nat_lit 2498806914, nat_lit 4867396883,
  nat_lit 2511905157, nat_lit 4864908241, nat_lit 2100281904, nat_lit 591464276, nat_lit 4917799781, nat_lit 1744248922,
  nat_lit 4755887669, nat_lit 1974209398, nat_lit 4015554805, nat_lit 3055262742, nat_lit 2442709535, nat_lit 1643885444,
  nat_lit 3644033301, nat_lit 684203352, nat_lit 4624767167, nat_lit 3333927118, nat_lit 155143594, nat_lit 2505068028,
  nat_lit 569983284, nat_lit 373766506, nat_lit 3766416497, nat_lit 2195080563, nat_lit 4147369605, nat_lit 4289066044,
  nat_lit 3142769544, nat_lit 60201319, nat_lit 142524450, nat_lit 4272669999, nat_lit 1774819926, nat_lit 423273874,
  nat_lit 79252622, nat_lit 1095880079, nat_lit 720522489, nat_lit 3658666943, nat_lit 2603953343, nat_lit 2486573506,
  nat_lit 4866926740, nat_lit 4024601055, nat_lit 4053050648, nat_lit 1119999042, nat_lit 1083884251, nat_lit 3494510169,
  nat_lit 2674475744, nat_lit 1834384857, nat_lit 53220091, nat_lit 3103676013, nat_lit 3448243781, nat_lit 3456166637,
  nat_lit 3267490515, nat_lit 2332293920, nat_lit 1193684036, nat_lit 4350683151, nat_lit 1215068305, nat_lit 671443933,
  nat_lit 1362227759, nat_lit 4292814771, nat_lit 1480269441, nat_lit 4242993015, nat_lit 2797445552, nat_lit 2808863109,
  nat_lit 1263050502, nat_lit 372256931, nat_lit 3662043787, nat_lit 4472110607, nat_lit 2482975422, nat_lit 1017238384,
  nat_lit 1007540992, nat_lit 2565155572, nat_lit 2941069589, nat_lit 4083157031, nat_lit 3677476636, nat_lit 3431175940,
  nat_lit 1418050279, nat_lit 549635999, nat_lit 1434344399, nat_lit 1085885009, nat_lit 3378582113, nat_lit 4216113237,
  nat_lit 3214874210, nat_lit 2695629034, nat_lit 4846940540, nat_lit 262932671, nat_lit 3861833183, nat_lit 1904999995,
  nat_lit 1878529378, nat_lit 3672851819, nat_lit 4653346441, nat_lit 2870995802, nat_lit 2728634884, nat_lit 556050363,
  nat_lit 3009670012, nat_lit 925031332, nat_lit 2111413478, nat_lit 3055694111, nat_lit 1897448882, nat_lit 4360379582,
  nat_lit 4553030384, nat_lit 3167751874, nat_lit 722400733, nat_lit 2459743881, nat_lit 2285971785, nat_lit 2368660565,
  nat_lit 2799997017, nat_lit 4709649963, nat_lit 1875675563, nat_lit 4245553302, nat_lit 1679349383, nat_lit 654787498,
  nat_lit 4166250658, nat_lit 2363420639, nat_lit 3746810018, nat_lit 2830404034, nat_lit 1174293898, nat_lit 4383600403,
  nat_lit 3236338625, nat_lit 1430849476, nat_lit 3404880475, nat_lit 1366999968, nat_lit 3361668645, nat_lit 135202267,
  nat_lit 3791684237, nat_lit 1225030453, nat_lit 262144004, nat_lit 1350022577, nat_lit 4162847310, nat_lit 2537764764,
  nat_lit 2971281053, nat_lit 3743994752, nat_lit 2084279125, nat_lit 3192042363, nat_lit 2413431548, nat_lit 3766027007,
  nat_lit 191111036, nat_lit 4218255653, nat_lit 2466059843, nat_lit 2591759947, nat_lit 3276154, nat_lit 1123731730,
  nat_lit 3537039078, nat_lit 3437530456, nat_lit 2619276621, nat_lit 4146381464, nat_lit 228047348, nat_lit 1738659026,
  nat_lit 3593283989, nat_lit 4772961902, nat_lit 1508525154, nat_lit 4522008769, nat_lit 3484182141, nat_lit 2078176908,
  nat_lit 1370169253, nat_lit 2273844783, nat_lit 1106881352, nat_lit 2421454793, nat_lit 4284606398, nat_lit 4025142376,
  nat_lit 2502841385, nat_lit 2007367948, nat_lit 670156590, nat_lit 108221659, nat_lit 207006002, nat_lit 511741768,
  nat_lit 361951956, nat_lit 782452148, nat_lit 214188450, nat_lit 2593386907, nat_lit 3594439588, nat_lit 3900614771,
  nat_lit 3383063561, nat_lit 1833215244, nat_lit 2747304296, nat_lit 3079715724, nat_lit 4822846808, nat_lit 3853709442,
  nat_lit 1819238608, nat_lit 4257087610, nat_lit 380195337, nat_lit 1483049143, nat_lit 1796898700, nat_lit 3191398827,
  nat_lit 381405173, nat_lit 10074955, nat_lit 3630822131, nat_lit 3917885071, nat_lit 2032803157, nat_lit 2189331791,
  nat_lit 3347773652, nat_lit 3357438007, nat_lit 3692817856, nat_lit 3087284589, nat_lit 3241122511, nat_lit 2072207217,
  nat_lit 1059713549, nat_lit 1233433267, nat_lit 4929179082, nat_lit 4243917481, nat_lit 2876693903, nat_lit 2062068697,
  nat_lit 1112844551, nat_lit 364069698, nat_lit 776313712, nat_lit 3552524339, nat_lit 3049775948, nat_lit 965303453,
  nat_lit 1054261537, nat_lit 266648275, nat_lit 1940924427, nat_lit 1977464012, nat_lit 3967394069, nat_lit 3691361538,
  nat_lit 3233888936, nat_lit 1756884178, nat_lit 924032683, nat_lit 3611458017, nat_lit 207729904, nat_lit 2940331000,
  nat_lit 1346425990, nat_lit 1454762848, nat_lit 512579936, nat_lit 1845764828, nat_lit 4303798049, nat_lit 123339607,
  nat_lit 2234825478, nat_lit 2126485179, nat_lit 3932886206, nat_lit 26235146, nat_lit 2206694006, nat_lit 153881187,
  nat_lit 2278926544, nat_lit 1392558110, nat_lit 3990380840, nat_lit 3582641140, nat_lit 3270676452, nat_lit 3507339705,
  nat_lit 4441615742, nat_lit 2698568845, nat_lit 3848704199, nat_lit 3904434098, nat_lit 1670148732, nat_lit 185012629,
  nat_lit 4710307560, nat_lit 3364334499, nat_lit 3036594119, nat_lit 4666286759, nat_lit 3612888211, nat_lit 1725347340,
  nat_lit 2504297744, nat_lit 1137889772, nat_lit 1791122293, nat_lit 4312912495, nat_lit 2328963869, nat_lit 3433478043,
  nat_lit 1487919588, nat_lit 823248188, nat_lit 1583531459, nat_lit 4091633111, nat_lit 1924596198, nat_lit 3339509657,
  nat_lit 2594314925, nat_lit 2389016800, nat_lit 1275348931, nat_lit 4479300880, nat_lit 472957177, nat_lit 4800465040,
  nat_lit 3435011601, nat_lit 181125286, nat_lit 2879330737, nat_lit 782602275, nat_lit 4989994185, nat_lit 4772550021,
  nat_lit 2387473278, nat_lit 4236509397, nat_lit 2151555884, nat_lit 1061173988, nat_lit 24908624, nat_lit 1627342096,
  nat_lit 4574966568, nat_lit 2251502966, nat_lit 2026563000, nat_lit 118501586, nat_lit 1319237179, nat_lit 1566896751,
  nat_lit 2515890050, nat_lit 1903048309, nat_lit 1941520179, nat_lit 3801011937, nat_lit 1231620837, nat_lit 961569503,
  nat_lit 1312366246, nat_lit 1317264478, nat_lit 2647520433, nat_lit 4936961361, nat_lit 3259647927, nat_lit 811799211,
  nat_lit 2873260949, nat_lit 877639574, nat_lit 4205194121, nat_lit 4622303125, nat_lit 4210897678, nat_lit 3419101900,
  nat_lit 4767482826, nat_lit 280091416, nat_lit 1034265848, nat_lit 4201278743, nat_lit 1615880729, nat_lit 2535661683,
  nat_lit 1873054794, nat_lit 1523892069, nat_lit 4166908123, nat_lit 2147739615, nat_lit 3015163708, nat_lit 1128666590,
  nat_lit 3319735827, nat_lit 2818925663, nat_lit 3827816735, nat_lit 783182400, nat_lit 2569021961, nat_lit 2171582027,
  nat_lit 4710062825, nat_lit 3883980370, nat_lit 3876507496, nat_lit 2515862035, nat_lit 3094717493, nat_lit 2806266054,
  nat_lit 1099257983, nat_lit 877180115, nat_lit 1179861405, nat_lit 4827766380, nat_lit 4228144449, nat_lit 404095212,
  nat_lit 1386328938, nat_lit 1882986322, nat_lit 4496691691, nat_lit 847460603, nat_lit 676119292, nat_lit 1707176662,
  nat_lit 3951038508, nat_lit 3556531821, nat_lit 3302443402, nat_lit 3622677809, nat_lit 3708239607, nat_lit 1199613649,
  nat_lit 443421619, nat_lit 3293474262, nat_lit 1131174634, nat_lit 1137170959, nat_lit 3884487455, nat_lit 2349206395,
  nat_lit 186666087, nat_lit 2058491816, nat_lit 1822366649, nat_lit 3511751659, nat_lit 3462650282, nat_lit 561779137,
  nat_lit 1007800370, nat_lit 4327668202, nat_lit 3617362737, nat_lit 4645374083, nat_lit 3525753187, nat_lit 3963127149,
  nat_lit 1052816542, nat_lit 4505091996, nat_lit 831460443, nat_lit 2221332288, nat_lit 2860893489, nat_lit 4938781765,
  nat_lit 3023051642, nat_lit 3224694466, nat_lit 2195015886, nat_lit 2387377477, nat_lit 1694879137, nat_lit 3183748262,
  nat_lit 3098108793, nat_lit 3570525885, nat_lit 1139380363, nat_lit 3332695537, nat_lit 2633936299, nat_lit 1000067698,
  nat_lit 3165551068, nat_lit 874672492, nat_lit 125556500, nat_lit 3444240246, nat_lit 2861200319, nat_lit 551624239,
  nat_lit 2265301237, nat_lit 439337300, nat_lit 1246335183, nat_lit 904112917, nat_lit 352443408, nat_lit 2392526067,
  nat_lit 3666722343, nat_lit 4023408917, nat_lit 1662661173, nat_lit 2702055220, nat_lit 729342262, nat_lit 1831403083,
  nat_lit 1033002796, nat_lit 3097494212, nat_lit 516884957, nat_lit 897634997, nat_lit 2819983910, nat_lit 585046250,
  nat_lit 1676468877, nat_lit 1372195460, nat_lit 2104390343, nat_lit 4829458387, nat_lit 2210563458, nat_lit 2439368394,
  nat_lit 4052608132, nat_lit 2268206647, nat_lit 3819272231, nat_lit 1431616066, nat_lit 3719355475, nat_lit 799700859,
  nat_lit 2408536431, nat_lit 1745081414, nat_lit 3401792591, nat_lit 232290644, nat_lit 3515205912, nat_lit 2768310202,
  nat_lit 3267202903, nat_lit 1219009929, nat_lit 567932447, nat_lit 3199321753, nat_lit 4660577026, nat_lit 1125264889,
  nat_lit 2287783133, nat_lit 4966016503, nat_lit 3987744503, nat_lit 4886871162, nat_lit 2768304818, nat_lit 2986220444,
  nat_lit 2627054223, nat_lit 658710823, nat_lit 970490021, nat_lit 3727006661, nat_lit 4796923180, nat_lit 4928854180,
  nat_lit 46477727, nat_lit 582141609, nat_lit 3756853276, nat_lit 1243487784, nat_lit 1223055643, nat_lit 2086523074,
  nat_lit 2428684691, nat_lit 2578086233, nat_lit 723503043]


theorem tables_F : chkF 0 2495721915 O (E.drop 1) = true := by decide +kernel

theorem tables_H : chkH (O.drop 1) (1 :: E.drop 1) H [] = true := by decide +kernel

theorem ev_zero : Rep (ev 0) 2495721915 := by
  refine Rep.of_mul (d := 2) (b := 1) (by decide +kernel) ?_ (by decide +kernel)
  simpa [ev] using Rep.nat 1

theorem RepL.drop_one {f : ℕ → ℚ} {i : ℕ} : ∀ {l : List ℕ}, RepL f i l → RepL f (i + 1) (l.drop 1)
  | [], _ => trivial
  | _ :: _, h => h.2

theorem RepL.congr {f g : ℕ → ℚ} : ∀ {l : List ℕ} {i : ℕ}, (∀ j, i ≤ j → f j = g j) →
    RepL f i l → RepL g i l
  | [], _, _, _ => trivial
  | _ :: _, i, hfg, h => ⟨hfg i le_rfl ▸ h.1, RepL.congr (fun j hj => hfg j (by omega)) h.2⟩

theorem O_length : O.length = 795 := by decide +kernel
theorem E_length : (E.drop 1).length = 795 := by decide +kernel
theorem H_length : H.length = 795 := by decide +kernel

/-- Every entry of the table `H` is the residue of `B_{2j}(1)/(2j)!`. -/
theorem H_rep : RepL h 0 H := by
  obtain ⟨hO, hE⟩ := chkF_sound O 0 _ (E.drop 1) tables_F (by rw [O_length, E_length]) ev_zero
  refine chkH_sound (O.drop 1) hO.drop_one H (1 :: E.drop 1) [] tables_H ?_ ⟨?_, ?_⟩ trivial
  · rw [List.length_drop, O_length, H_length]
    simp
  · simpa [rhs] using Rep.nat 1
  · exact RepL.congr (fun j hj => by simp [rhs, show j ≠ 0 by simp at hj; omega]) hE

/-! ## Part 4: the sum and the residue of `a(1589)` -/

/-- `u j = (2j)# * (2j)!`, the weight of `h j` in the sum. -/
def u (j : ℕ) : ℕ := pr (2 * j) * (2 * j).factorial

/-- The ratio `u (j+1) / u j`. -/
def r (j : ℕ) : ℕ := (2 * j + 1) * (2 * j + 2) * (qf (2 * j + 1) * qf (2 * j + 2))

theorem u_succ (j : ℕ) : u (j + 1) = r j * u j := by
  rw [u, u, r, show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pr, pr, Nat.factorial_succ,
    Nat.factorial_succ]
  ring

theorem qf_pos (k : ℕ) : 0 < qf k := by
  unfold qf
  cases hk : isp k
  · simp
  · simp only [isp, Bool.and_eq_true, Nat.ble_eq] at hk
    simp only [cond_true]
    omega

theorem pr_pos : ∀ k, 0 < pr k
  | 0 => by simp [pr]
  | k + 1 => Nat.mul_pos (qf_pos _) (pr_pos k)

theorem u_ne (j : ℕ) : (u j : ℚ) ≠ 0 := by
  have : 0 < u j := Nat.mul_pos (pr_pos _) (Nat.factorial_pos _)
  positivity

/-- Horner evaluation modulo `M` of `∑ u_j h_j`. -/
def hor : ℕ → List ℕ → ℕ
  | _, [] => 0
  | j, w :: l => (w + r j * hor (j + 1) l) % M

theorem hor_rep : ∀ (l : List ℕ) (j : ℕ), RepL h j l →
    Rep (∑ i ∈ range l.length, (u (j + i) : ℚ) / u j * h (j + i)) (hor j l)
  | [], _, _ => by simpa [hor] using Rep.nat 0
  | w :: l, j, hL => by
    have ih := hor_rep l (j + 1) hL.2
    have key := hL.1.add ((Rep.nat (r j)).mul ih)
    refine Rep.congr ?_ (Nat.mod_mod _ _)
    convert key using 1
    rw [List.length_cons, sum_range_succ', add_comm, add_zero, div_self (u_ne j), one_mul, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show j + (i + 1) = j + 1 + i by ring, u_succ j]
    have h1 := u_ne j
    have h2 : (r j : ℚ) ≠ 0 := by
      intro h0
      apply u_ne (j + 1)
      rw [u_succ]
      push_cast
      rw [h0, zero_mul]
    push_cast
    field_simp

/-- The primorial modulo `M`. -/
def prM : ℕ → ℕ
  | 0 => 1
  | k + 1 => qf (k + 1) * prM k % M

theorem prM_eq : ∀ k, prM k % M = pr k % M
  | 0 => rfl
  | k + 1 => by rw [prM, pr, Nat.mod_mod, Nat.mul_mod, prM_eq k, ← Nat.mul_mod]

theorem residue_check : prM 1589 * (2495721915 + hor 0 H) % M = 806107956 % M := by
  decide +kernel

theorem sum_1589 : ∑ k ∈ range 1589, (primorial k : ℚ) * bernoulli' k
    = 1 / 2 + ∑ i ∈ range 795, (u (0 + i) : ℚ) / u 0 * h (0 + i) := by
  rw [show 1589 = 2 * (793 + 1) + 1 by norm_num, sum_even_odd,
    sum_odd (fun k => (primorial k : ℚ)), primorial_one, Nat.cast_one, add_comm (1 / 2 : ℚ)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [primorial_eq_pr (by omega : 2 * j < 1681), zero_add, h, u, u]
  have : ((2 * j).factorial : ℚ) ≠ 0 := by positivity
  simp only [mul_zero, pr, Nat.factorial_zero, mul_one, Nat.cast_one, div_one]
  push_cast
  field_simp

/-- `a(1589) ≡ 276 * 1709^2 (mod 1709^3)`. -/
theorem a_1589_mod : (1709 ^ 3 : ℤ) ∣ a 1589 - 276 * 1709 ^ 2 := by
  have h1 : Rep (a 1589 : ℚ) 806107956 := by
    rw [a_cast, aRat_eq, sum_1589, primorial_eq_pr (by norm_num)]
    have hs := hor_rep H 0 H_rep
    rw [H_length] at hs
    have hh : Rep (1 / 2 : ℚ) 2495721915 := by simpa [ev] using ev_zero
    refine Rep.congr ((Rep.nat (pr 1589)).mul (hh.add hs)) ?_
    rw [← residue_check, Nat.mul_mod, prM_eq, ← Nat.mul_mod]
  have h2 := h1.int_dvd
  rw [M_eq] at h2
  norm_num at h2 ⊢
  exact h2

/-! ## Part 5: the counterexample -/

theorem prime_1709 : Nat.Prime 1709 := by norm_num

/-- `1709^2` divides `a(1589)`. -/
theorem sq_dvd_a_1589 : (1709 ^ 2 : ℤ) ∣ a 1589 := by
  have h1 : (1709 ^ 2 : ℤ) ∣ a 1589 - 276 * 1709 ^ 2 :=
    (pow_dvd_pow (1709 : ℤ) (by norm_num : 2 ≤ 3)).trans a_1589_mod
  exact (dvd_sub_left (Dvd.intro_left _ rfl)).1 h1

/-- `1709^3` does not divide `a(1589)`, so the exact power of `1709` in `a(1589)` is `1709^2`. -/
theorem cube_not_dvd_a_1589 : ¬ (1709 ^ 3 : ℤ) ∣ a 1589 := by
  intro h1
  have h2 := (dvd_sub_right h1).1 a_1589_mod
  norm_num at h2

theorem a_1589_not_squarefree : ¬ Squarefree (a 1589) := by
  intro hs
  have h1 := hs 1709 (by simpa [sq] using sq_dvd_a_1589)
  rw [Int.isUnit_iff] at h1
  norm_num at h1

/-- The conjecture in OEIS A403966, "a(n) is squarefree for n >= 7", is false. -/
theorem conjecture_false : ¬ ∀ n : ℕ, 7 ≤ n → Squarefree (a n) :=
  fun hc => a_1589_not_squarefree (hc 1589 (by norm_num))

/-- `a(2j) = a(2j-1)` for `j ≥ 2`, written with `j = i + 2`. -/
theorem a_even (i : ℕ) : a (2 * i + 4) = a (2 * i + 3) := by
  have hp : primorial (2 * i + 4) = primorial (2 * i + 3) :=
    primorial_succ (by omega) ⟨i + 1, by ring⟩
  have : aRat (2 * i + 4) = aRat (2 * i + 3) := by
    rw [aRat_eq, aRat_eq, hp, sum_range_succ _ (2 * i + 3),
      bernoulli'_eq_zero_of_odd ⟨i + 1, by ring⟩ (by omega), mul_zero, add_zero]
  rw [a, a, this]

/-- The next term is the same number, so it is a second counterexample. -/
theorem sq_dvd_a_1590 : (1709 ^ 2 : ℤ) ∣ a 1590 := by
  rw [show a 1590 = a 1589 from a_even 793]
  exact sq_dvd_a_1589

/-! ### The terms listed in the OEIS entry -/

theorem b0 : bernoulli' 0 = 1 := bernoulli'_zero
theorem b2 : bernoulli' 2 = 1 / 6 := bernoulli'_two
theorem b4 : bernoulli' 4 = -1 / 30 := bernoulli'_four
theorem b6 : bernoulli' 6 = (1 / 42) := by
  have := recurrence 3
  norm_num [sum_range_succ, h, od, rhs, ev, Nat.factorial, b0, b2, b4] at this
  linarith
theorem b8 : bernoulli' 8 = (-1 / 30) := by
  have := recurrence 4
  norm_num [sum_range_succ, h, od, rhs, ev, Nat.factorial, b0, b2, b4, b6] at this
  linarith
theorem b10 : bernoulli' 10 = (5 / 66) := by
  have := recurrence 5
  norm_num [sum_range_succ, h, od, rhs, ev, Nat.factorial, b0, b2, b4, b6, b8] at this
  linarith
theorem b12 : bernoulli' 12 = (-691 / 2730) := by
  have := recurrence 6
  norm_num [sum_range_succ, h, od, rhs, ev, Nat.factorial, b0, b2, b4, b6, b8, b10] at this
  linarith
theorem b14 : bernoulli' 14 = (7 / 6) := by
  have := recurrence 7
  norm_num [sum_range_succ, h, od, rhs, ev, Nat.factorial, b0, b2, b4, b6, b8, b10, b12] at this
  linarith
theorem b16 : bernoulli' 16 = (-3617 / 510) := by
  have := recurrence 8
  norm_num [sum_range_succ, h, od, rhs, ev, Nat.factorial, b0, b2, b4, b6, b8, b10, b12, b14] at this
  linarith
theorem b18 : bernoulli' 18 = (43867 / 798) := by
  have := recurrence 9
  norm_num [sum_range_succ, h, od, rhs, ev, Nat.factorial, b0, b2, b4, b6, b8, b10, b12, b14, b16] at this
  linarith
theorem b20 : bernoulli' 20 = (-174611 / 330) := by
  have := recurrence 10
  norm_num [sum_range_succ, h, od, rhs, ev, Nat.factorial, b0, b2, b4, b6, b8, b10, b12, b14, b16, b18] at this
  linarith
theorem b22 : bernoulli' 22 = (854513 / 138) := by
  have := recurrence 11
  norm_num [sum_range_succ, h, od, rhs, ev, Nat.factorial, b0, b2, b4, b6, b8, b10, b12, b14, b16, b18, b20] at this
  linarith
theorem b24 : bernoulli' 24 = (-236364091 / 2730) := by
  have := recurrence 12
  norm_num [sum_range_succ, h, od, rhs, ev, Nat.factorial, b0, b2, b4, b6, b8, b10, b12, b14, b16, b18, b20, b22] at this
  linarith
theorem b1 : bernoulli' 1 = 1 / 2 := bernoulli'_one
theorem b3 : bernoulli' 3 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem b5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem b7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem b9 : bernoulli' 9 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem b11 : bernoulli' 11 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem b13 : bernoulli' 13 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem b15 : bernoulli' 15 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem b17 : bernoulli' 17 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem b19 : bernoulli' 19 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem b21 : bernoulli' 21 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem b23 : bernoulli' 23 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
theorem p0 : primorial 0 = 1 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p1 : primorial 1 = 1 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p2 : primorial 2 = 2 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p3 : primorial 3 = 6 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p4 : primorial 4 = 6 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p5 : primorial 5 = 30 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p6 : primorial 6 = 30 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p7 : primorial 7 = 210 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p8 : primorial 8 = 210 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p9 : primorial 9 = 210 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p10 : primorial 10 = 210 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p11 : primorial 11 = 2310 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p12 : primorial 12 = 2310 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p13 : primorial 13 = 30030 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p14 : primorial 14 = 30030 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p15 : primorial 15 = 30030 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p16 : primorial 16 = 30030 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p17 : primorial 17 = 510510 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p18 : primorial 18 = 510510 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p19 : primorial 19 = 9699690 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p20 : primorial 20 = 9699690 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p21 : primorial 21 = 9699690 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p22 : primorial 22 = 9699690 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p23 : primorial 23 = 223092870 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p24 : primorial 24 = 223092870 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel
theorem p25 : primorial 25 = 223092870 := by
  rw [primorial_eq_pr (by norm_num)]; decide +kernel

/-- The sum in the definition. -/
noncomputable def S (n : ℕ) : ℚ := ∑ k ∈ range n, (primorial k : ℚ) * bernoulli' k

theorem S_succ (n : ℕ) : S (n + 1) = S n + (primorial n : ℚ) * bernoulli' n := sum_range_succ _ _

theorem s0 : S 0 = 0 := rfl
theorem s1 : S 1 = 1 := by
  rw [S_succ, s0, p0, b0]; norm_num
theorem s2 : S 2 = (3 / 2) := by
  rw [S_succ, s1, p1, b1]; norm_num
theorem s3 : S 3 = (11 / 6) := by
  rw [S_succ, s2, p2, b2]; norm_num
theorem s4 : S 4 = (11 / 6) := by
  rw [S_succ, s3, p3, b3]; norm_num
theorem s5 : S 5 = (49 / 30) := by
  rw [S_succ, s4, p4, b4]; norm_num
theorem s6 : S 6 = (49 / 30) := by
  rw [S_succ, s5, p5, b5]; norm_num
theorem s7 : S 7 = (493 / 210) := by
  rw [S_succ, s6, p6, b6]; norm_num
theorem s8 : S 8 = (493 / 210) := by
  rw [S_succ, s7, p7, b7]; norm_num
theorem s9 : S 9 = (-977 / 210) := by
  rw [S_succ, s8, p8, b8]; norm_num
theorem s10 : S 10 = (-977 / 210) := by
  rw [S_succ, s9, p9, b9]; norm_num
theorem s11 : S 11 = (26003 / 2310) := by
  rw [S_succ, s10, p10, b10]; norm_num
theorem s12 : S 12 = (26003 / 2310) := by
  rw [S_succ, s11, p11, b11]; norm_num
theorem s13 : S 13 = (-17220271 / 30030) := by
  rw [S_succ, s12, p12, b12]; norm_num
theorem s14 : S 14 = (-17220271 / 30030) := by
  rw [S_succ, s13, p13, b13]; norm_num
theorem s15 : S 15 = (1034880779 / 30030) := by
  rw [S_succ, s14, p14, b14]; norm_num
theorem s16 : S 16 = (1034880779 / 30030) := by
  rw [S_succ, s15, p15, b15]; norm_num
theorem s17 : S 17 = (-91134155267 / 510510) := by
  rw [S_succ, s16, p16, b16]; norm_num
theorem s18 : S 18 = (-91134155267 / 510510) := by
  rw [S_succ, s17, p17, b17]; norm_num
theorem s19 : S 19 = (270474111126277 / 9699690) := by
  rw [S_succ, s18, p18, b18]; norm_num
theorem s20 : S 20 = (270474111126277 / 9699690) := by
  rw [S_succ, s19, p19, b19]; norm_num
theorem s21 : S 21 = (-49511643756225593 / 9699690) := by
  rw [S_succ, s20, p20, b20]; norm_num
theorem s22 : S 22 = (-49511643756225593 / 9699690) := by
  rw [S_succ, s21, p21, b21]; norm_num
theorem s23 : S 23 = (12260563728762927911 / 223092870) := by
  rw [S_succ, s22, p22, b22]; norm_num
theorem s24 : S 24 = (12260563728762927911 / 223092870) := by
  rw [S_succ, s23, p23, b23]; norm_num
theorem s25 : S 25 = (-4296875745911250153319 / 223092870) := by
  rw [S_succ, s24, p24, b24]; norm_num
theorem a0 : a 0 = 0 := a_eq_of_aRat (by
  rw [aRat_eq, p0, show ∑ k ∈ range 0, (primorial k : ℚ) * bernoulli' k = _ from s0]; norm_num)
theorem a1 : a 1 = 1 := a_eq_of_aRat (by
  rw [aRat_eq, p1, show ∑ k ∈ range 1, (primorial k : ℚ) * bernoulli' k = _ from s1]; norm_num)
theorem a2 : a 2 = 3 := a_eq_of_aRat (by
  rw [aRat_eq, p2, show ∑ k ∈ range 2, (primorial k : ℚ) * bernoulli' k = _ from s2]; norm_num)
theorem a3 : a 3 = 11 := a_eq_of_aRat (by
  rw [aRat_eq, p3, show ∑ k ∈ range 3, (primorial k : ℚ) * bernoulli' k = _ from s3]; norm_num)
theorem a4 : a 4 = 11 := a_eq_of_aRat (by
  rw [aRat_eq, p4, show ∑ k ∈ range 4, (primorial k : ℚ) * bernoulli' k = _ from s4]; norm_num)
theorem a5 : a 5 = 49 := a_eq_of_aRat (by
  rw [aRat_eq, p5, show ∑ k ∈ range 5, (primorial k : ℚ) * bernoulli' k = _ from s5]; norm_num)
theorem a6 : a 6 = 49 := a_eq_of_aRat (by
  rw [aRat_eq, p6, show ∑ k ∈ range 6, (primorial k : ℚ) * bernoulli' k = _ from s6]; norm_num)
theorem a7 : a 7 = 493 := a_eq_of_aRat (by
  rw [aRat_eq, p7, show ∑ k ∈ range 7, (primorial k : ℚ) * bernoulli' k = _ from s7]; norm_num)
theorem a8 : a 8 = 493 := a_eq_of_aRat (by
  rw [aRat_eq, p8, show ∑ k ∈ range 8, (primorial k : ℚ) * bernoulli' k = _ from s8]; norm_num)
theorem a9 : a 9 = -977 := a_eq_of_aRat (by
  rw [aRat_eq, p9, show ∑ k ∈ range 9, (primorial k : ℚ) * bernoulli' k = _ from s9]; norm_num)
theorem a10 : a 10 = -977 := a_eq_of_aRat (by
  rw [aRat_eq, p10, show ∑ k ∈ range 10, (primorial k : ℚ) * bernoulli' k = _ from s10]; norm_num)
theorem a11 : a 11 = 26003 := a_eq_of_aRat (by
  rw [aRat_eq, p11, show ∑ k ∈ range 11, (primorial k : ℚ) * bernoulli' k = _ from s11]; norm_num)
theorem a12 : a 12 = 26003 := a_eq_of_aRat (by
  rw [aRat_eq, p12, show ∑ k ∈ range 12, (primorial k : ℚ) * bernoulli' k = _ from s12]; norm_num)
theorem a13 : a 13 = -17220271 := a_eq_of_aRat (by
  rw [aRat_eq, p13, show ∑ k ∈ range 13, (primorial k : ℚ) * bernoulli' k = _ from s13]; norm_num)
theorem a14 : a 14 = -17220271 := a_eq_of_aRat (by
  rw [aRat_eq, p14, show ∑ k ∈ range 14, (primorial k : ℚ) * bernoulli' k = _ from s14]; norm_num)
theorem a15 : a 15 = 1034880779 := a_eq_of_aRat (by
  rw [aRat_eq, p15, show ∑ k ∈ range 15, (primorial k : ℚ) * bernoulli' k = _ from s15]; norm_num)
theorem a16 : a 16 = 1034880779 := a_eq_of_aRat (by
  rw [aRat_eq, p16, show ∑ k ∈ range 16, (primorial k : ℚ) * bernoulli' k = _ from s16]; norm_num)
theorem a17 : a 17 = -91134155267 := a_eq_of_aRat (by
  rw [aRat_eq, p17, show ∑ k ∈ range 17, (primorial k : ℚ) * bernoulli' k = _ from s17]; norm_num)
theorem a18 : a 18 = -91134155267 := a_eq_of_aRat (by
  rw [aRat_eq, p18, show ∑ k ∈ range 18, (primorial k : ℚ) * bernoulli' k = _ from s18]; norm_num)
theorem a19 : a 19 = 270474111126277 := a_eq_of_aRat (by
  rw [aRat_eq, p19, show ∑ k ∈ range 19, (primorial k : ℚ) * bernoulli' k = _ from s19]; norm_num)
theorem a20 : a 20 = 270474111126277 := a_eq_of_aRat (by
  rw [aRat_eq, p20, show ∑ k ∈ range 20, (primorial k : ℚ) * bernoulli' k = _ from s20]; norm_num)
theorem a21 : a 21 = -49511643756225593 := a_eq_of_aRat (by
  rw [aRat_eq, p21, show ∑ k ∈ range 21, (primorial k : ℚ) * bernoulli' k = _ from s21]; norm_num)
theorem a22 : a 22 = -49511643756225593 := a_eq_of_aRat (by
  rw [aRat_eq, p22, show ∑ k ∈ range 22, (primorial k : ℚ) * bernoulli' k = _ from s22]; norm_num)
theorem a23 : a 23 = 12260563728762927911 := a_eq_of_aRat (by
  rw [aRat_eq, p23, show ∑ k ∈ range 23, (primorial k : ℚ) * bernoulli' k = _ from s23]; norm_num)
theorem a24 : a 24 = 12260563728762927911 := a_eq_of_aRat (by
  rw [aRat_eq, p24, show ∑ k ∈ range 24, (primorial k : ℚ) * bernoulli' k = _ from s24]; norm_num)
theorem a25 : a 25 = -4296875745911250153319 := a_eq_of_aRat (by
  rw [aRat_eq, p25, show ∑ k ∈ range 25, (primorial k : ℚ) * bernoulli' k = _ from s25]; norm_num)

/-- All 26 terms (n = 0..25) in the DATA section of the OEIS entry. -/
theorem oeis_data : (List.range 26).map a =
    [0, 1, 3, 11, 11, 49, 49, 493, 493, -977, -977, 26003, 26003, -17220271, -17220271,
     1034880779, 1034880779, -91134155267, -91134155267, 270474111126277, 270474111126277,
     -49511643756225593, -49511643756225593, 12260563728762927911, 12260563728762927911,
     -4296875745911250153319] := by
  simp only [List.range, List.range.loop, List.map, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25]

end A403966
