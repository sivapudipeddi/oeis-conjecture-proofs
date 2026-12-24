/-!
# Arithmetic facts behind the hull-corner results (core Lean 4.19, no Mathlib)

Everything here is checked by Lean's kernel. There is no `sorry` and no `native_decide`;
the two finite checks use `decide +kernel`.

Notation: for a modulus `m`, a "point" is a pair `(x, z)` of positive integers with
`x * z ≡ -1 (mod m)`, i.e. `(x * z + 1) % m = 0`.

* `amgm_four`, `amgm_eq`: `4xz ≤ (x+z)^2`, with equality only when `x = z`.
* `square_plus_one`: if `m = k^2 + 1` (k ≥ 1), every point has `x + z ≥ 2k`,
  and `x + z = 2k` only at `x = z = k`.  (Theorem 2 of the write-up.)
* `counterexample_min`: for `m = 294002`, every point with `x + z ≤ 3910` is `(1955, 1955)`,
  and `(1955, 1955)` is a point.  (The key fact behind Theorem 4.)
* `prime_294001`: `294001` has no divisors other than `1` and itself.
* `corner_294002`: `(1955, 292047)` is a point of the set for `m = 294002`, lies on
  `x + y = 294002`, and every other point has a smaller `y - x`.
-/

namespace HullArith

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
theorem sq_le_sq' {s t : Nat} (h : s ≤ t) : s * s ≤ t * t := Nat.mul_le_mul h h

/-- if `s * s ≤ t * t` then `s ≤ t` -/
theorem le_of_sq_le {s t : Nat} (h : s * s ≤ t * t) : s ≤ t := by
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
  refine ⟨le_of_sq_le hsq, ?_⟩
  intro hs
  have h4' : 4 * (x * z) = (x + z) * (x + z) := by
    have e : (x + z) * (x + z) = 4 * (k * k) := by rw [hs]; exact four_sq k
    omega
  have hxeq := amgm_eq x z h4'
  subst hxeq
  constructor <;> omega

/-! ## The counterexample modulus 294002 -/

def n : Nat := 294002

theorem diag : 1955 * 1955 + 1 = 13 * n := by decide

theorem diag_point : (1955 * 1955 + 1) % n = 0 := by decide

/-- checker: for level `k` and every `x` in `1..m`, if `x` divides `k n - 1` then
    `x + (k n - 1)/x > 3910` -/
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
    (hpt : (x * z + 1) % n = 0) (hs : x + z ≤ 3910) : x = 1955 ∧ z = 1955 := by
  have hn : n = 294002 := rfl
  -- level k with x z + 1 = k n
  have hdiv : x * z + 1 = n * ((x * z + 1) / n) := by
    have := Nat.mod_add_div (x * z + 1) n
    omega
  generalize hk : (x * z + 1) / n = k at hdiv
  rw [hn] at hdiv
  -- 4 x z ≤ (x+z)^2 ≤ 3910^2, so k ≤ 13
  have h4 := amgm_four x z
  have hsq : (x + z) * (x + z) ≤ 3910 * 3910 := sq_le_sq' hs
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

/-! ## The corner on the line x + y = n for n = 294002

`inP m x y` says that `(x, y)` is in the point set: `1 ≤ x, y ≤ m - 1` and `x y ≡ 1 (mod m)`.
The point `(1955, 292047)` lies on `x + y = 294002`, and every other point of the set has a
strictly smaller value of `y - x`. So the line `y - x = 290092` touches the set at this one
point only: it is a corner of the convex hull, with a strict supporting line. -/

def inP (m x y : Nat) : Prop := 1 ≤ x ∧ x < m ∧ 1 ≤ y ∧ y < m ∧ (x * y) % m = 1

theorem corner_294002 :
    inP n 1955 292047 ∧ 1955 + 292047 = n ∧
    ∀ x y, inP n x y → (x, y) ≠ (1955, 292047) → (y : Int) - x < 292047 - 1955 := by
  refine ⟨by unfold inP n; decide, by decide, ?_⟩
  intro x y hP hne
  unfold inP at hP
  have hn : n = 294002 := rfl
  rw [hn] at hP
  obtain ⟨hx1, hxn, hy1, hyn, hmod⟩ := hP
  apply Int.lt_of_not_ge
  intro hge
  -- z = n - y
  have hz : 1 ≤ 294002 - y := by omega
  have hs : x + (294002 - y) ≤ 3910 := by omega
  have hxy : x * y ≤ x * 294002 := Nat.mul_le_mul_left x (by omega)
  have hxz : x * (294002 - y) = x * 294002 - x * y := Nat.mul_sub x 294002 y
  have hpt : (x * (294002 - y) + 1) % n = 0 := by
    rw [hxz, hn]; omega
  have := counterexample_min x (294002 - y) hx1 hz hpt hs
  apply hne
  have : y = 292047 := by omega
  subst this
  rw [this.1]

end HullArith

#print axioms HullArith.square_plus_one
#print axioms HullArith.counterexample_min
#print axioms HullArith.prime_294001
#print axioms HullArith.corner_294002
