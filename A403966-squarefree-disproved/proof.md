# A counterexample to the squarefree conjecture in OEIS A403966

## 1. The sequence

OEIS A403966 (Peter Luschny, 20 December 2026) is
$$a(n) = n\# \cdot \sum_{k=0}^{n-1} k\# \cdot B_k(1).$$

- $k\#$ is the primorial: the product of all primes $\le k$, with $0\# = 1\# = 1$ (OEIS A034386).
- $B_k(x)$ is the $k$-th Bernoulli polynomial. So $B_k(1)$ is the usual Bernoulli number, with $B_1(1) = +\tfrac12$.
- First terms, $n = 0, 1, 2, \dots$: 0, 1, 3, 11, 11, 49, 49, 493, 493, -977, -977, 26003, 26003, -17220271, ...

The entry (https://oeis.org/A403966) says: "Conjecture: a(n) is squarefree (n >= 7)."

Squarefree means that no prime $p$ has $p^2 \mid a(n)$.

## 2. The claim

The conjecture is false. The number $1709$ is prime, and
$$1709^2 \mid a(1589), \qquad 1709^3 \nmid a(1589).$$
More precisely, $a(1589) \equiv 276 \cdot 1709^2 = 806107956 \pmod{1709^3}$, where $1709^3 = 4991443829$.
Also $a(1590) = a(1589)$, so $n = 1590$ is a counterexample too.

I also searched every $n$ with $7 \le n \le 1590$ and every prime $p \le 10^7$ in exact integer arithmetic. The only cases of $p^2 \mid a(n)$ are $n = 1589$ and $n = 1590$ with $p = 1709$. This search is not part of the formal proof, and it does not exclude a smaller $n$ with a prime above $10^7$.

## 3. Why it can be checked modulo $1709^3$

- By the von Staudt-Clausen theorem, every prime $q$ in the denominator of $B_k$ satisfies $q \le k+1$. Here $k \le 1588$, so $q \le 1589 < 1709$. No denominator in the sum is divisible by $1709$, and the whole sum makes sense modulo $1709^3$.
- $a(n)$ is an integer for every $n$: if $k < n$, then every prime $q$ in the denominator of $B_k$ is at most $n$ and appears there only once, so $n\# \cdot B_k(1)$ is an integer.
- $a(1590) = a(1589)$: the extra term contains $B_{1589}(1) = 0$, because $1589$ is odd and larger than $1$. Also $1590\# = 1589\#$, because $1590$ is not prime.

## 4. Check it yourself

Python 3.8 or later, no packages, exact fractions: run `check_a403966.py`.

PARI/GP, straight from the definition:

```
prim(n) = my(r=1); forprime(q=2, n, r*=q); r
a(n) = prim(n) * sum(k=0, n-1, prim(k) * if(k==1, 1/2, bernfrac(k)))
a(1589) % 1709^2          \\ 0
a(1589) % 1709^3          \\ 806107956
valuation(a(1589), 1709)  \\ 2
```

## 5. Formal proof

The claim is proved in Lean 4 (version 4.33.0) with Mathlib v4.33.0. The definition uses Mathlib's own primorial and Bernoulli polynomials:

```lean
noncomputable def aRat (n : ℕ) : ℚ :=
  (primorial n : ℚ) * ∑ k ∈ range n, (primorial k : ℚ) * (Polynomial.bernoulli k).eval 1
noncomputable def a (n : ℕ) : ℤ := (aRat n).num
```

The main theorems:

```lean
theorem a_cast (n : ℕ) : (a n : ℚ) = aRat n            (the formula always gives an integer)
theorem oeis_data                                      (a 0, ..., a 25 are the 26 terms listed in the entry)
theorem a_1589_mod : (1709 ^ 3 : ℤ) ∣ a 1589 - 276 * 1709 ^ 2
theorem sq_dvd_a_1589 : (1709 ^ 2 : ℤ) ∣ a 1589
theorem cube_not_dvd_a_1589 : ¬ (1709 ^ 3 : ℤ) ∣ a 1589
theorem conjecture_false : ¬ ∀ n : ℕ, 7 ≤ n → Squarefree (a n)
```

There is no "sorry" and no "native_decide". The axiom report for conjecture_false lists only Lean's three standard axioms: propext, Classical.choice, Quot.sound.

How the proof works: put $h_j = B_{2j}(1)/(2j)!$. For $t \ge 1$ the Bernoulli recurrence becomes
$$\sum_{j=0}^{t} \frac{h_j}{(2(t-j)+1)!} = \frac{1}{2\,(2t)!}.$$
Lean's kernel checks a table of $h_0, \dots, h_{794}$ modulo $1709^3$ against this recurrence, then evaluates
$$a(1589) = 1589\# \left( \tfrac12 + \sum_{j=0}^{794} (2j)\# \, (2j)! \, h_j \right) \pmod{1709^3}.$$
