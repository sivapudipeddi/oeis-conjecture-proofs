# Vertices of the modular-inversion hull mod 4 (OEIS A403031, A403033)

24 Dec 2026. Not peer reviewed.

## Summary

Let $n \ge 3$, let $P_n = \{(x,y) \in \mathbb{Z}^2 : 1 \le x,y \le n-1,\ xy \equiv 1 \pmod n\}$, let $C_n$ be its convex hull, and let $v(n)$ be the number of corners of $C_n$ (OEIS A403031). $\tau$ counts divisors.

**Conjecture (Khan, Shparlinski and Yankov 2008, Conjecture 5.4 in the journal version, Conjecture 18 on arXiv 0711.4100; quoted in A403031 and A403033).** For almost all $n$, $v(n) \equiv 2(\tau(n-1)-1) \pmod 4$.

What this file proves:

| Statement | Status |
|---|---|
| Theorem 1: an exact rule for when the congruence holds | proved (paper) |
| Theorem 2: the congruence holds at every $n = m^2+1$ | proved (paper) |
| Theorem 3: the published conjecture (almost all $n$) | **proved** (paper) |
| Theorem 4: the congruence holds for **every** $n$ | **false**: it fails at $n = 294002$, the smallest failure |
| Propositions 5 and 6: two families of $n$ where it always holds | proved (paper) |

The counterexample was found by computer and then checked by computing the hull itself, with two independent programs. All $n \le 294002$ were checked directly (see "Computations"). Lean proofs are in `../lean/`.

## Credits: what was already known, and what is ours

- **Khan–Shparlinski–Yankov 2008, Proposition 1 (known):** $P_n$ is symmetric about $y = x$ and about $x + y = n$. They also gave the heuristic that the congruence fails only if a corner lies on $x+y=n$, which "typically" happens only for $n = m^2+1$, and said they could not make this rigorous.
- **Ford–Khan–Shparlinski 2010 (known, stated without detailed proof):** $v(n) = 4s+2$ or $4s$ according as the last corner $(a_s,b_s)$ does or does not avoid $x+y=n$.
- **Ours:** the full proof of Lemma 2 (corner counting mod 4), Lemma 3 (a corner on $x+y=n$ exists exactly when the smallest $x+z$ below is reached at one point), Theorems 1, 2 and 3, Propositions 5 and 6, the counterexamples, and the observation that the published "almost all" statement follows in a few lines.
- **Classical (not ours):** the integers $n$ for which $-1$ is a square mod $n$ have density 0 (Landau 1908 gives the size $cX/\sqrt{\log X}$; the elementary argument below uses only Dirichlet's theorem).

## 1. Corners come in fours, except on the two symmetry lines

Let $\sigma(x,y) = (y,x)$ and $\rho(x,y) = (n-y,\,n-x)$. Both map $P_n$ to itself: $yx = xy$ and $(n-y)(n-x) \equiv xy$. So they map $C_n$ to itself and send corners to corners. $\sigma$ fixes exactly the line $L_1: y = x$; $\rho$ fixes exactly the line $L_2: x+y=n$; $\sigma\rho(x,y) = (n-x,\,n-y)$ fixes only the point $(n/2,n/2)$.

**Lemma 2.** For $n \ge 3$:
1. The corners on $L_1$ are exactly $(1,1)$ and $(n-1,n-1)$.
2. The number of corners on $L_2$ is $0$ or $2$.
3. Every other corner lies in an orbit of exactly 4 corners under $\{1,\sigma,\rho,\sigma\rho\}$.

So $v(n) = 2 + 2\varepsilon(n) + 4s$ with $\varepsilon(n) = 1$ if $C_n$ has a corner on $L_2$ and $0$ if not. Hence $v(n) \equiv 2 + 2\varepsilon(n) \pmod 4$.

*Proof.*
1. Every point of $P_n$ has $x+y \ge 2$, with equality only at $(1,1) \in P_n$. So $(1,1)$ is the unique point of $C_n$ minimising $x+y$, hence a corner. In the same way $(n-1,n-1) \in P_n$ (since $(-1)^2 = 1$) uniquely maximises $x+y$. Any other point of $C_n$ on $L_1$ lies strictly between these two points of $C_n$, so it is not a corner.
2. Any corner on $L_2$ is an endpoint of the segment $C_n \cap L_2$, since an inner point of that segment is between two points of $C_n$. $\sigma$ maps $L_2$ to itself, reversing it, so it swaps the two endpoints; hence, if they are distinct, they are both corners or neither is. If they coincide (this happens, for example, at $n=3$), the single point is fixed by $\sigma$, so it is $(n/2,n/2) \in L_1$, which is not a corner by part 1, and the count is $0$.
3. A corner $p$ off $L_1 \cup L_2$ is not fixed by $\sigma$ or $\rho$, and not by $\sigma\rho$ (whose only fixed point lies on $L_1$). So its orbit has 4 elements, all corners. ∎

## 2. When is there a corner on $x+y=n$?

Put $z = n - y$. Then $xy \equiv 1$ becomes $xz \equiv -1$, and $y - x = n - (x+z)$. Let
$$Q_n = \{(x,z) : 1 \le x,z \le n-1,\ xz \equiv -1 \pmod n\}, \qquad m(n) = \min_{Q_n}(x+z).$$

**Lemma 3.** $C_n$ has a corner on $L_2$ if and only if $m(n)$ is reached at exactly one point of $Q_n$. That point then has the form $(a,a)$ with $a^2 \equiv -1 \pmod n$ and $1 \le a < n/2$; the corner is $(a,\,n-a)$.

*Proof.* Let $w(x,y) = y - x$ and $M = \max_{C_n} w = \max_{P_n} w = n - m(n)$. $\rho$ keeps $w$: $w(n-y,\,n-x) = y - x$.
- For $p \in C_n$, the midpoint of $p$ and $\rho(p)$ lies in $C_n \cap L_2$ and has the same $w$. So on the segment $C_n \cap L_2$, $w$ runs over $[-M, M]$.
- Let $F = \{p \in C_n : w(p) = M\}$, a face of $C_n$: a single corner or an edge. $\rho(F) = F$.
- If $M$ is reached at one point $p$ of $P_n$, then $F = \{p\}$, so $\rho(p) = p$, so $p \in L_2$, and $p$ is a corner.
- Conversely, let $c$ be a corner on $L_2$. By the proof of Lemma 2 it is an endpoint of $C_n \cap L_2$, so $w(c) = \pm M$; after applying $\sigma$ (which changes $w$ to $-w$) we may take $w(c) = M$, so $c \in F$. If $F$ were an edge, $\rho$ would swap its ends and its only point on $L_2$ would be its midpoint, which is not a corner. So $F = \{c\}$: $M$ is reached only at $c$.
- A point $(a, n-a)$ is in $P_n$ exactly when $a(n-a) \equiv 1$, i.e. $a^2 \equiv -1$; $w > 0$ there means $a < n/2$. ∎

## 3. The exact rule

$\tau(n-1)$ is odd exactly when $n-1$ is a perfect square. So $2(\tau(n-1)-1) \equiv 0 \pmod 4$ if $n-1$ is a square and $\equiv 2$ if not. With Lemma 2 this gives:

**Theorem 1.** For $n \ge 3$: $v(n) \equiv 2(\tau(n-1)-1) \pmod 4$ if and only if
$$\big(m(n) \text{ is reached at exactly one point of } Q_n\big) \iff \big(n-1 \text{ is a perfect square}\big).$$

**Theorem 2.** If $n = k^2 + 1$ with $k \ge 2$, then $(k,k)$ is the only point of $Q_n$ with $x+z = m(n)$. So the congruence holds for every $n = k^2+1$.

*Proof.* $(k,k) \in Q_n$ since $k^2 = n - 1 \equiv -1$. For any $(x,z) \in Q_n$, $xz$ is positive and $\equiv -1$, so $xz \ge n-1 = k^2$. Then $x + z \ge 2\sqrt{xz} \ge 2k$, with equality only if $x = z$ and $xz = k^2$, i.e. $x = z = k$. ∎

## 4. The published conjecture: almost all $n$

**Theorem 3 (KSY Conjecture 5.4).** $v(n) \equiv 2(\tau(n-1)-1) \pmod 4$ for all $n$ outside a set of density 0.

*Proof.*
1. Let $E = \{n : -1 \text{ is a square mod } n\}$. If $n \notin E$, Lemma 3 gives no corner on $L_2$ (the corner would need $a^2 \equiv -1$). Also $n - 1$ is not a square, since $k^2 = n-1$ would make $-1 \equiv k^2$. By Theorem 1 the congruence holds.
2. $E$ has density 0. If $n \in E$, no prime $p \equiv 3 \pmod 4$ divides $n$. For any finite set $S$ of such primes, the integers divisible by none of them have density $\prod_{p \in S}(1 - 1/p)$. Since $\sum_{p \equiv 3 \ (4)} 1/p = \infty$ (Dirichlet), this product can be made as small as we like. So the upper density of $E$ is 0. (Landau: $\#\{n \le X : n \in E\} \sim cX/\sqrt{\log X}$.) ∎

The "for almost all" cannot be dropped, as the next section shows.

## 5. The every-$n$ version is false

**Theorem 4.** At $n = 294002 = 2 \cdot 29 \cdot 37 \cdot 137$:
- $n - 1 = 294001$ is prime, so $\tau(n-1) = 2$ and $2(\tau(n-1)-1) = 2$;
- $v(n) = 20$, so $v(n) - 2(\tau(n-1)-1) = 18 \not\equiv 0 \pmod 4$.

So the congruence fails at $n = 294002$, and A403033 has $a(294002) = 18$.

Why: $a = 1955$ has $a^2 + 1 = 3822026 = 13n$, and $(1955,1955)$ is the only point of $Q_n$ with $x + z = m(n) = 3910$; the next smallest sum over $Q_n$ is $4090$. By Lemma 3 the hull has the corners $(1955, 292047)$ and $(292047, 1955)$ on $x + y = n$.

The 20 corners, counter-clockwise: $(1,1)$, $(98001,3)$, $(248771,13)$, $(278925,39)$, $(290095,301)$, $(292047,1955)$, $(293701,3907)$, $(293963,15077)$, $(293989,45231)$, $(293999,196001)$, $(294001,294001)$ and their mirror images in $y = x$.

**Smallest:** $294002$ is the smallest $n \ge 3$ where the congruence fails. Every $n \le 20000$ was checked by computing $C_n$. For $20001 \le n \le 294002$, every $n$ with $-1$ a square mod $n$ was checked the same way; for the other $n$ the congruence holds by step 1 of Theorem 3.

**More failures:** up to $n = 3{,}000{,}000$ the congruence fails at exactly four $n$: $294002$, $1284890$, $1973402$, $2014130$ (the last three also confirmed by computing the hull: excesses $30$, $22$, $22$). In all four, $n \equiv 2 \pmod 4$ and the diagonal point $(a,a)$ has $a^2+1 = 13n$.

## 6. Two families where the congruence always holds

By Theorem 1 the congruence can fail only when $n - 1$ is not a square and some $(a,a)$ with $a^2 \equiv -1$, $a < n/2$, $a^2 + 1 = jn$, $j \ge 2$, is the only point of $Q_n$ with the smallest sum. Two ways to rule this out:

**Proposition 5.** If $n$ is odd and $a$ is odd, $(a,a)$ is not the unique minimiser.
*Proof.* $a^2 + 1 \equiv 2 \pmod 4$ and $n$ is odd, so $j$ is even. Take $x = (a+1)/2$, $z = a - 1$. Then $xz = (a^2-1)/2 = (j/2)n - 1 \equiv -1$, and $x + z = (3a-1)/2 < 2a$. ∎

**Proposition 6.** Suppose $\delta \ne 0$, $-a < \delta < a$, $\gcd(1+\delta^2, n) = 1$ and $(1+\delta^2) \mid (a - \delta)$ (in Gaussian integers: $\delta + i$ divides $a + i$). Then $\big((a-\delta)/(1+\delta^2),\ a+\delta\big) \in Q_n$ has a smaller sum than $(a,a)$.
*Proof.* $a \equiv \delta \pmod{1+\delta^2}$, so $(1+\delta^2) \mid a^2+1 = jn$, hence $(1+\delta^2) \mid j$. With $x = (a-\delta)/(1+\delta^2)$ and $z = a + \delta$:
$$xz = \frac{a^2 - \delta^2}{1+\delta^2} = \frac{jn - (1+\delta^2)}{1+\delta^2} = \frac{j}{1+\delta^2}\,n - 1 \equiv -1.$$
Since $a - \delta > 0$ and $1 + \delta^2 \ge 2$, $x < a - \delta$, so $x + z < 2a$. ∎

Proposition 5 is the case $\delta = \pm 1$. Proposition 6 covers, for example, every $j$ divisible by 5 when $5 \nmid n$ (take $\delta = \pm 2$). It does not cover $j = 13$, $29$ and other $j$ with no factor of the form $\delta^2+1$ coprime to $n$. All failures found so far have $j = 13$.

## 7. Computations

Only the Python programs are included here; the C programs (`*.c`) used for the large searches are not.
- `hull_mod4.c`: hull of $P_n$ for every $n \le 20000$. The congruence holds for all of them, and the corner on $x+y=n$ occurs exactly at $n = k^2+1$.
- `hull_range.c`: hull for every $n$ in a range with $-1$ a square mod $n$. Run on $[20001, 294002]$: only failure $294002$.
- `one.c` and `verify_hull.py` (independent, pure Python): hull for one $n$. Both give $v(294002) = 20$.
- `allsearch.c`: uses Theorem 1 (Lemma 3) to list failures up to $N$ by looking for points of $Q_n$ with $xz = kn - 1$, $k < j$. Up to $3 \cdot 10^6$: the four values above.
- `search.c`: the same, for one value of $j$. With $a \le 200000$: $j = 13$ gives 139 failures among 30758 candidates, all with $n$ even. $j = 29, 37, 41, 53, 61, 65, 73, 85, 89, 97, 101, 109, 113$ give none.

## 8. Open questions

1. Are there infinitely many failures? A rough heuristic says yes (at least for $j = 13$), and the $j=13$ data agree, but there is no proof.
2. Are there failures with $n$ odd? None up to $3 \cdot 10^6$.
3. Must $j = 13$? All failures found have $j = 13$.

## 9. Lean

`../lean/Hull.lean` (Lean 4.33.0, Mathlib v4.33.0) has no `sorry` and no `native_decide`.
- Definitions: `P n` is the point set above, in $\mathbb{R}^2$; `C n = convexHull ℝ (P n)`; `V n = (C n).extremePoints ℝ`; `v n = (V n).ncard`; `numDiv m = m.divisors.card`.
- `counterexample : ¬ (v 294002 ≡ 2 * (numDiv (294002 - 1) - 1) [MOD 4])`.
- `lemma2`, `lemma3`, `theorem1`, `theorem2`, `theorem3_step1`: Lemmas 2 and 3, Theorems 1 and 2, and step 1 of Theorem 3.

`../lean/Density.lean` adds step 2 (density 0) and states the full Theorem 3 as `khan_shparlinski_yankov`.

Not formalised: Propositions 5 and 6, that 294002 is the smallest failure, and $v(294002) = 20$ exactly in the Mathlib file.

Older files: `../lean/HullArith.lean` (arithmetic facts, no Mathlib) and `../lean/Counterexample294002.lean` (the 20-corner certificate, by `native_decide`).
