# Routes tried for the every-n version, and why they closed (24 Dec 2026)

The every-n version turned out to be false (n = 294002), so every route below was bound to fail. They are kept so nobody retries them.

1. **One universal point beating (a,a).** I looked for a point of $Q_n$ given by linear formulas in $a$, $x = (\lambda a + \mu)/r$ and $z = (\lambda' a + \mu')/s$, valid for all $n$. That forces $(1 + \delta^2) \mid j$ for some $\delta$, which is Proposition 6. It cannot cover $j = 13$.
2. **The two points from $n = A^2 + B^2$.** These are $x = B$ with $z \equiv Da + \varepsilon C$, and $x = A$ with $z \equiv Ca - \varepsilon D$; here $A, B, C, D$ are the continuants of the half palindrome. They win often, but neither wins in about 9% of cases below $n = 6000$.
3. **Prefix continuants $x = K(q_1, \dots, q_g)$ of the palindromic continued fraction of $n/a$.** They win in 89% of cases below $n = 20000$, but not in all of them.
4. **The box argument.** The idea: some point of $Q_n$ has both coordinates at most $n/(q_1+1)$. It fails at 9 values below 8000, including $n = 58$ and $650$.
5. **A bounded level.** The idea: a winner always exists at level $k \le K$, meaning $xz = kn - 1$. False: levels up to 8 are needed below 30000, and there is no bound.
6. **Descent on the inner palindrome**, mapping $Q_j$ points to $Q_n$ points by conjugating with $M_{q_1}$. The (1,1) entry changes, so no point of $Q_n$ is produced.
7. **Rewriting the condition in other coordinates** (Gaussian integers, binary forms of discriminant $t^2+4$, Farey neighbours, SL2 matrices). Each version led back to $xz \equiv -1$ with a size condition; no new handle.

What settled it: a counting estimate. Points with $x + z < 2a$ correspond to divisors of $kn - 1$ in a window below $a$, for $k < j$. For a fixed $j$, the chance that every such window is empty stays above zero as $n$ grows. So failures should exist at small $j$ and large $n$. A search over $j = 13$ found them at once.
