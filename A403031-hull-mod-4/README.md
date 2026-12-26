# OEIS A403031 / A403033: hull vertices mod 4, results (24 Dec 2026)

**Short version:** the published 2008 conjecture (true for almost all n) is proved. The stronger version for every n is false; the first failure is n = 294002.

## Results

- **Proved, on paper:** for almost all $n$, $v(n) \equiv 2(\tau(n-1)-1) \pmod 4$ (Khan–Shparlinski–Yankov 2008, Conjecture 5.4; quoted in A403031 and A403033). The proof takes a few lines once the symmetry lemma is written out: proof.md, Theorem 3.
- **Exact rule, proved:** the congruence fails at $n$ exactly when $n-1$ is not a square and the smallest value of $x+z$ with $xz \equiv -1 \pmod n$ is reached at one point only. See proof.md, Theorem 1.
- **Proved:** the congruence holds at every $n = k^2+1$ (Theorem 2), and in two more families of $n$ (Propositions 5 and 6).
- **Disproved:** "for every $n$". At $n = 294002$, $n - 1$ is prime and the hull has 20 corners, so the excess is $18 \not\equiv 0 \pmod 4$. This is the smallest failure: up to it, the hull was computed for every $n \le 20000$ and for every larger $n$ with $-1$ a square mod $n$ (the others cannot fail). Up to $3 \cdot 10^6$ the failures are 294002, 1284890, 1973402 and 2014130.
- **Lean:** `../lean/Hull.lean` proves the counterexample, Lemmas 2 and 3, Theorems 1 and 2 and step 1 of Theorem 3. `../lean/Density.lean` adds the density step. Neither uses `sorry` or `native_decide`.
- **Not in Lean:** Propositions 5 and 6, and that 294002 is the smallest failure. That last fact was re-checked on 26 Dec 2026 by `first_failure.c`, which applies the exact rule of Theorem 1 (proved in Lean) to every n <= 3,000,000 and finds exactly the four failures above.

## Credits

- Khan–Shparlinski–Yankov 2008: the symmetries (their Proposition 1).
- Ford–Khan–Shparlinski 2010: stated "4s or 4s+2", without detailed proof.
- Classical (Landau): the n for which -1 is a square mod n have density 0.
- The rest was worked out here.

## Files

| File | Contents |
|---|---|
| `A403031-proof.pdf` | the proof as a PDF |
| `proof.md` | statements and proofs |
| `dead-ends.md` | routes tried for the every-n version, and why they closed |
| `hull_check.py` | recomputes the four failures; plain Python |
| `verify_hull.py` | second program; run it as `python verify_hull.py 294002` |
| `hull_indep.py` | third program (gift wrapping, written separately); `python hull_indep.py 294002` |
| `first_failure.c` | lists every failure in a range: `gcc -O2 first_failure.c -lm && ./a.out 3 300000` |
| `logs/` | output of the original Lean runs |
