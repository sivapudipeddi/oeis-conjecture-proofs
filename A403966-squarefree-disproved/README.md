# Counterexample to the squarefree conjecture in OEIS A403966

[OEIS A403966](https://oeis.org/A403966) (Peter Luschny, 20 Dec 2026) is

$$a(n) = n\# \sum_{k=0}^{n-1} k\#\, B_k(1),$$

where $k\#$ is the primorial and $B_k(x)$ is the $k$-th Bernoulli polynomial. The entry conjectures that $a(n)$ is squarefree for $n \ge 7$.

**This is false:** $1709^2 \mid a(1589)$, and $1709^3 \nmid a(1589)$. Also $a(1590) = a(1589)$.

## Files

| File | What it is |
|---|---|
| `A403966-proof.pdf` | the proof as a PDF |
| `proof.md` | The claim, why it is true, and how to check it |
| `check_a403966.py` | Independent check in plain Python, exact fractions |
| `a403966_indep.py` | Second check using SymPy's Bernoulli numbers; also scans every n <= 1590 for p^2 with p < 10^5 |
| `../lean/A403966.lean` | The Lean 4 proof |
| `../lean/Check.lean` | Prints the final statements, the definitions and the axioms used |
| `logs/` | Output of the original two Lean runs |

## What the Lean file proves

- `a` is the OEIS formula, written with Mathlib's `primorial` and `Polynomial.bernoulli`.
- `a_cast`: the formula gives an integer for every `n` (uses Mathlib's von Staudt–Clausen theorem).
- `oeis_data`: `a 0, …, a 25` are the 26 terms in the OEIS entry.
- `a_1589_mod`: $a(1589) \equiv 276 \cdot 1709^2 \pmod{1709^3}$.
- `sq_dvd_a_1589`, `cube_not_dvd_a_1589`: exactly $1709^2$ divides $a(1589)$.
- `conjecture_false`: `¬ ∀ n : ℕ, 7 ≤ n → Squarefree (a n)`.
- `a_even`, `sq_dvd_a_1590`: $a(2j) = a(2j-1)$ for $j \ge 2$, so $n = 1590$ fails too.

The large calculation is done by Lean's kernel (`decide +kernel`). There is no `sorry` and no `native_decide`.

## How the proof works

1. Only even indices matter, because $B_k(1) = 0$ for odd $k > 1$. Put $h_j = B_{2j}(1)/(2j)!$.
2. For $t \ge 1$: $\sum_{j=0}^{t} \dfrac{h_j}{(2(t-j)+1)!} = \dfrac{1}{2\,(2t)!}$. This determines every $h_j$ in turn.
3. All denominators up to $j = 794$ are coprime to $1709$, so the recurrence can be run modulo $1709^3$. The Lean file holds the 795 residues, and the kernel checks each one against the recurrence.
4. The sum $\sum_j (2j)\#\,(2j)!\,h_j + \tfrac12$ and the primorial $1589\#$ are then evaluated modulo $1709^3$. The product is $276 \cdot 1709^2$.

## Build

Lean 4.33.0 and Mathlib v4.33.0 (commit `db584cd6d46c92f209a44c0f1c829460d327499d`).
See the main README for the build commands.

Checked on 24 Dec 2026, with the needed Mathlib modules built from source at that tag:

- Compile: exit 0, no errors, no warnings, about 25 seconds and 5.3 GB of memory at peak.
- `leanchecker A403966` (Lean's separate replay of every declaration): exit 0.
- Axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## Limits

- A separate search (every n from 7 to 1590, primes up to $10^7$) found no other square factor. It is ordinary computation, not part of the Lean proof, and its program is not included here. It doesn't exclude a smaller counterexample with a prime above $10^7$.
- Earlier-work search, 24 Dec 2026: no earlier report found. OEIS pending edits, MathOverflow, Math StackExchange, SeqFan's archive, X and Google Scholar could not be searched.
