# Results on three OEIS conjectures

| Folder | Statement | Proof |
|---|---|---|
| [A403966](A403966-squarefree-disproved) | "a(n) is squarefree for n >= 7" is false: 1709^2 divides a(1589) | Lean: `lean/A403966.lean` |
| [A403031](A403031-hull-mod-4) | Khan-Shparlinski-Yankov (2008): the congruence for v(n) mod 4 holds for almost all n | Paper: `A403031-hull-mod-4/proof.md`; Lean: `lean/Hull.lean` and `lean/Density.lean` |
| [A403031](A403031-hull-mod-4) | The same congruence for every n is false; it fails at n = 294002 | Lean: `lean/Hull.lean` |
| [A115262](A115262-unit-circle-zeros) | Bala's conjecture 1: the zeros of the row polynomials lie on the unit circle | Paper only: `A115262-unit-circle-zeros/proof.md` |

No earlier solution of these statements was found as of 24 Dec 2026. MathOverflow, Math StackExchange, Google Scholar and pending OEIS edits could not be searched.

Credit: the method used for A115262 appeared earlier, for A202674, in a note by devvv1337 (12 Dec 2026):
https://github.com/devvv1337/mathematical-results/blob/main/oeis/A202674/proof.pdf

## Build

Lean 4.33.0 and Mathlib v4.33.0:

    lake exe cache get
    lake build

Status: the full project builds without errors (24 Dec 2026, see `build.log`). The main theorems use only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`. The `logs` folders hold earlier single-file checks. `lean/Counterexample294002.lean` uses `native_decide`; `lean/Hull.lean` proves the counterexample without it.

The C programs used for the large searches are not included.
