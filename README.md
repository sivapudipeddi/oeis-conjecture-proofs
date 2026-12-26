# Results on OEIS conjectures, and one graph theory paper

**Start here:** [`Three-OEIS-conjectures.pdf`](Three-OEIS-conjectures.pdf) is a 14-page booklet with a cover page and one self-contained note per OEIS entry.

| Folder | Statement | Proof |
|---|---|---|
| [A403966](A403966-squarefree-disproved) | "a(n) is squarefree for n >= 7" is false: 1709^2 divides a(1589) | Lean: `lean/A403966.lean` |
| [A403031](A403031-hull-mod-4) | Khan-Shparlinski-Yankov (2008): the congruence for v(n) mod 4 holds for almost all n | Lean: `lean/Hull.lean` and `lean/Density.lean` |
| [A403031](A403031-hull-mod-4) | The same congruence for every n is false; it fails first at n = 294002 | Lean: `lean/Hull.lean` |
| [A115262](A115262-unit-circle-zeros) | Bala's conjecture 1: the zeros of the row polynomials lie on the unit circle | Lean: `lean/A115262.lean` |
| [Rainbow domination](sharp-rainbow-domination) | Best possible bounds in graphs with even degrees. The conjecture behind it was first refuted by A. Bathula | Paper: `paper.pdf`; Lean: three files |

Each folder has a PDF of the proof and independent check programs. The work was done with AI (Claude; also ChatGPT/Codex for the graph theory paper) and is not peer reviewed.

No earlier solution of the OEIS statements was found as of 26 Dec 2026 (OEIS entries, GitHub, the Left to Solve repository, Google DeepMind's formal-conjectures, the cited papers, the web). Pending OEIS edits, the SeqFan archive and MathOverflow could not be searched.

Credit: the Chebyshev-product structure behind A115262 appeared earlier, for A202674, in a note by devvv1337 (12 Dec 2026):
https://github.com/devvv1337/mathematical-results/blob/main/oeis/A202674/proof.pdf

## Lean theorems

| Entry | Theorem |
|---|---|
| A403966 | `A403966.conjecture_false : ¬ ∀ n : ℕ, 7 ≤ n → Squarefree (a n)` |
| A403031 | `HullDensity.khan_shparlinski_yankov` (the exceptions have density 0) |
| A403031 | `Hull.counterexample : ¬ (v 294002 ≡ 2 * (numDiv (294002 - 1) - 1) [MOD 4])` |
| A115262 | `A115262.bala_conjecture_1 (n : ℕ) (y : ℂ) : (R n).eval y = 0 → ‖y‖ = 1` |

## Build

Lean 4.33.0 and Mathlib v4.33.0:

    lake exe cache get
    lake build

The graph theory Lean files are separate from this build; their folder says how to run them.

Status (26 Dec 2026, Linux, Mathlib built from source): the full project builds without errors (see `build.log`), and Lean's independent checker `leanchecker` replays `A403966`, `Check`, `Hull`, `Density` and `A115262` without error. The main theorems use only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` and no `native_decide`. `lean/Counterexample294002.lean` is an older certificate that uses `native_decide`; `lean/Hull.lean` proves the same counterexample without it.

## Other files

- `tex/`: LaTeX source of the PDFs, and the script that draws the figures.
- The `logs` folders hold earlier single-file checks.
