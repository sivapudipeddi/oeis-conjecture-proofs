# OEIS A115262, conjecture 1: zeros on the unit circle

Peter Bala (6 Dec 2026) conjectured that all zeros of the row polynomials of [A115262](https://oeis.org/A115262) lie on the unit circle. `proof.md` proves it on paper. There is no Lean version yet.

**Credit.** The method is not new: devvv1337 used it for the sister entry A202674 on 12 Dec 2026 ([note](https://github.com/devvv1337/mathematical-results/blob/main/oeis/A202674/proof.pdf)). Bala's conjecture 2 follows from a 1995 theorem of W. Chen, and his A003991 conjecture was already proved (Choo 2011; benjanx-coder, 21 Dec 2026).

| File | Contents |
|---|---|
| `A115262-proof.pdf` | the proof as a PDF |
| `proof.md` | statement and proof |
| `verify_unit_circle.py` | computer check of small cases; needs `sympy` and `mpmath`, about 20 minutes |
