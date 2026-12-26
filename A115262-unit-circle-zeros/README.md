# OEIS A115262, conjecture 1: zeros on the unit circle

Peter Bala (6 Dec 2026) conjectured that all zeros of the row polynomials of [A115262](https://oeis.org/A115262) lie on the unit circle. This is proved, and the proof is checked in Lean: `../lean/A115262.lean`, theorem `A115262.bala_conjecture_1`.

**How the Lean proof works.** With $P_n = (1 + y + \dots + y^{a-1})(1 + y + \dots + y^{b-1})$, $a = \lfloor (n+3)/2 \rfloor$, $b = \lfloor (n+4)/2 \rfloor$, it proves the identity
$$(y-1)\,R_n(y) = 2y\,P_n'(y) - (n+1)\,P_n(y).$$
All zeros of $P_n$ are roots of unity. If $2yP'(y) - NP(y) = 0$, then $\sum_j (y + w_j)/(y - w_j) = 0$ over the zeros $w_j$ of $P$, and each term has real part $(|y|^2 - 1)/|y - w_j|^2$, so $|y| = 1$. The PDF explains this step by step.

**Credit.** The Chebyshev-product structure is not new: devvv1337 used it for the sister entry A202674 on 12 Dec 2026 ([note](https://github.com/devvv1337/mathematical-results/blob/main/oeis/A202674/proof.pdf)). `proof.md` keeps the earlier write-up in that form, with a Rolle argument. Bala's conjecture 2 follows from a 1995 theorem of W. Chen, and his A003991 conjecture was already proved (Choo 2011; benjanx-coder, 21 Dec 2026).

| File | Contents |
|---|---|
| `A115262-proof.pdf` | the proof as a PDF (updated 26 Dec 2026, with the Lean proof) |
| `proof.md` | the earlier paper proof (Chebyshev polynomials and Rolle's theorem), and conjectures 2 and 3 |
| `../lean/A115262.lean` | the Lean 4 proof of conjecture 1 |
| `verify_unit_circle.py` | computer check of small cases; needs `sympy` and `mpmath`, about 20 minutes |
| `zeros_check.py` | all zeros of $R_1, \dots, R_{80}$ at 60 digits; needs `mpmath`, about 90 seconds |
