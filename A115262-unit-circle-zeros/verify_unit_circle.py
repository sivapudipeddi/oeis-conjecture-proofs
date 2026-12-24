#!/usr/bin/env python3
"""Verification for the proof of Peter Bala's conjectures in OEIS A115262 (1 and 2) and A003991.
(1) Symbolic: T(n,k) from the definition (correlation sum) equals Bala's closed form;
    S_n(t) := sum_c C^{(2)}_{n-2c}(t) equals (1/2) d/dt [U_{a-1}(t) U_{b-1}(t)], a=floor((n+3)/2), b=ceil((n+3)/2);
    R_n(z^2) = z^n * S_n((z+1/z)/2).
(2) Numeric: all zeros of row polynomials and of their coefficient-inverted versions have |z| = 1 (mpmath, 60 digits)."""
import sympy as sp, mpmath as mp
t, z, y = sp.symbols('t z y')
def T115(n, k):  # definition: correlation triangle, T(n,k) = U(k, n-k), U(i,j) = sum_{m<=min(i,j)} (i-m+1)(j-m+1)
    i, j = k, n - k
    return sum((i - m + 1) * (j - m + 1) for m in range(min(i, j) + 1))
def T3991(n, k):  # A003991 triangle row n (n>=1), k = 1..n : (n-k+1)*k
    return (n - k + 1) * k
NSYM = 40
for n in range(0, NSYM + 1):
    for k in range(0, n + 1):
        kk = min(k, n - k)
        assert T115(n, k) == (3*n + 3 - 4*kk) * (kk + 1) * (kk + 2) // 6 and (3*n+3-4*kk)*(kk+1)*(kk+2) % 6 == 0
    R = sum(T115(n, k) * y**k for k in range(n + 1))
    S = sum(sp.gegenbauer(n - 2*c, 2, t) for c in range(n // 2 + 1))
    a, b = (n + 3) // 2, (n + 4) // 2
    assert sp.expand(S - sp.Rational(1, 2) * sp.diff(sp.chebyshevu(a - 1, t) * sp.chebyshevu(b - 1, t), t)) == 0, n
    assert sp.expand(R.subs(y, z**2) - sp.expand(z**n * S.subs(t, (z + 1/z) / 2))) == 0, n
    # generating-function check of S_n
    x = sp.symbols('x')
    ser = sp.series(1 / ((1 - x**2) * (1 - 2*x*t + x**2)**2), x, 0, n + 1).removeO()
    assert sp.expand(ser.coeff(x, n) - S) == 0, n
print(f"symbolic identities verified for n = 0..{NSYM}")
mp.mp.dps = 60
def maxdev(coeffs):  # coeffs low->high; return max | |root| - 1 |
    roots = mp.polyroots(list(reversed(coeffs)), maxsteps=400, extraprec=400)
    return max(abs(abs(r) - 1) for r in roots) if roots else mp.mpf(0)
worst = mp.mpf(0); NNUM = 80
for n in range(1, NNUM + 1):
    c = [mp.mpf(T115(n, k)) for k in range(n + 1)]
    worst = max(worst, maxdev(c), maxdev([1 / v for v in c]))
    if n >= 2:
        d = [mp.mpf(T3991(n, k)) for k in range(1, n + 1)]   # R(n,x)/x
        worst = max(worst, maxdev(d), maxdev([1 / v for v in d]))
print(f"numeric: n = 1..{NNUM}, max deviation of |zero| from 1 over all four families = {mp.nstr(worst, 5)}")
