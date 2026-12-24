# Recomputes the counterexample n = 294002 to the every-n form of the
# congruence v(n) = 2(tau(n-1) - 1) (mod 4).  Python 3.8+, no packages.
from math import gcd

def corners(n):
    # all (x, y) with 1 <= x, y <= n-1 and x*y = 1 (mod n); x runs upward
    pts = [(x, pow(x, -1, n)) for x in range(1, n) if gcd(x, n) == 1]
    def cross(o, a, b):
        return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])
    lower, upper = [], []          # Andrew's monotone chain; drops collinear points
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0: lower.pop()
        lower.append(p)
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0: upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]  # counter-clockwise, starting at (1, 1)

def tau(m):
    return sum(1 for d in range(1, m + 1) if m % d == 0)

n = 294002
c = corners(n)
print("v(n) =", len(c))                                   # 20
print("tau(n-1) =", tau(n - 1))                           # 2  (294001 is prime)
print("v(n) - 2(tau(n-1)-1) =", len(c) - 2 * (tau(n - 1) - 1))   # 18, not 0 mod 4
print("corners:", c)
print("corners on x+y=n:", [p for p in c if p[0] + p[1] == n])   # (292047,1955), (1955,292047)
print("1955^2 + 1 == 13n:", 1955**2 + 1 == 13 * n)               # True

for m in (1284890, 1973402, 2014130):                     # the other failures below 3 million
    v, t = len(corners(m)), tau(m - 1)
    print(m, "v =", v, " tau(m-1) =", t, " excess =", v - 2 * (t - 1))
