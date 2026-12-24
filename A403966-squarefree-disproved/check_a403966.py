# Checks that 1709^2 divides a(1589), where a(n) is OEIS A403966.
# Exact rational arithmetic; needs only Python 3.8+ (no packages).
from fractions import Fraction

def is_prime(k):
    return k > 1 and all(k % d for d in range(2, int(k**0.5) + 1))

# Bernoulli numbers from tangent numbers: exact integers, B_1 = +1/2
def bernoulli_plus(N):
    n = N // 2 + 1
    T = [0] * (n + 1)
    T[1] = 1
    for k in range(2, n + 1): T[k] = (k - 1) * T[k - 1]
    for k in range(2, n + 1):
        for j in range(k, n + 1): T[j] = (j - k) * T[j - 1] + (j - k + 2) * T[j]
    B = [Fraction(0)] * (2 * n + 1)
    B[0], B[1] = Fraction(1), Fraction(1, 2)
    for m in range(1, n + 1):
        B[2 * m] = Fraction((-1) ** (m - 1) * 2 * m * T[m], 4 ** m * (4 ** m - 1))
    return B

B = bernoulli_plus(1590)

def a(n):
    prim, total = 1, Fraction(0)          # prim runs through k#
    for k in range(n):
        if is_prime(k): prim *= k
        total += prim * B[k]
    if is_prime(n): prim *= n
    value = prim * total
    assert value.denominator == 1
    return value.numerator

print([a(n) for n in range(13)])          # 0, 1, 3, 11, 11, 49, 49, 493, 493, -977, -977, 26003, 26003
x = a(1589)
print("a(1589) mod 1709^2 =", x % 1709**2)            # 0
print("a(1589) mod 1709^3 =", x % 1709**3)            # 806107956 = 276 * 1709^2
print("a(1590) == a(1589):", a(1590) == x)
