# Independent re-check of A403966 with sympy's Bernoulli numbers (B_1 = +1/2 convention checked below)
import sympy as sp, time
from fractions import Fraction
from sympy import bernoulli, primerange, isprime
t0=time.time()
B=[Fraction(int(sp.numer(bernoulli(k))), int(sp.denom(bernoulli(k)))) for k in range(1591)]
assert B[1]==Fraction(1,2), B[1]
prim=[1]*1592
r=1
for k in range(1,1592):
    if isprime(k): r*=k
    prim[k]=r
prim[0]=1
a=[]; S=Fraction(0)
for n in range(0,1591):
    # a(n) = n# * sum_{k<n} k# B_k(1)
    val=prim[n]*S
    assert val.denominator==1
    a.append(val.numerator)
    S+=prim[n]*B[n]
oeis=[0, 1, 3, 11, 11, 49, 49, 493, 493, -977, -977, 26003, 26003, -17220271, -17220271, 1034880779, 1034880779,
    -91134155267, -91134155267, 270474111126277, 270474111126277, -49511643756225593, -49511643756225593,
    12260563728762927911, 12260563728762927911, -4296875745911250153319]
assert a[:26]==oeis
p=1709; assert isprime(p)
print("a(1589) mod p^2 =",a[1589]%p**2," mod p^3 =",a[1589]%p**3," == 276*p^2:",a[1589]%p**3==276*p*p)
print("a(1590)==a(1589):",a[1590]==a[1589], " approx digits of a(1589):",abs(a[1589]).bit_length()*0.30103)
# scan n=7..1590 for p^2 | a(n), p < 10^5
hits=[]
P=list(primerange(2,10**5))
for n in range(7,1591):
    x=abs(a[n])
    for q in P:
        if x%(q*q)==0: hits.append((n,q))
print("squares p^2 | a(n), 7<=n<=1590, p<10^5:",hits)
print("time %.1fs"%(time.time()-t0))
