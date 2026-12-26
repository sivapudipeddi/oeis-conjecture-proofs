from mpmath import mp, polyroots, mpf
mp.dps = 60
T = lambda n, k: sum((k-m+1)*(n-k-m+1) for m in range(min(k, n-k)+1))
worst = mpf(0); wn=None
for n in range(1, 81):
    zs = polyroots([T(n, k) for k in range(n, -1, -1)], maxsteps=400, extraprec=200)
    d = max(abs(abs(z) - 1) for z in zs)
    if d > worst: worst, wn = d, n
print("n=1..80: max | |y|-1 | =", mp.nstr(worst, 5), "at n =", wn)
