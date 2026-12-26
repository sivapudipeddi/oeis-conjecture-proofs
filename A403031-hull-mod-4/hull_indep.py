# Independent check of v(n) for the A403031 counterexamples: gift wrapping (Jarvis march) with exact integers,
# counting only true corners (collinear points skipped), and tau(n-1) via sympy.
import sys
from math import gcd
from sympy import divisor_count, isprime, factorint
def corners_jarvis(n):
    pts=[(x,pow(x,-1,n)) for x in range(1,n) if gcd(x,n)==1]
    start=min(pts)  # leftmost-lowest
    hull=[start]; cur=start
    while True:
        cand=None
        for p in pts:
            if p==cur: continue
            if cand is None: cand=p; continue
            cr=(cand[0]-cur[0])*(p[1]-cur[1])-(cand[1]-cur[1])*(p[0]-cur[0])
            # choose the most clockwise point; on ties (collinear) take the farthest -> skips middle points
            if cr<0 or (cr==0 and (p[0]-cur[0])**2+(p[1]-cur[1])**2>(cand[0]-cur[0])**2+(cand[1]-cur[1])**2):
                cand=p
        if cand==start: break
        hull.append(cand); cur=cand
        if len(hull)>10000: raise RuntimeError
    return hull
for n in map(int,sys.argv[1:]):
    h=corners_jarvis(n); t=int(divisor_count(n-1))
    print(f"n={n}={factorint(n)}  v(n)={len(h)}  tau(n-1)={t}  n-1 prime: {isprime(n-1)}  excess={len(h)-2*(t-1)}  excess mod 4={(len(h)-2*(t-1))%4}")
