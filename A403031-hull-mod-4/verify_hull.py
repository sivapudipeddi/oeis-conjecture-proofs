# Independent check (pure Python, exact integers) of v(n) and tau(n-1) for given n.
import sys, math
def hull_vertices(pts):
    pts=sorted(pts)
    def cross(o,a,b): return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    lower=[];upper=[]
    for p in pts:
        while len(lower)>=2 and cross(lower[-2],lower[-1],p)<=0: lower.pop()
        lower.append(p)
    for p in reversed(pts):
        while len(upper)>=2 and cross(upper[-2],upper[-1],p)<=0: upper.pop()
        upper.append(p)
    return lower[:-1]+upper[:-1]
for n in map(int,sys.argv[1:]):
    pts=[(x,pow(x,-1,n)) for x in range(1,n) if math.gcd(x,n)==1]
    V=hull_vertices(pts)
    tau=sum(1 for d in range(1,n) if (n-1)%d==0) if n<10**5 else None
    if tau is None:
        m=n-1; tau=1; p=2
        while p*p<=m:
            e=0
            while m%p==0: m//=p; e+=1
            tau*=e+1; p+=1
        if m>1: tau*=2
    on=[v for v in V if v[0]+v[1]==n]
    print(f"n={n} v(n)={len(V)} tau(n-1)={tau} excess={len(V)-2*(tau-1)} mod4={(len(V)-2*(tau-1))%4} on x+y=n: {on}")
