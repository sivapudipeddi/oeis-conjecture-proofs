/* Independent search for n where v(n) != 2(tau(n-1)-1) (mod 4), using the exact rule
   (Theorem 1, proved in Lean): for n >= 3 the congruence fails iff
   [m(n) = min{x+z : 1<=x,z<=n-1, xz = -1 mod n} is reached at exactly one point] XOR [n-1 is a square].
   For each n we scan x upward and stop once x >= best sum (z >= 1). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
static ll inv_mod(ll a, ll n){ ll t=0,nt=1,r=n,nr=a%n; while(nr){ ll q=r/nr, tmp=t-q*nt; t=nt; nt=tmp; tmp=r-q*nr; r=nr; nr=tmp;} if(r!=1) return -1; if(t<0) t+=n; return t; }
int main(int argc,char**argv){
  ll N1=atoll(argv[1]), N2=atoll(argv[2]); int fails=0;
  for(ll n=N1;n<=N2;n++){
    ll s=(ll)llround(sqrt((double)(n-1))); while(s*s>n-1) s--; while((s+1)*(s+1)<=n-1) s++;
    int sq=(s*s==n-1);
    ll best=n+n, cnt=0, bx=-1, bz=-1;
    for(ll x=1; x<best && x<n; x++){
      ll ix=inv_mod(x,n); if(ix<0) continue;
      ll z=(n-ix)%n; if(z==0) continue;
      ll sum=x+z;
      if(sum<best){best=sum;cnt=1;bx=x;bz=z;}
      else if(sum==best){cnt++;}
    }
    /* points with x >= best cannot reach best since z >= 1, so the count is complete */
    int unique=(cnt==1);
    if(unique!=sq){ fails++; printf("FAIL n=%lld  m(n)=%lld at (%lld,%lld)  n-1 square:%d\n",n,best,bx,bz,sq); fflush(stdout); }
  }
  printf("range %lld..%lld: %d failures\n",N1,N2,fails);
  return 0;
}
