import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from math import gcd
import numpy as np
plt.rcParams.update({'font.family':'serif','font.serif':['Latin Modern Roman','DejaVu Serif'],'mathtext.fontset':'cm',
                     'axes.edgecolor':'black','axes.linewidth':0.8,'font.size':10,'savefig.facecolor':'white'})
BLUE,RED,GREEN,ORANGE,PURPLE,BLACK='#1f4fbf','#d62728','#2a9d3a','#ff7f0e','#7b3fb0','black'
def hull(pts):
    pts=sorted(pts)
    cr=lambda o,a,b:(a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    lo=[];up=[]
    for p in pts:
        while len(lo)>=2 and cr(lo[-2],lo[-1],p)<=0: lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up)>=2 and cr(up[-2],up[-1],p)<=0: up.pop()
        up.append(p)
    return lo[:-1]+up[:-1]
# ---------- Figure 1: n = 50 hull with symmetry lines ----------
def fig_hull(n,fname,title):
    pts=[(x,pow(x,-1,n)) for x in range(1,n) if gcd(x,n)==1]
    H=hull(pts)
    fig,ax=plt.subplots(figsize=(4.6,5.3))
    ax.plot([0,n],[0,n],'--',color=GREEN,lw=1.1,label=r'$y=x$')
    ax.plot([0,n],[n,0],'--',color=ORANGE,lw=1.1,label=r'$x+y=n$')
    xs=[p[0] for p in H]+[H[0][0]]; ys=[p[1] for p in H]+[H[0][1]]
    ax.fill(xs,ys,color=BLUE,alpha=0.07)
    ax.plot(xs,ys,'-',color=BLUE,lw=1.4,label='convex hull $C_n$')
    ax.scatter([p[0] for p in pts],[p[1] for p in pts],s=10,color=BLACK,zorder=3,label=r'points $xy\equiv1\ (\mathrm{mod}\ n)$')
    on=[p for p in H if p[0]+p[1]==n]
    off=[p for p in H if p[0]+p[1]!=n]
    ax.scatter([p[0] for p in off],[p[1] for p in off],s=46,facecolors='none',edgecolors=RED,linewidths=1.6,zorder=4,label='corners')
    ax.scatter([p[0] for p in on],[p[1] for p in on],s=70,marker='D',facecolors='none',edgecolors=PURPLE,linewidths=1.8,zorder=5,label=r'corners on $x+y=n$')
    for p in on: ax.annotate(f'({p[0]}, {p[1]})',p,textcoords='offset points',xytext=(8,4) if p[0]>p[1] else (8,-12),color=PURPLE,fontsize=9)
    ax.set_xlim(0,n);ax.set_ylim(0,n);ax.set_aspect('equal')
    ax.set_xlabel('$x$');ax.set_ylabel('$y$');ax.set_title(title,fontsize=10.5)
    ax.legend(loc='upper center',bbox_to_anchor=(0.5,-0.13),ncol=2,fontsize=7.8,frameon=False)
    fig.tight_layout(); fig.savefig(fname); plt.close(fig)
    return len(H)
print('v(50)=',fig_hull(50,'hull50.pdf',r'$n=50$: $v(50)=8$ corners, two of them on $x+y=n$'))
print('v(42)=',fig_hull(42,'hull42.pdf',r'$n=42$: $v(42)=6$ corners, none on $x+y=n$'))
# ---------- Figure 2: n = 294002, zoom near the corner (n, 0) ----------
n=294002
C=[(1,1),(98001,3),(248771,13),(278925,39),(290095,301),(292047,1955),(293701,3907),(293963,15077),(293989,45231),(293999,196001),(294001,294001)]
X0,W=288400,5800
pts=[]
for x in range(X0,n):
    if gcd(x,n)==1:
        y=pow(x,-1,n)
        if y<W: pts.append((x,y))
fig,ax=plt.subplots(figsize=(4.8,5.4))
ax.scatter([p[0] for p in pts],[p[1] for p in pts],s=6,color='#8c8c8c',zorder=2,label=r'points $xy\equiv1\ (\mathrm{mod}\ n)$')
ax.plot([n-W,n],[W,0],'--',color=ORANGE,lw=1.2,label=r'$x+y=n$ (symmetry line of $\rho$)')
cx=[p[0] for p in C]; cy=[p[1] for p in C]
ax.plot(cx,cy,'-',color=BLUE,lw=1.5,label='edges of the hull $C_n$')
on=[p for p in C if p[0]+p[1]==n]; off=[p for p in C if p[0]+p[1]!=n and X0<=p[0] and p[1]<W]
ax.scatter([p[0] for p in off],[p[1] for p in off],s=50,facecolors='none',edgecolors=RED,linewidths=1.6,zorder=4,label='corners')
ax.scatter([p[0] for p in on],[p[1] for p in on],s=80,marker='D',facecolors='none',edgecolors=PURPLE,linewidths=1.9,zorder=5,label=r'the corner on $x+y=n$')
lab={(290095,301):(-30,14),(292047,1955):(-112,-4),(293701,3907):(-104,6)}
for p,o in lab.items():
    ax.annotate(f'({p[0]}, {p[1]})',p,textcoords='offset points',xytext=o,fontsize=8,color=PURPLE if p in on else RED,bbox=dict(boxstyle='round,pad=0.15',fc='white',ec='none'))
ax.annotate('',xy=(293640,3990),xytext=(290050,420),arrowprops=dict(arrowstyle='<->',color=GREEN,lw=1.1,connectionstyle='arc3,rad=-0.55'))
ax.text(288700,3000,r'the reflection $\rho$ in $x+y=n$'+'\n'+r'swaps these two corners',color=GREEN,fontsize=8,bbox=dict(boxstyle='round,pad=0.2',fc='white',ec='none'))
ax.set_xlim(X0,n+60); ax.set_ylim(-60,W); ax.set_aspect('equal')
ax.ticklabel_format(style='plain'); ax.tick_params(labelsize=7.5)
ax.set_xlabel('$x$'); ax.set_ylabel('$y$')
ax.set_title(r'$n=294002$, close-up of the corner region near $(n,0)$',fontsize=10)
ax.legend(loc='upper center',bbox_to_anchor=(0.5,-0.12),ncol=2,fontsize=7.6,frameon=False)
fig.tight_layout(); fig.savefig('hull294002.pdf'); plt.close(fig)
# ---------- Figure 3: A115262 zeros ----------
def T(n,k): return sum((k-m+1)*(n-k-m+1) for m in range(min(k,n-k)+1))
fig,axs=plt.subplots(1,3,figsize=(7.2,2.75))
for ax,(n,col) in zip(axs,[(6,BLUE),(15,RED),(40,PURPLE)]):
    r=np.roots([T(n,k) for k in range(n,-1,-1)])
    th=np.linspace(0,2*np.pi,400); ax.plot(np.cos(th),np.sin(th),'-',color=BLACK,lw=0.8)
    ax.axhline(0,color='#999999',lw=0.5); ax.axvline(0,color='#999999',lw=0.5)
    ax.scatter(r.real,r.imag,s=16 if n<30 else 9,color=col,zorder=3)
    ax.set_aspect('equal'); ax.set_xlim(-1.35,1.35); ax.set_ylim(-1.35,1.35)
    ax.set_xticks([-1,0,1]); ax.set_yticks([-1,0,1]); ax.tick_params(labelsize=7)
    ax.set_title(rf'the {n} zeros of $R_{{{n}}}(y)$',fontsize=9.5)
fig.tight_layout(); fig.savefig('zeros.pdf'); plt.close(fig)
print('done')
