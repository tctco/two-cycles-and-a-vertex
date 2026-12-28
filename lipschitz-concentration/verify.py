"""Reproducibility checks for the one-crossing and graph criterion."""
from fractions import Fraction as F
from itertools import combinations
from math import sqrt
import random

def graph_data(n, mask, edges):
    adj=[0]*n
    for j,(a,b) in enumerate(edges):
        if mask>>j&1:
            adj[a]|=1<<b; adj[b]|=1<<a
    d=[-1]*n; d[0]=0; queue=[0]; layers=[]
    for a in queue:
        if len(layers)==d[a]: layers.append([])
        layers[d[a]].append(a)
        for b in range(n):
            if d[b]<0 and adj[a]>>b&1:
                d[b]=d[a]+1; queue.append(b)
    return adj,d,layers if len(queue)==n else None

def obstruction(adj,layers):
    for k,(A,B) in enumerate(zip(layers,layers[1:])):
        bm=sum(1<<b for b in B)
        for mask in range(1,1<<len(A)):
            S={a for j,a in enumerate(A) if mask>>j&1}
            nm=0
            for a in S: nm|=adj[a]
            N={b for b in B if nm>>b&1}
            if len(S)*len(B)>len(N)*len(A):
                return k,S,N
    return None

n=6
edges=list(combinations(range(n),2))
connected=pass_count=fail_count=0
for mask in range(1<<len(edges)):
    adj,d,layers=graph_data(n,mask,edges)
    if layers is None: continue
    connected+=1
    bad=obstruction(adj,layers)
    if bad is None:
        pass_count+=1
        continue
    fail_count+=1
    k,S,N=bad
    # Positive weights on every shell; strictly increasing cost.
    nu=[F(1) if r in (k,k+1) else F(1,100*n**3) for r in range(len(layers))]
    mass_weights=[nu[r]/len(layers[r]) for r in d]
    h=[int(i in S or i in N or d[i]>k+1) for i in range(n)]
    eps=F(1,10); a=len(layers)+2
    W=[F(int(r>k))+F(r,100*n**3) for r in d]
    avg=sum(w*h[i] for i,w in enumerate(mass_weights))/sum(mass_weights)
    c=[F(a-r) for r in d]; f=[c[i]+eps*(h[i]-avg) for i in range(n)]
    assert sum(w*(f[i]-c[i]) for i,w in enumerate(mass_weights))==0
    assert all(f[i]>=0 for i in range(n))
    assert all(abs(f[i]-f[j])<=1 for i,j in edges if adj[i]>>j&1)
    assert sum(w*W[i]*(f[i]-c[i]) for i,w in enumerate(mass_weights))<0
    # Independent L2 test with mass-matching shift through bisection.
    target=sum(float(w)*c[i]**2 for i,w in enumerate(mass_weights))
    lo,hi=float(a-eps),float(a)
    for _ in range(43):
        b=(lo+hi)/2
        m=sum(float(w)*(b-d[i]+float(eps)*h[i])**2 for i,w in enumerate(mass_weights))
        if m<target: lo=b
        else: hi=b
    b=(lo+hi)/2
    f=[b-d[i]+float(eps)*h[i] for i in range(n)]
    gap=sum(float(w*W[i])*(f[i]**2-float(c[i]**2)) for i,w in enumerate(mass_weights))
    assert abs(sum(float(w)*f[i]**2 for i,w in enumerate(mass_weights))-target)<1e-8
    assert gap<0
print("connected rooted labeled graphs, n=6:",connected,"NMP",pass_count,"obstructions",fail_count)
assert (connected,pass_count,fail_count)==(26704,8704,18000)

# Independent quadrature check of real asymmetric functions on [-1,1].
rng=random.Random(18743)
N=200; r=[(i+.5)/N for i in range(N)]
for k in range(2000):
    p=[1,1.3,2,3,5][k%5]; gamma=[.2,.7,1,2,4,10][k%6]
    u=[(rng.random()-.5)*3]
    for j in range(2*N):
        if j%15==0: slope=2*rng.random()-1
        u.append(u[-1]+slope/N)
    v=[(abs((u[N+j]+u[N+j+1])/2)**p+abs((u[N-j]+u[N-j-1])/2)**p)/2 for j in range(N)]
    M=sum(v)
    lo,hi=0,max(map(abs,u))+1
    for _ in range(40):
        a=(lo+hi)/2
        if sum(max(0,a-x)**p for x in r)<M: lo=a
        else: hi=a
    c=[max(0,(lo+hi)/2-x)**p for x in r]
    assert sum((v[i]-c[i])*r[i]**gamma for i in range(N))>=-1e-8*M
    cum=0
    for x,y in zip(c,v):
        cum+=x-y
        assert cum>=-1e-8*M
print("asymmetric sampled functions:",2000, "no cumulative or weighted failures (numerical)")

# Verify closed-form moment via independent elementary quadrature.
for a in [.05,.2,.9,1,1.2,2,4]:
    b=min(1,a)
    for gamma in [.2,1,2,5,10]:
        N=10000
        val=sum((a-(i+.5)*b/N)**2*((i+.5)*b/N)**gamma for i in range(N))*b/N
        exact=a*a*b**(gamma+1)/(gamma+1)-2*a*b**(gamma+2)/(gamma+2)+b**(gamma+3)/(gamma+3)
        assert abs(val-exact)<2e-6*max(1,abs(exact))
print("closed-form moments:",35)
