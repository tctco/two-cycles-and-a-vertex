"""Exact rotation systems, recursive witnesses and 3-connectivity.
The two distinguished corners of each port are adjacent. The first is
the only corner allowed by a relaxed port penalty, and the second is
the endpoint of the cross-block matching. Each ordinary core attachment
also has an edge from the first corner to the chosen undecorated root.
"""
from itertools import combinations
from pathlib import Path
from facecheck import faces,g6
from collections import deque
import sys
sys.setrecursionlimit(10000)

seedrot=[list(map(lambda x: ord(x)-97,r)) for r in 'bcdefgh,ahc,abid,acihgje,adjf,aeg,afjdh,agdib,chd,dge'.split(',')]
corerot=[[1,6,3,5,7],[0,7,2,4,6],[1,7,5,3,4],[0,6,4,2,5],
         [1,2,3,6],[0,3,2,7],[0,1,4,3],[0,5,2,1]]
seedF={1,2,7,8};seedQ={4,5,6,9}
seedEp=(2,1);seedXp=(4,5)

def adj(R):return [set(row) for row in R]
def component(A,S):
    if not S:return set()
    seen={next(iter(S))};q=deque(seen)
    while q:
        v=q.popleft()
        for w in (A[v]&S)-seen:seen.add(w);q.append(w)
    return seen

def cluster(A,S):
    S=set(S)
    while S:
        C=component(A,S)
        if any(len(A[v]&C)!=len(C)-1 for v in C):return False
        S-=C
    return True

def rotate(R,v,a,b):
    R[v].insert(R[v].index(a)+1,b)

def insert_apex(R,F):
    R=[row[:] for row in R];n=len(R)
    f=next(row for row in faces(R) if len(row)==4 and set(row)==F)
    for i,v in enumerate(f):rotate(R,v,f[i-1],n)
    R.append(list(reversed(f)))
    return R

def merge(R, child, root, off, core_face, order):
    n=len(child)-1; e,f=order
    outer=next(F for F in faces(child) if len(F)==3 and set(F)=={n,e,f})
    kp=outer.index(n); after=outer[(kp+1)%3]
    if after!=e:
        child=[list(reversed(row)) for row in child]
        outer=next(F for F in faces(child) if len(F)==3 and set(F)=={n,e,f})
        kp=outer.index(n)
        assert outer[(kp+1)%3]==e
    ring=child[n]; j=ring.index(e);block=ring[j:]+ring[:j]
    assert block[-1]==f
    existing=next(F for F in faces(R) if set(core_face)<=set(F))
    idx=existing.index(root); antecedent=existing[idx-1]
    trans=lambda v: root if v==n else off+v
    assert len(R)==off
    R.extend([[trans(v) for v in child[i]] for i in range(n)])
    k=R[root].index(antecedent)+1
    R[root][k:k]=[trans(v) for v in block]

def insert_edge(R,x,y,keep=()):
    face=next(F for F in faces(R) if {x,y,*keep}<=set(F))
    assert y not in R[x]
    rotate(R,x,face[face.index(x)-1],y)
    rotate(R,y,face[face.index(y)-1],x)

def grow(R,F,Q,ep,xp,W):
    n=len(R); B=[row[:] for row in corerot]
    H=insert_apex(R,F)
    # Choose the exterior order along each triangular core face, so the
    # exceptional corner is near the undecorated vertex and the other
    # corner faces its counterpart in the matched private block.
    basefaces=faces(B)
    for i in range(4):
        cf={1,4,6} if i%2==0 else {2,5,7}
        U=1 if i%2==0 else 2
        cyc=next(face for face in basefaces if set(face)==cf)
        order=ep if cyc[(cyc.index(U)+1)%3]==4+i else ep[::-1]
        merge(B,H,4+i,8+i*n,cf,order)
    for i,j,U in [(0,2,1),(1,3,2)]:
        ei,fi=[8+i*n+v for v in ep]
        ej,fj=[8+j*n+v for v in ep]
        # Add each exceptional-to-core edge in the common face, then the
        # cross matching. Every edge is placed using actual facial darts.
        insert_edge(B,ei,U,keep=(ej,fi,fj))
        insert_edge(B,ej,U,keep=(fi,fj))
        A=adj(B);assert not A[fi]&A[fj]
        insert_edge(B,fi,fj)
    Wnew={0,1}|{8+i*n+v for i in range(4) for v in W}
    return B,{8+v for v in Q},{8+n+v for v in Q},(8+xp[0],8+xp[1]),(8+n+xp[0],8+n+xp[1]),Wnew

def artfree_after(A,removed):
    # Tarjan articulation test after one vertex is deleted.
    n=len(A);disc=[-1]*n;low=[-1]*n;timer=0;bad=False
    def dfs(v,p):
        nonlocal timer,bad
        disc[v]=low[v]=timer;timer+=1;k=0
        for w in A[v]:
            if w==removed:continue
            if disc[w]==-1:
                k+=1;dfs(w,v);low[v]=min(low[v],low[w])
                if p!=-1 and low[w]>=disc[v]:bad=True
            elif w!=p:low[v]=min(low[v],disc[w])
        if p==-1 and k>1:bad=True
    dfs(0 if removed!=0 else 1,-1)
    return timer==n-1 and not bad

def check(R,F,Q,ep,xp,W,cap,brute=False):
    A=adj(R);V=set(range(len(R)))
    assert all(len(R[i])==len(A[i]) and i not in A[i] for i in V)
    assert all(i in A[j] for i in V for j in A[i])
    assert len(component(A,V))==len(V)
    f=faces(R)
    assert len(V)-sum(map(len,A))//2+len(f)==2
    assert any(len(row)==4 and set(row)==F for row in f)
    assert any(len(row)==4 and set(row)==Q for row in f)
    assert not F&Q
    assert set(ep)<=F and set(xp)<=Q and ep[1] in A[ep[0]] and xp[1] in A[xp[0]]
    assert len(W)==cap and cluster(A,W) and not W.intersection(ep+xp)
    assert all(artfree_after(A,i) for i in V)
    if brute:
        for i,j in combinations(V,2):
            assert len(component(A,V-{i,j}))==len(V)-2

def seed_check():
    A=adj(seedrot)
    vals={}
    for f in [0,1]:
        for q in [0,1]:
            m=0
            for r in range(11):
                for ss in combinations(range(10),r):
                    S=set(ss)
                    def relaxed(F,e):
                        return not S&(F-{e}) and (e not in S or not S&A[e])
                    if f and not relaxed(seedF,seedEp[0]):continue
                    if q and not relaxed(seedQ,seedXp[0]):continue
                    if cluster(A,S):m=max(m,r)
            vals[f,q]=m
    assert vals=={(0,0):4,(0,1):3,(1,0):3,(1,1):2}
    print('Seed relaxed port table',vals)

def verify_exact_state_table(state,scan):
    """Independent whole-graph branch search on nine relaxed states at n=48."""
    import subprocess
    R,F,Q,ep,xp,W=state;A=adj(R)
    for f in [0,1,2]:  # no flag, exceptional absent, exceptional selected isolated
        for q in [0,1,2]:
            removed=set(); mandatory=set()
            for flag,port,point in [(f,F,ep[0]),(q,Q,xp[0])]:
                if flag:
                    removed |= port
                    if flag==2:
                        mandatory.add(point);removed|=A[point]
            assert all(not A[v]&mandatory for v in mandatory)
            keep=sorted(set(range(len(R)))-removed); ids={v:i for i,v in enumerate(keep)}
            B=[{ids[w] for w in A[v] if w in ids} for v in keep]
            target=19-int(f!=0)-int(q!=0)-len(mandatory)
            result=subprocess.run([scan,str(target)],input=g6(B)+'\n',
                text=True,capture_output=True,check=True)
            assert 'fail 1' in result.stderr and 'FAIL' in result.stdout, (f,q,result)
            print('relaxed state',f,q,'no set of size',target+len(mandatory),flush=True)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--scan64',help='optional path to compiled independent exact verifier')
    args=parser.parse_args()
    seed_check()
    state=(seedrot,seedF,seedQ,seedEp,seedXp,{0,3,6,7})
    cap=4
    for t in range(4):
        R,F,Q,ep,xp,W=state
        check(*state,cap,brute=t<2)
        print('level',t,'vertices',len(R),'edges',sum(map(len,R))//2,
              '3-connected, disjoint facial ports, exact lower witness',cap,flush=True)
        if t==1:
            Path(__file__).with_name('graph48three.g6').write_text(g6(adj(R))+'\n')
            if args.scan64:verify_exact_state_table(state,args.scan64)
        if t<3:state=grow(*state);cap=4*cap+2
