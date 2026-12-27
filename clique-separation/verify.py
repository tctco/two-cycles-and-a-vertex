"""Independent finite checks. Python 3; standard library only."""
from itertools import combinations, product
from random import Random

def vertices(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def graph(n, edge):
    return [sum(1 << j for j in range(n) if j != i and edge(i,j)) for i in range(n)]

def clique(g, s):
    return all((g[i] | (1 << i)) & s == s for i in vertices(s))

def cluster(g, s):
    # A middle vertex cannot have two non-adjacent selected neighbors.
    return all(clique(g, g[i] & s) for i in vertices(s))

def optimum(g, weights=None):
    w = weights if weights is not None else [1] * len(g)
    return max(sum(w[i] for i in vertices(s))
               for s in range(1 << len(g)) if cluster(g,s))

def stable(g,s):
    return all(not (g[i] & s) for i in vertices(s))

def types(g):
    return [s for s in range(1,1 << len(g)) if clique(g,s)]

def touch(g, q, r):
    return bool(q & r or any(g[i] & r for i in vertices(q)))

def separation(g, q):
    return graph(len(q),lambda i,j:not touch(g,q[i],q[j]))

def strong(g,h):
    return graph(len(g)*len(h),lambda i,j:
        (i//len(h)==j//len(h) or g[i//len(h)]>> (j//len(h)) & 1)
        and (i%len(h)==j%len(h) or h[i%len(h)]>>(j%len(h)) & 1))

def weighted_stable(g,b):
    return max(sum(b[i] for i in vertices(s))
               for s in range(1<<len(g)) if stable(g,s))

def blowup_status_optimum(g,b,m):
    # Each block is absent, a singleton, or heavy. If heavy,
    # maximizing its count means choosing all of its clones.
    best = 0
    n=len(g)
    for state in product(range(3),repeat=n):
        if any(state[i]==2 and m*b[i]<2 for i in range(n)): continue
        if any(state[i] and b[i]==0 for i in range(n)): continue
        active = sum(1<<i for i in range(n) if state[i])
        if any(state[i]==2 and (g[i]&active) for i in range(n)): continue
        if not cluster(g,active): continue
        score=sum((m*b[i] if state[i]==2 else state[i]) for i in range(n))
        best=max(best,score)
    return best

def witness(g,h,q,b,m):
    clone_types=[i for i in range(len(q)) for _ in range(m*b[i])]
    selected=[(i,k) for i,t in enumerate(clone_types) for k in vertices(q[t])]
    for (i,k),(j,l) in combinations(selected,2):
        adjacent = (i==j or bool(g[clone_types[i]]>>clone_types[j]&1)) and (k==l or bool(h[k]>>l&1))
        assert adjacent==(i==j)
    return selected

def cycle(n):
    return graph(n,lambda i,j:(i-j)%n in (1,n-1))

def cycle_checks():
    h=cycle(5)
    q=types(h)
    s=[1<<i for i in range(5)]
    e=[(1<<i)|(1<<((i+1)%5)) for i in range(5)]
    families=[[s[i],s[(i+1)%5]]+[r for r in e if touch(h,r,s[i]) and touch(h,r,s[(i+1)%5])] for i in range(5)]+[e]
    assert all(touch(h,a,b) for l in families for a,b in combinations(l,2))
    assert all(sum(r in l for l in families)==2*r.bit_count() for r in q)
    assert optimum(h)==3
    print('C5 exact covering certificate: 3')
    for n in range(6,12):
        h=cycle(n)
        q=[(1<<i)|(1<<((i+1)%n)) for i in range(n)]
        g=separation(h,q)
        assert weighted_stable(g,[1]*n)==3
        families=[[(1<<i),(1<<((i+1)%n)),q[(i-1)%n],q[i],q[(i+1)%n]] for i in range(n)]
        assert all(touch(h,a,b) for l in families for a,b in combinations(l,2))
        assert all(sum(r in l for l in families)==(2 if r.bit_count()==1 else 3) for r in types(h))
        m=2 if n in (8,11) else n
        assert blowup_status_optimum(g,[1]*n,m)==3*m
        w=witness(g,h,q,[1]*n,m)
        assert len(w)==2*m*n
        assert optimum(h)==2*n//3
        print(f'C{n}: clone factor {n*m} vertices, cluster {3*m}, product {len(w)} vs {3*m*optimum(h)}')

def small_cycle_amplifiers():
    """Check original graph adjacency, not just block-capacity formulas."""
    def typ(m):
        return graph(m, lambda i,j: min((i-j)%m,(j-i)%m)>=3)
    def double(x):
        return graph(2*len(x), lambda i,j: bool(x[i//2]>>(j//2)&1))
    u7=list(range(7))
    u8=[3,5,4,6,7,8,9,10]
    # Amalgamate the two induced copies, join the private sides.
    es=set()
    for m,embedding in ((7,u7),(8,u8)):
        x=typ(m)
        es.update(tuple(sorted((embedding[i],embedding[j])))
                  for i,j in combinations(range(m),2) if x[i]>>j&1)
    es.update((i,j) for i in range(3) for j in range(7,11))
    xstar=graph(11, lambda i,j: tuple(sorted((i,j))) in es)
    for m,embedding in ((7,u7),(8,u8)):
        x=typ(m)
        for i,j in combinations(range(m),2):
            assert (x[i]>>j&1)==(xstar[embedding[i]]>>embedding[j]&1)
        assert optimum(double(x))==6
    fstar=double(xstar)
    # P3-freeness is hereditary: checking every seven-set proves the upper bound.
    count=0
    for ss in combinations(range(22),7):
        assert not cluster(fstar,sum(1<<i for i in ss))
        count+=1
    assert count==170544 and cluster(fstar,(1<<6)-1)
    checks=0
    for n in range(6,101):
        if n%3==0:
            selected=[(g,i) for g in range(6) for i in range(n) if i%3!=2]
            expected_same_component=lambda p,q:p[0]==q[0] and p[1]//3==q[1]//3
            # Each selected base vertex contributes disjoint vertical edges.
        else:
            m=7 if n%3==1 else 8
            emb=u7 if m==7 else u8
            word=[0,1,2]*((n-m)//3)+list(range(m))
            selected=[((2*emb[word[i]]+c, (i+t)%n),i,c)
                      for i in range(n) for c in range(2) for t in range(2)]
            assert len({p for p,_,_ in selected})==4*n
            h=cycle(n)
            for (p,i,c),(q,j,d) in combinations(selected,2):
                g,k=p; g2,k2=q
                adj=(g==g2 or bool(fstar[g]>>g2&1)) and (k==k2 or bool(h[k]>>k2&1))
                assert adj==(i==j and c==d)
            checks+=1
            continue
        assert len(set(selected))==4*n
        h=cycle(n)
        for p,q in combinations(selected,2):
            g,k=p; g2,k2=q
            adj=(g==g2 or bool(fstar[g]>>g2&1)) and (k==k2 or bool(h[k]>>k2&1))
            assert adj==expected_same_component(p,q)
        checks+=1
    print(f'Fixed 22-vertex factor: all {count} seven-subsets excluded, {checks} cycle witnesses verified (n=6..100)')


def minimum_order_cover():
    # Independent arithmetic check for the no-reuse argument.
    count=0
    for n in (7,8):
        def dist(i,j): return min((i-j)%n,(j-i)%n)
        def near(i,j): return dist(i,j) in (1,2)
        for i,j in combinations(range(n),2):
            if near(i,j): continue
            assert any(all(near(i,k) or near(j,k)
                           for k in (a,(a+1)%n,(a+2)%n))
                       for a in range(n))
            count+=1
    assert count==19
    print(f'Minimum-order cover: {count} non-near pairs certified in C7 and C8')


def random_checks():
    rng=Random(0x52c391)
    count=0
    for _ in range(24):
        def rand(n):
            es={e for e in combinations(range(n),2) if rng.randrange(2)}
            return graph(n,lambda i,j:(min(i,j),max(i,j)) in es)
        g,h=rand(4),rand(4)
        gu, hv=[rng.randrange(1,5) for _ in g],[rng.randrange(1,5) for _ in h]
        capacity=optimum(g,gu)
        p=strong(g,h)
        q=types(h)
        x=separation(h,q)
        stable_masks=[s for s in range(1<<len(q)) if stable(x,s)]
        for _ in range(1800):
            s=rng.randrange(1<<len(p))
            if not cluster(p,s): continue
            count+=1
            # Extract connected components directly from adjacency of selected points.
            rows=[]
            remaining=s
            while remaining:
                k=next(vertices(remaining))
                comp=(p[k]|(1<<k))&remaining
                remaining^=comp
                for i in range(len(g)):
                    r=(comp>>(i*len(h)))&((1<<len(h))-1)
                    if r: rows.append((i,q.index(r)))
            loads=[sum(gu[i] for i,j in rows if j==k) for k in range(len(q))]
            assert all(sum(loads[k] for k in vertices(t))<=capacity for t in stable_masks)
            lhs=sum(gu[k//len(h)]*hv[k%len(h)] for k in vertices(s))
            rhs=sum(loads[k]*sum(hv[i] for i in vertices(r)) for k,r in enumerate(q))
            assert lhs==rhs
        q=rng.sample(q,min(7,len(q)))
        x=separation(h,q)
        b=[rng.randrange(1,4) for _ in q]
        m=len(q)
        d=weighted_stable(x,b)
        assert blowup_status_optimum(x,b,m)==m*d
        w=witness(x,h,q,b,m)
        assert sum(hv[k] for _,k in w)==m*sum(b[i]*sum(hv[k] for k in vertices(r)) for i,r in enumerate(q))
    print(f'{count} valid random product selections, 24 independent clone-expansion checks')

if __name__=='__main__':
    cycle_checks()
    small_cycle_amplifiers()
    minimum_order_cover()
    random_checks()
