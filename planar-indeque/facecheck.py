from itertools import combinations
def read(g):
    n=ord(g[0])-63;A=[set() for _ in range(n)]
    bits=[(ord(ch)-63)>>sh&1 for ch in g[1:] for sh in range(5,-1,-1)]
    for p,(i,j) in enumerate((i,j) for j in range(1,n) for i in range(j)):
        if bits[p]: A[i].add(j);A[j].add(i)
    return A
def g6(A):
    n=len(A); bits=[int(i in A[j]) for j in range(1,n) for i in range(j)]
    bits += [0]*((-len(bits))%6)
    return chr(n+63)+''.join(chr(63+sum(b<<(5-k) for k,b in enumerate(bits[i:i+6]))) for i in range(0,len(bits),6))
def faces(A):
    seen=set();fs=[]
    for u,adj in enumerate(A):
        for v in adj:
            if (u,v) in seen:continue
            cycle=[];a,b=u,v
            while (a,b) not in seen:
                seen.add((a,b));cycle.append(a)
                j=A[b].index(a);a,b=b,A[b][(j+1)%len(A[b])]
            fs.append(cycle)
    return fs
def good(A,S):
    S=set(S)
    for u in S:
        for v in A[u]&S:
            if (A[u]&S)-{v} != (A[v]&S)-{u}:return False
    return True
if __name__=='__main__':
    targets={l.split('graph6=')[1].strip() for l in open('tight10.txt')}
    import subprocess
    data=subprocess.Popen(['./plantri','-p','-c1m2','-a','10'],stdout=subprocess.PIPE,text=True)
    for l in data.stdout:
        A=[[ord(v)-97 for v in row] for row in l.strip().split()[1].split(',')]
        g=g6(A)
        if g not in targets:continue
        targets.remove(g)
        sets=[set(s) for s in combinations(range(len(A)),4) if good([set(q) for q in A],s)]
        F=[(f,sum(not (set(f)&s) for s in sets)) for f in faces(A)]
        print(g, 'max sets',len(sets),'face data',F, 'rotation',A,flush=True)
        if not targets:
            # do not exit pipe early; generation may report broken pipe if terminated.
            break
    data.terminate()
