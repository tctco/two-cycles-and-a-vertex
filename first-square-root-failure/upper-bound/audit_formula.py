"""Independently audit every DIMACS clause for the graph-to-model implication.

The audit checks semantics and permitted symmetry constraints rather than calling
the SAT encoder. The only required property is that a counterexample graph,
relabeled by a profile, can satisfy every clause. UNSAT then excludes it.
"""
import argparse
from itertools import combinations, product
import json

def audit(n, profiles_path, cnf_path):
    profiles = json.load(open(profiles_path))
    # Reconstruct the public variable numbering convention without IDPool.
    labels = [None]
    edge = {}
    triple = {}
    prefix = {}
    for pair in combinations(range(n), 2):
        edge[pair] = len(labels)
        labels.append(("edge", pair))
    for three in combinations(range(n), 3):
        triple[three] = len(labels)
        labels.append(("triple", three))
    for v in range(n):
        for i in range(n-1):
            for j in range(1, min(10, i+1)+1):
                prefix[v, i, j] = len(labels)
                labels.append(("prefix", (v, i, j)))
    first_selector = len(labels)
    for ix in range(len(profiles)):
        labels.append(("selector", ix))
    selector_vars = set(range(first_selector, len(labels)))

    # Threshold clauses have a direct arithmetic interpretation.
    prefix_clauses = set()
    for v in range(n):
        incident = [edge[tuple(sorted((v, w)))] for w in range(n) if w != v]
        for i, e in enumerate(incident):
            prefix_clauses.add(frozenset([-e, prefix[v, i, 1]]))
            if i:
                for j in range(1, min(10, i)+1):
                    prefix_clauses.add(frozenset([-prefix[v,i-1,j],prefix[v,i,j]]))
                for j in range(2,min(10,i+1)+1):
                    prefix_clauses.add(frozenset([-e,-prefix[v,i-1,j-1],prefix[v,i,j]]))
        prefix_clauses.add(frozenset([-prefix[v,n-2,10]]))

    # For every selector, map each outside label to (mask, position, size).
    assignments = []
    for profile in profiles:
        assert len(profile)==15 and sum(profile)==n-4
        assert profile[14]==0
        assert all(0<=c<={1:3,2:4,3:1,4:0}[a.bit_count()]
                   for a,c in enumerate(profile,1))
        assert all(sum(c for a,c in enumerate(profile,1) if a>>i&1)<=9
                   for i in range(4))
        table = []
        for mask, size in enumerate(profile, 1):
            table.extend((mask,j,size) for j in range(size))
        assignments.append(table)

    def valid_selector_clause(s, literal):
        typ, pair = labels[abs(literal)]
        if typ != "edge":
            return False
        a, b = pair
        table = assignments[s-first_selector]
        if a<4 and b>=4:
            mask,_,_ = table[b-4]
            return (literal>0)==bool(mask>>a&1)
        if a>=4:
            mask,i,size = table[a-4]
            mask2,j,size2 = table[b-4]
            if mask!=mask2:
                return False
            if mask.bit_count()==1:
                return literal>0
            if mask.bit_count()==2 and size==4:
                return (literal>0)==(i//2==j//2)
            if mask.bit_count()==2 and size==3:
                return (literal>0)==((i,j)==(0,1))
        return False

    count=0
    classes={name:0 for name in ("triple_definition","five_set","prefix",
                                 "center","selector","selector_disjunction")}
    with open(cnf_path) as f:
        header=f.readline().split()
        assert header[:2]==["p","cnf"]
        assert int(header[2])==len(labels)-1
        declared=int(header[3])
        for line in f:
            lits=list(map(int,line.split()))
            assert lits[-1]==0 and all(0<abs(x)<len(labels) for x in lits[:-1])
            lits=lits[:-1]
            assert len(set(lits))==len(lits)
            kinds=[labels[abs(x)][0] for x in lits]
            count+=1
            if "selector" in kinds:
                if set(lits)==selector_vars:
                    classes["selector_disjunction"]+=1
                else:
                    assert len(lits)==2 and lits[0]<0 and abs(lits[0]) in selector_vars
                    assert valid_selector_clause(-lits[0],lits[1]), (count,lits)
                    classes["selector"]+=1
            elif "prefix" in kinds:
                assert frozenset(lits) in prefix_clauses, (count,lits)
                classes["prefix"]+=1
            elif len(lits)==1:
                typ,(a,b)=labels[abs(lits[0])]
                assert typ=="edge" and lits[0]<0 and a<4 and b<4
                classes["center"]+=1
            elif all(k=="triple" for k in kinds):
                # Each five-set clause is exactly the ten triples of a five-set.
                assert all(x>0 for x in lits)
                triples=[labels[x][1] for x in lits]
                union=sorted(set().union(*map(set,triples)))
                assert len(union)==5 and set(triples)==set(combinations(union,3))
                classes["five_set"]+=1
            else:
                # Check triple-definition clauses on the eight graph edge assignments.
                tvars=[abs(x) for x in lits if labels[abs(x)][0]=="triple"]
                assert len(tvars)==1
                t=tvars[0]
                three=labels[t][1]
                edges=[edge[p] for p in combinations(three,2)]
                assert all(abs(x) in edges+[t] for x in lits)
                for bits in product((False,True),repeat=3):
                    assignment=dict(zip(edges,bits))
                    assignment[t]=sum(bits)==1
                    assert any(assignment[abs(x)]==(x>0) for x in lits), (count,lits)
                classes["triple_definition"]+=1
    assert count==declared and classes["selector_disjunction"]==1
    print("audited",count,"clauses;",classes)
    return classes

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n",type=int)
    parser.add_argument("profiles")
    parser.add_argument("cnf")
    args=parser.parse_args()
    audit(args.n,args.profiles,args.cnf)
