"""Small exact checks for the periodic witness and lattice tile geometry."""
from collections import Counter
from math import floor

DIRECTIONS = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
CLiques = (
    ((0,0),(1,0),(0,1)),
    ((4,0),(5,0),(4,1)),
    ((2,2),(2,1),(1,2)),
    ((6,1),(7,1),(6,2)),
)
CELL = {v for c in CLiques for v in c}

def canonical(x,y):
    q, r = divmod(y,3)
    return ((x+6*q)%9,r)

def selected(x,y):
    return canonical(x,y) in CELL

def adjacent(a,b):
    return (a[0]-b[0], a[1]-b[1]) in DIRECTIONS

def unit_faces(x,y):
    return (((x,y),(x+1,y),(x,y+1)),
            ((x+1,y+1),(x+1,y),(x,y+1)))

def tile(clique):
    faces = [f for x in range(-3,4) for y in range(-3,4)
             for f in unit_faces(x,y) if set(f).intersection(clique)]
    edges = Counter(tuple(sorted((f[i],f[(i+1)%3]))) for f in faces for i in range(3))
    boundary = [e for e,n in edges.items() if n==1]
    nbr = {}
    for u,v in boundary:
        nbr.setdefault(u,[]).append(v)
        nbr.setdefault(v,[]).append(u)
    points = [min(nbr)]
    prev = None
    while True:
        nxt = next(v for v in nbr[points[-1]] if v!=prev)
        if nxt==points[0]: break
        prev=points[-1]; points.append(nxt)
    dr = [(points[(i+1)%len(points)][0]-p[0],points[(i+1)%len(points)][1]-p[1])
          for i,p in enumerate(points)]
    starts = [i for i in range(len(points)) if dr[i]!=dr[i-1]]
    lens = [(starts[(i+1)%len(starts)]-j)%len(points) for i,j in enumerate(starts)]
    return len(faces), [points[i] for i in starts], lens

def main():
    for x,y in CELL:
        neighbors=[(x+dx,y+dy) for dx,dy in DIRECTIONS if selected(x+dx,y+dy)]
        assert len(neighbors)==2 and adjacent(*neighbors),(x,y,neighbors)
    hist=Counter(sum(selected(*v) for v in f) for x in range(9) for y in range(3) for f in unit_faces(x,y))
    assert hist=={0:2,1:36,2:12,3:4}
    for c,want_faces,want_lengths in [(CLiques[0][:1],6,[1]*6),(CLiques[0][:2],10,[1]*4+[2]*2),(CLiques[0],13,[1]*3+[2]*3)]:
        n,corners,lens=tile(c)
        assert n==want_faces and len(corners)==6 and sorted(lens)==want_lengths
        if n==13: assert all(lens[i]!=lens[i-1] for i in range(6))
        print(f"Tile: faces={n}, cyclic side lengths={lens}")
    print("Period index 27, selected 12, all selected vertices have exactly two adjacent selected neighbors.")
    print("Elementary-face occupancy:",dict(sorted(hist.items())))
    for m in (30,60,120,240):
        n=(m+1)*(m+2)//2
        s=sum(selected(x,y) for x in range(m+1) for y in range(m+1-x))
        print(f"Triangle side {m}: {s}/{n} = {s/n:.6f}")
if __name__=="__main__":
    main()
