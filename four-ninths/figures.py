"""Draw the exact local tiles and a genuine mismatch junction."""
from collections import defaultdict
from math import sqrt
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
from verify import tile, unit_faces, CLiques, selected, DIRECTIONS

COLORS = ['#F5D98E','#DCE5EC','#C7D9E7','#CBDDCB']
def xy(p): return (p[0]+p[1]/2,p[1]*sqrt(3)/2)
def shifted_tile(c):
    x,y=c[0]
    _,corners,lens=tile(tuple((a-x,b-y) for a,b in c))
    return [(u+x,v+y) for u,v in corners],lens
def polygon(ax,corners,fc,ec='#47625D',lw=1.3,**kwargs):
    ax.add_patch(Polygon([xy(p) for p in corners],closed=True,facecolor=fc,edgecolor=ec,linewidth=lw,**kwargs))
def point(ax,p,c='#193B32',sz=16,**kwargs):
    a,b=xy(p); ax.scatter([a],[b],s=sz,c=c,zorder=6,**kwargs)
def lattice(ax,xrange,yrange):
    for x in xrange:
        for y in yrange:
            for dx,dy in [(1,0),(0,1),(-1,1)]:
                a,b=xy((x,y));u,v=xy((x+dx,y+dy))
                ax.plot([a,u],[b,v],color='#C8CCCB',lw=.45,zorder=1)
    ax.set_aspect('equal');ax.axis('off')
def plot_clique(ax,c,corners,fc=COLORS[3],lw=1.4):
    polygon(ax,corners,fc,lw=lw,zorder=2)
    coord=set(corners)
    for x in range(min(p[0] for p in corners),max(p[0] for p in corners)+1):
        for y in range(min(p[1] for p in corners),max(p[1] for p in corners)+1):
            for f in unit_faces(x,y):
                if set(f).intersection(c):
                    polygon(ax,f,'none',ec='#A6B8AF',lw=.45,zorder=3)
    for v in c: point(ax,v,sz=22)
def bounds(ax,corners,pad=.35):
    a,b=zip(*(xy(p) for p in corners)); ax.set_xlim(min(a)-pad,max(a)+pad);ax.set_ylim(min(b)-pad,max(b)+pad)
    ax.set_aspect('equal'); ax.axis('off')

plt.rcParams.update({'font.size':10,'font.family':'DejaVu Sans','pdf.fonttype':42})
def common_tile_bounds(ax, corners):
    a,b=zip(*(xy(p) for p in corners)); cx=(max(a)+min(a))/2; cy=(max(b)+min(b))/2
    ax.set_xlim(cx-1.8,cx+1.8);ax.set_ylim(cy-1.65,cy+1.65)
    ax.set_aspect('equal'); ax.axis('off')

fig,axs=plt.subplots(1,4,figsize=(7.1,2.1),constrained_layout=True)
f0=((0,0),(1,0),(0,1))
polygon(axs[0],f0,COLORS[0],ec='#B18229')
common_tile_bounds(axs[0],f0);axs[0].set_title(r'$T_0$: 1 face',fontsize=11)
for j,cl in enumerate([CLiques[0][:1],CLiques[0][:2],CLiques[0]],1):
    corners,lens=shifted_tile(cl)
    plot_clique(axs[j],cl,corners,COLORS[j])
    common_tile_bounds(axs[j],corners)
    axs[j].set_title(r'$T_%d$: %d faces'%(j,[1,6,10,13][j]),fontsize=11)
fig.savefig('tiles.pdf',bbox_inches='tight');plt.close(fig)

# Q and r from a genuine optimal periodic tiling.
cliques=[]
for a in range(-2,3):
    for b in range(-3,4):
        for c in CLiques:
            cc=tuple((x+9*a+3*b,y+3*b) for x,y in c)
            corners,lens=shifted_tile(cc)
            cliques.append((cc,corners,lens))
inc=defaultdict(list)
for t,(c,cs,ls) in enumerate(cliques):
    for i,p in enumerate(cs): inc[p].append((t,i))
q=next(p for p,ls in inc.items() if len(ls)==3 and 0<=p[0]<9 and 0<=p[1]<3)
rays=defaultdict(list)
for t,i in inc[q]:
    cs=cliques[t][1];ls=cliques[t][2]
    for j,L in [((i+1)%6,ls[i]),((i-1)%6,ls[(i-1)%6])]:
        v=cs[j];d=((v[0]-q[0])//L,(v[1]-q[1])//L)
        rays[d].append(L)
d=next(d for d,ls in rays.items() if sorted(ls)==[1,2])
r=(q[0]+d[0],q[1]+d[1]); faces=[f for x in range(r[0]-1,r[0]+1) for y in range(r[1]-1,r[1]+1) for f in unit_faces(x,y) if r in f and not any(selected(*v) for v in f)]
assert len(faces)==1
f=faces[0]
print("Mismatch junction",q,"endpoint",r,"empty tile",f)
fig,ax=plt.subplots(figsize=(4.8,3.8),constrained_layout=True)
for k,(t,i) in enumerate(inc[q]):
    cl,cs,_=cliques[t];plot_clique(ax,cl,cs,['#CFDFD1','#D5E1EC','#E4D9EA'][k])
polygon(ax,f,COLORS[0],ec='#B18229',lw=1.8,zorder=5)
X,Y=xy(q);U,V=xy(r)
ax.plot([X,U],[Y,V],c='#A55425',lw=3,zorder=7)
point(ax,q,'#B04A36',33);point(ax,r,'#B04A36',33)
# Labels placed using direction-normal offsets
vx,vy=U-X,V-Y;nx,ny=-vy,vx
ax.annotate(r'$q$',(X,Y),xytext=(X-.29*vx+.23*nx,Y-.29*vy+.23*ny),fontsize=12,weight='bold',zorder=8,bbox=dict(facecolor='white',edgecolor='none',pad=.3))
ax.annotate(r'$r$',(U,V),xytext=(U+.20*vx+.20*nx,V+.20*vy+.20*ny),fontsize=12,weight='bold',zorder=8,bbox=dict(facecolor='white',edgecolor='none',pad=.3))
cx=sum(xy(v)[0] for v in f)/3;cy=sum(xy(v)[1] for v in f)/3
ax.text(cx,cy,r'$T_0$',ha='center',va='center',fontsize=10,color='#6F4A13',zorder=8)
bounds(ax,[p for t,i in inc[q] for p in cliques[t][1]]+list(f),.25)
fig.savefig('junction.pdf',bbox_inches='tight');plt.close(fig)

fig,ax=plt.subplots(figsize=(6.8,3.5),constrained_layout=True)
# A patch with the fundamental parallelogram outlined.
for x in range(-2,13):
    for y in range(-2,6):
        for dx,dy in [(1,0),(0,1),(-1,1)]:
            p=xy((x,y));z=xy((x+dx,y+dy))
            ax.plot([p[0],z[0]],[p[1],z[1]],c='#DDDEDD',lw=.45,zorder=1)
for c,cs,ls in cliques:
    if min(v[0] for v in c)>11 or max(v[0] for v in c)<-1 or min(v[1] for v in c)>4 or max(v[1] for v in c)<-1: continue
    polygon(ax,cs,'#E8EFE7',ec='#9AB19C',lw=.85,zorder=2)
    polygon(ax,c,'#6B9675',ec='#40664B',lw=1.2,zorder=3)
    for v in c:point(ax,v,'#244A34',14)
polygon(ax,((0,0),(9,0),(12,3),(3,3)),'none',ec='#AD6731',lw=2,zorder=7,linestyle='--')
ax.set_xlim(-2,14.4);ax.set_ylim(-1.6,4.7);ax.set_aspect('equal');ax.axis('off')
fig.savefig('period.pdf',bbox_inches='tight');plt.close(fig)
