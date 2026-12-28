"""Generate vector figure of the two chord candidates on the symmetry axis."""
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon

def intersect(p,v,q,w):
    cr=lambda a,b:a[0]*b[1]-a[1]*b[0]
    return p+cr(q-p,w)/cr(v,w)*v

fig, axs=plt.subplots(1,2,figsize=(7.1,3.55),layout='constrained')
# Affine map transforms the normalized reference triangle into an equilateral one.
A=np.array([[1,.5],[0,np.sqrt(3)/2]])
for ax,t,left in zip(axs,[.23,.43],[True,False]):
    s=(1+t)/2
    P=np.array([[0,0],[s,-t],[1,0],[s,s],[0,1],[-t,s]])
    E=np.roll(P,-1,axis=0)-P
    if left:
        lines=[(P[5],E[5]),(P[1],np.array([1.,0.])),(P[2],E[2]),(P[3],E[3])]
        chord=[0,2]
    else:
        lines=[(P[5],E[5]),(P[0],E[0]),(P[2],np.array([0.,1.])),(P[3],E[3])]
        chord=[0,4]
    Q=np.array([intersect(*x,*y) for x,y in zip(lines,lines[1:]+lines[:1])])
    P2=P@A.T; Q2=Q@A.T
    ax.add_patch(Polygon(Q2,facecolor='#f6d8b8',edgecolor='#bd6f29',lw=1.6))
    ax.add_patch(Polygon(P2,facecolor='#e4edf6',edgecolor='#224c70',lw=1.5))
    ax.plot(*P2[chord].T,ls='--',color='#224c70',lw=1.2)
    ax.scatter(*P2.T,s=12,color='#224c70')
    center=P2.mean(0)
    for i,pt in enumerate(P2):
        shift=pt-center
        shift*=.05/np.linalg.norm(shift)
        ax.text(*(pt+shift),str(i),fontsize=8,ha='center',va='center',color='#1c344b')
    ax.set_aspect('equal')
    ax.set_xlim(-.55,1.55); ax.set_ylim(-.75,1.35)
    ax.axis('off')
    ax.set_title('L: $t<1/3$' if left else 'R: $t>1/3$',fontsize=12)
fig.savefig('chord-candidates.pdf',bbox_inches='tight')
