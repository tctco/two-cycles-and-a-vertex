"""Schematic of the two private attachments in a triangular core face."""
import os
os.environ.setdefault('MPLCONFIGDIR','/tmp/matplotlib')
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon

fig,ax=plt.subplots(figsize=(6.3,3.8))
U=(0,2.65); r0=(-2.25,0);r2=(2.25,0)
e0=(-.92,1.34);f0=(-.8,.46);e2=(.92,1.34);f2=(.8,.46)
def line(a,b,color='#5c6872',lw=1.6,z=3):
    ax.plot([a[0],b[0]],[a[1],b[1]],color=color,lw=lw,zorder=z)
for a,b in [(U,r0),(r0,r2),(r2,U)]:line(a,b,color='#8b949e',lw=1.5)
for root,e,f in [(r0,e0,f0),(r2,e2,f2)]:
    ax.add_patch(Polygon([root,e,f],closed=True,facecolor='#e8f4f3',edgecolor='#2a7f82',lw=1.6,zorder=2))
    x=(root[0]+e[0]+f[0])/3
    y=(root[1]+e[1]+f[1])/3
    ax.text(x,y+.04,r'$H_t$',ha='center',va='center',fontsize=12,color='#195f62')
for e in [e0,e2]:line(U,e,color='#b45c18',lw=2.3,z=4)
line(f0,f2,color='#784a9c',lw=2.3,z=4)
for xy,lab,delta,color in [
    (U,r'$u$',(0,.18),'#344451'),(r0,r'$r_i$',(-.04,-.23),'#344451'),
    (r2,r'$r_j$',(.04,-.23),'#344451'),
    (e0,r'$e_i$',(-.18,.08),'#b45c18'),(e2,r'$e_j$',(.18,.08),'#b45c18'),
    (f0,r'$f_i$',(-.02,-.20),'#784a9c'),(f2,r'$f_j$',(.02,-.20),'#784a9c')]:
    ax.scatter(*xy,s=34,c=color,edgecolors='white',linewidths=.5,zorder=6)
    ax.text(xy[0]+delta[0],xy[1]+delta[1],lab,ha='center',va='center',fontsize=12,color=color,zorder=7)
ax.text(-2.2,-.53,'Core edges',color='#8b949e',ha='left',fontsize=9)
ax.text(0,-.53,'Exceptional corner edges',color='#b45c18',ha='center',fontsize=9)
ax.text(2.2,-.53,'Cross edge',color='#784a9c',ha='right',fontsize=9)
ax.set_xlim(-2.5,2.5);ax.set_ylim(-.72,2.95);ax.set_aspect('equal');ax.axis('off')
fig.subplots_adjust(left=.01,right=.99,top=.98,bottom=.02)
fig.savefig('three_schematic.pdf',bbox_inches='tight',pad_inches=.05)
