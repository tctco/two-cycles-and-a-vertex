"""Reproduce the two-panel diagram (matplotlib and numpy)."""
import numpy as np
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
from pathlib import Path
T=np.array([[np.cos(i*2*np.pi/3),np.sin(i*2*np.pi/3)] for i in range(3)])
D=np.unique(np.round((T[:,None,:]-T[None,:,:]).reshape(-1,2)/2,12),axis=0)
D=D[np.linalg.norm(D,axis=1)>1e-8]
D=D[np.argsort(np.arctan2(D[:,1],D[:,0]))]
fig,axs=plt.subplots(1,2,figsize=(8,3.05),gridspec_kw={'width_ratios':[1,1.52]})
ax=axs[0]; ax.add_patch(Polygon(D,fc='#75B4CB',ec='#286A87',alpha=.38,lw=2)); ax.add_patch(Polygon(T,fc='#F4B574',ec='#AD592C',alpha=.55,lw=2))
ax.scatter([0],[0],s=13,color='#343434'); ax.set_aspect('equal'); ax.set(xlim=(-1.12,1.18),ylim=(-1.1,1.1),title='Triangle and central symmetral'); ax.axis('off')
ax=axs[1]; theta=np.linspace(0,2*np.pi,1001); U=np.c_[np.cos(theta),np.sin(theta)]; h=(U@T.T); g=(h.max(axis=1)+h.min(axis=1))/2
ax.plot(theta/np.pi,g,color='#AD592C',lw=2); ticks=np.arange(7)/3; ax.scatter(ticks,(-1.)**np.arange(7)*.25,s=21,color='#AD592C',zorder=3)
ax.axhline(.25,ls='--',c='#286A87',lw=.8); ax.axhline(-.25,ls='--',c='#286A87',lw=.8); ax.axhline(0,color='#b5b5b5',lw=.8)
ax.set(xlim=(0,2),ylim=(-.31,.31),ylabel='Odd support $g(\\theta)$',xlabel='Angle $\\theta/\\pi$',title='Alternating contact values'); ax.set_xticks(ticks, ['0','1/3','2/3','1','4/3','5/3','2']); ax.set_yticks([-.25,0,.25],['−1/4','0','1/4']); ax.spines[['top','right']].set_visible(False)
fig.tight_layout(); fig.savefig(Path(__file__).with_name('triangle.pdf'),bbox_inches='tight'); plt.close(fig)
