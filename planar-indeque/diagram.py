import os
os.environ['MPLCONFIGDIR']='/tmp/mpl-config'
import matplotlib.pyplot as plt
from facecheck import read
A=read('I|eKmcpE_')
P=[(618,802),(0,0),(1633,0),(831,1015),(690,943),(620,942),(552,1081),(0,1633),(1633,1633),(691,1013)]
F={1,2,7,8}
fig,ax=plt.subplots(figsize=(6,4.7))
for u,nb in enumerate(A):
 for v in nb:
  if v>u:
   c='#1d7880' if u in F and v in F else '#737a80'
   w=2.5 if u in F and v in F else 1.2
   ax.plot([P[u][0],P[v][0]],[P[u][1],P[v][1]],color=c,lw=w,zorder=1)
labels={0:'x',3:'y',7:'p0',1:'p1',2:'p2',8:'p3',6:'q0',5:'q1',4:'q2',9:'q3'}
offsets={0:(-15,-15),3:(18,4),7:(-18,8),1:(-15,-10),2:(15,-10),8:(15,8),6:(-15,12),5:(-17,-14),4:(15,-14),9:(13,12)}
for i,(x,y) in enumerate(P):
 ax.scatter([x],[y],s=48,facecolors=('#1d7880' if i in F else '#d1812b' if i in (0,3) else '#e4e6e8'),edgecolors='#263238',linewidths=.8,zorder=3)
 ax.annotate(labels[i],(x,y),xytext=offsets[i],textcoords='offset points',fontsize=10,color='#18252b',ha='center',va='center',zorder=4)
ax.text(816,-110,'F: facial four-cycle',ha='center',fontsize=11,color='#1d7880')
ax.axis('equal');ax.axis('off');ax.set_xlim(-170,1800);ax.set_ylim(-180,1780)
fig.savefig('gadget.pdf',bbox_inches='tight',pad_inches=.05)
