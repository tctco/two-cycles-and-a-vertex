"""Vector illustration: equal-mass single crossing and a rooted path."""
import numpy as np
import matplotlib.pyplot as plt
fig,axs=plt.subplots(1,2,figsize=(7.1,2.7),layout="constrained")
r=np.linspace(0,1,500)
v=.4+.2*r
mass=.4**2+.4*.2+.2**2/3
h=(3*mass)**(1/3)
c=np.maximum(0,h-r)
ax=axs[0]
ax.plot(r,c*c,label="cone mass density",color="#2c5e87",lw=2)
ax.plot(r,v*v,label="competitor",color="#d0782d",lw=2)
ax.fill_between(r,c*c,v*v,where=c>=v,color="#b8d3e8",alpha=.7)
ax.fill_between(r,c*c,v*v,where=c<v,color="#efd0ad",alpha=.8)
ax.axvline((h-.4)/1.2,color="gray",ls="--",lw=1)
ax.set(xlabel="radius r",ylabel="squared height",title="Equal mass, one crossing")
ax.legend(loc="upper right",fontsize=8,frameon=False)
ax.spines[['top','right']].set_visible(False)
ax=axs[1]
x=np.arange(4); g=np.array([3,2,1,0]); d=np.array([1,0,1,2]); H=1+np.sqrt(3); cone=H-d
ax.plot(x,g,'o-',label="competitor",color="#d0782d",lw=2)
ax.plot(x,cone,'o--',label="distance cone",color="#2c5e87",lw=2)
ax.set_xticks(x,["b","o (root)","a","c"])
ax.set(ylabel="height",title="Rooted path: cone can fail",ylim=(-.15,3.8))
ax.legend(loc="upper right",fontsize=8,frameon=False)
ax.spines[['top','right']].set_visible(False)
fig.savefig("comparison.pdf",bbox_inches="tight")
