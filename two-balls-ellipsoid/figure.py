"""Regenerate the illustration (requires matplotlib)."""
from math import sqrt
from matplotlib import pyplot as plt
from matplotlib.patches import Circle, Ellipse
from verify import enclosing

fig, axs=plt.subplots(1,2,figsize=(9,3.0),layout='constrained',gridspec_kw={'width_ratios':[1,2.1]})
for ax,d,title in zip(axs,[1.5,4.0],["Mixed contact: $d=1.5$","Two latitudes: $d=4$"]):
    R,r,n=1,.5,2
    a,b,c,kind=enclosing(n,R,r,d)
    ax.add_patch(Circle((0,0),R,facecolor="#c2dce9",edgecolor="#286385",lw=1.5))
    ax.add_patch(Circle((d,0),r,facecolor="#f2d0ae",edgecolor="#b5632b",lw=1.5))
    ax.add_patch(Ellipse((c,0),2*a,2*b,fill=False,edgecolor="#25362e",lw=1.9))
    e2=(a-b)*(a+b)
    for center,rho,sign in [(0,R,-1),(d,r,1)]:
        h=abs(center-c)
        t=min(1.,h*b*b/(rho*e2))
        x=center+sign*rho*t
        y=rho*sqrt(max(0,1-t*t))
        ax.scatter([x,x] if y>1e-10 else [x],[y,-y] if y>1e-10 else [0],c="#b73737",s=34,zorder=5)
    ax.axhline(0,color="#88928e",lw=.55,zorder=0)
    ax.scatter([0,d],[0,0],marker="+",c="#252e29",s=30,zorder=4)
    ax.set_xlim(c-a-.2,c+a+.2);ax.set_ylim(-1.45,1.45)
    ax.set_aspect("equal");ax.set_title(title,fontsize=12)
    ax.set_xlabel("Axial coordinate",fontsize=10);ax.set_yticks([-1,0,1])
    ax.spines[['top','right','left']].set_visible(False)
    ax.tick_params(length=3,labelsize=9)
fig.savefig("contacts.pdf",bbox_inches='tight')
