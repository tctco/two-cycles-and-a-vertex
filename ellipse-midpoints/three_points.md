# Three points on an elongated ellipse: exact minimax value

**Update:** [A complete proof for all axis ratios is now available](three_points_complete.md). This earlier proof is retained as an alternative in the elongated regime.

*December 25, 2026. AI-contributed working addendum; human-readable proof, not formally verified in Lean or peer reviewed.*

Let $D_n(a,b)$ be the minimum worst midpoint distance for distinct points on the ellipse $x^2/a^2+y^2/b^2=1$ (more generally an infimum when not attained), as in our [note on Smarandache's Open Problem 8](ellipse_midpoints.pdf). For three points, we obtain a precise value in the elongated regime.

**Theorem.** If $a/b\ge\sqrt2$, then

$$\boxed{D_3(a,b)=b\,\frac{a^2+b^2}{a^2+3b^2}.}$$

After normalizing $b=1$, set $A=a^2/b^2\ge2$ and $r=(A+1)/(A+3)$. The only minimizing sets are the two configurations related by reflection in the horizontal axis:

$$(\sqrt{A(1-r^2)},r),\quad(-\sqrt{A(1-r^2)},r),\quad(0,-1).$$

In particular, all three pairwise midpoint distances equal $r$. The same construction gives an upper bound when $1<A<2$, but the proof below does not settle that interval.

## Proof

We work with minor semiaxis 1. The displayed three points are on the ellipse. Their first pair has midpoint $(0,r)$, and each remaining midpoint has squared norm

$$\frac{A(1-r^2)+(1-r)^2}{4}=r^2,$$

using $(A+3)r=A+1$. This proves the upper bound.

Suppose some three distinct points have all midpoint norms at most $r$. Our [four-point note](four_points.md) proves that a pair making a Euclidean central angle at most $90^\circ$ has midpoint norm at least $\sqrt{A/(A+1)}$. This is strictly greater than $r$, since

$$A(A+3)^2-(A+1)^3=3A^2+6A-1>0.$$

Thus all pairwise dot products are negative. By reflecting in coordinate axes and relabeling, select two points $p,q$ on the upper half-ellipse with opposite horizontal signs. Indeed at least two of the three have the same weak sign of the vertical coordinate, and they cannot lie in the same closed quadrant. Write them as

$$p=(\sqrt A\sin t,\cos t),\qquad q=(-\sqrt A\sin u,\cos u),\qquad 0\le t,u\le\pi/2.$$

Without loss of generality order $t\ge u$. Set $\theta=(t+u)/2$, $\delta=(t-u)/2$, and define

$$C=\cos\theta,\qquad B=1+(A-1)\sin^2\delta.$$

With $m=(p+q)/2$ and $v=(p-q)/2$, direct trigonometric identities give

$$\|m\|_2^2=BC^2,\qquad \|v\|_2^2=(A+1-B)(1-C^2).$$

Write $\|z\|_E^2=z_x^2/A+z_y^2$ for the ellipse norm. We also have $\|m\|_E=C$. The midpoint hypothesis gives $C\le r/\sqrt B$. Since $\theta\le\pi/2-\delta$, we further obtain $C^2\ge\sin^2\delta=(B-1)/(A-1)$, hence

$$1\le B\le A,\qquad B(B-1)\le(A-1)r^2. \tag{1}$$

Let $w$ be the third point. The parallelogram identity and the triangle inequality in the ellipse norm yield

$$\begin{aligned}
\max(\|p+w\|_2^2,\|q+w\|_2^2)
&\ge \|v\|_2^2+\|m+w\|_2^2\\
&\ge (A+1-B)(1-C^2)+(1-C)^2\\
&=:F(C,B).
\end{aligned}$$

The second inequality holds because $\|z\|_2\ge\|z\|_E$ and $\|m+w\|_E\ge1-C$. As a function of $C\ge0$, $F(C,B)=A+2-B-2C-(A-B)C^2$ is strictly decreasing. Therefore the left-hand maximum is at least $F(r/\sqrt B,B)$.

We claim that $B< Ar^2+r$. Since $A\ge2$, $r\ge3/5$. If $B\le5/4$, then

$$Ar^2+r\ge2(3/5)^2+3/5=33/25>5/4.$$

Otherwise, (1) implies $B<1+\frac45(A-1)r^2$. But

$$Ar^2+r-\left(1+\tfrac45(A-1)r^2\right)
=\tfrac{A+4}{5}r^2+r-1
\ge\tfrac65(3/5)^2+3/5-1=4/125>0.$$

This proves the claim. Now $F(r,1)=4r^2$, and a rearrangement gives

$$F(r/\sqrt B,B)-4r^2
=\frac{B-1}{B}\left(Ar^2+\frac{2r\sqrt B}{1+\sqrt B}-B\right).$$

Because $\sqrt B\ge1$ and $B<Ar^2+r$, the parenthesis is strictly positive. Thus $F(r/\sqrt B,B)\ge4r^2$, strictly if $B>1$. At least one of the two pair midpoint norms involving $w$ is at least $r$, proving the matching lower bound.

For equality, we must have $B=1$ and $C=r$; otherwise the displayed lower bound is strict. Since $A\ge2$, this forces $\delta=0$, so $p,q$ are exactly the two symmetric displayed points, with $m=(0,r)$. Equality in $\|m+w\|_2\ge\|m+w\|_E\ge1-r$ is necessary. In particular the first inequality is equality only if the horizontal coordinate of $m+w$, and hence of $w$, is zero. The only remaining possible pole is $(0,-1)$, which attains the construction. Undoing the reflections gives the assertion about minimizing sets.

Restoring the scaling factor $b$ yields the stated formula.

## Scope and checks

This proves the full three-point minimax formula for $a/b\ge\sqrt2$ and the circle case separately follows from the classical regular-triangle bound. The intermediate eccentricity range $1<a/b<\sqrt2$ is not established by this proof. The earlier [four-point note](four_points.md) and [saturation classification](saturation.md) are distinct results. No priority or complete-general-solution claim is made.
