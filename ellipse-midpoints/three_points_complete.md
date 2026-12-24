# The exact three-point ellipse minimax problem

*December 25, 2026. AI-contributed working note; human-readable proof, not peer reviewed or formally verified in Lean.*

For $a\ge b>0$, let $D_n(a,b)$ be the infimum of the largest distance from the ellipse center to the midpoint between any two of $n$ distinct ellipse points. This is the minimax formulation inspired by [Smarandache's Open Problem 8 (2010)](https://arxiv.org/pdf/1003.2153#page=10).

**Theorem.** For every $a\ge b>0$,

$$\boxed{D_3(a,b)=b\,\frac{a^2+b^2}{a^2+3b^2}.}$$

For a noncircular ellipse this minimum is attained by exactly two point sets, related by reflection in the major axis. One consists of a minor-axis pole and two points symmetric in the minor axis on the other side of the ellipse. For a circle the minimizers are the regular triangles.

This completes the three-point case; the [previous direct proof](three_points.md) covered the elongated regime $a/b\ge\sqrt2$. Unlike that proof, the one below uses a stationarity argument and a complex quartic to handle nearly circular ellipses too.

## 1. Construction and existence

Normalize $b=1$ and put $A=a^2/b^2$. For $A=1$, the familiar circle bound gives $D_3=1/2$, attained exactly by regular triangles: a pair has a polar gap at most $120^\circ$, and equality requires all three consecutive gaps to equal $120^\circ$.

Assume $A>1$. Write $r=(A+1)/(A+3)$. The three normalized ellipse points

$$p_1=(\sqrt{A(1-r^2)},r),\quad p_2=(-\sqrt{A(1-r^2)},r),\quad p_3=(0,-1)$$

have pairwise midpoint norms all equal to $r$. Indeed the first midpoint is $(0,r)$, and for each other pair the squared midpoint norm is

$$\frac{A(1-r^2)+(1-r)^2}{4}=r^2.$$

The identity follows from $(A+3)r=A+1$.

Since $r<1$, there is a global minimizing configuration of distinct points: minimize the continuous objective on the compact product of three ellipses, noting that any repeated point yields at least one midpoint of norm at least 1. Denote the global minimum by $R$, so $0<R\le r$. Positivity follows because three distinct points cannot have all their pair sums zero.

## 2. At a minimum, all three midpoint constraints are active

Parametrize points by $p(t)=(\sqrt A\cos t,\sin t)$. For a triple the objective squared, multiplied by 4, is the maximum of three smooth functions

$$f_{ij}(t_1,t_2,t_3)=\|p(t_i)+p(t_j)\|_2^2.$$

Call a pair active if it attains this maximum. At a local minimum, zero belongs to the convex hull of the gradients of the active functions. To see this, if zero were outside that compact convex hull, its nearest point to zero would have a strictly positive inner product with every active gradient. Moving in the opposite direction would decrease all active functions for a sufficiently small step; the inactive functions would remain below the old maximum by continuity.

A single active gradient cannot be zero at a distinct nonzero pair sum. Indeed zero derivatives in its two angular variables would mean that the sum vector is normal to the ellipse at both endpoints. Their normals would be parallel. The ellipse is given by a positive definite quadratic form, so its normal vectors are parallel only at equal or antipodal points. Equal points are excluded, and antipodal points have zero sum. Because the minimum value is positive, there cannot be only one active function.

Suppose there are exactly two active functions, say $f_{pq}$ and $f_{pw}$ in point notation, sharing $p$. Their gradients have a convex combination equal to zero with both coefficients positive, since neither is zero by the preceding observation. Taking the derivative in the angle of $q$, and then in the angle of $w$, shows that

$$q+p\ \text{is normal at }q,\qquad w+p\ \text{is normal at }w.$$

Also $q$ and $w$ lie at the same distance $2R$ from $-p$. Thus the circle centered at the ellipse point $-p$ is tangent to the ellipse at two distinct points $q,w$.

### A tangent-circle lemma

For any real circle center $(X,Y)$ and circle radius $d>0$, write $z=e^{it}$ and use $x=\sqrt A(z+z^{-1})/2$, $y=(z-z^{-1})/(2i)$. Substituting into the circle equation and multiplying by $z^2$ gives the polynomial

$$P(z)=c z^4+(-\sqrt A X+iY)z^3+\left(\frac{A+1}{2}+X^2+Y^2-d^2\right)z^2+(-\sqrt A X-iY)z+c,\qquad c=\frac{A-1}{4}>0. \tag{1}$$

An intersection corresponds to a root on the unit circle. A tangency is a multiple root: the derivative of the circle residual along the ellipse vanishes there, and $dz/dt=iz\ne0$. If two distinct ellipse points have tangencies with the same circle, there are two double roots $z_q,z_w$ with modulus 1. By (1) their product squared equals 1. Thus $z_w=\overline{z_q}$ or $z_w=-\overline{z_q}$, and their sum is real or purely imaginary. Comparing the cubic coefficient of $c(z-z_q)^2(z-z_w)^2$ to (1) shows that $X=0$ or $Y=0$.

In the two-active-pair case, the center $-p$ is itself on the ellipse, so it must be a major- or minor-axis pole.

- At a major-axis pole, squared distance from the pole to the ellipse as a function of $s=\cos t$ is $A+1+(A-1)s^2\mp2As$, which is strictly monotone on $[-1,1]$. The only stationary angular points are the two major poles and their distances are different. Two distinct tangencies of equal radius are impossible.
- At a minor-axis pole, squared distance as a function of $s=\sin t$ is $A+1-(A-1)s^2\mp2s$. This is strictly concave. Its stationary angular points are the two poles (at different distances) and possibly the two off-axis points with $s$ at its unique interior critical value. In the latter case the off-axis distance is a strict maximum and exceeds the endpoint distances. Any two distinct stationary angular points with equal distance must therefore be those off-axis maxima. Moving each of $q,w$ slightly along the ellipse decreases both active distances while keeping $p$ fixed. The inactive pair remains strictly below the old maximum by continuity, a contradiction.

This excludes exactly two active functions. Hence at any global minimum **all three squared pair sums equal $4R^2$**.

## 3. Vieta's formula supplies the sharp bound

Let $S=p_1+p_2+p_3$ for a minimizing configuration. Since all three pair sums have norm $2R$, each point $p_j$ lies on the circle of radius $2R$ centered at $S$:
$\|S-p_j\|_2=2R$.

Set $z_j=e^{it_j}$ for the three distinct ellipse points and write $U=z_1+z_2+z_3=x+iy$. In physical coordinates $S=(\sqrt A x,y)$. With $X=\sqrt A x$, $Y=y$, $d=2R$, equation (1) has the three distinct roots $z_1,z_2,z_3$. Its fourth root $z_4$, counted with multiplicity, has modulus 1 because its constant and leading coefficients are equal and the other three roots have modulus 1.

The sum of all four roots equals $4(Ax-iy)/(A-1)$. Subtracting $U$ gives

$$z_4=\alpha x-i\beta y,\qquad
\alpha=\frac{3A+1}{A-1},\quad\beta=\frac{A+3}{A-1}.$$

Since $|z_4|=1$, we obtain

$$\alpha^2 x^2+\beta^2 y^2=1. \tag{2}$$

The product of all four roots is 1. Since the first three are unit complex numbers, their pair-product sum satisfies

$$z_1z_2+z_1z_3+z_2z_3=z_1z_2z_3\,\overline U=\overline{z_4 U}.$$

Adding the pairs involving $z_4$ shows that the sum of all six root products is $2\operatorname{Re}(z_4 U)=2(\alpha x^2+\beta y^2)$. Comparing the quadratic coefficient in (1) therefore yields

$$2c(\alpha x^2+\beta y^2)=\frac{A+1}{2}+Ax^2+y^2-4R^2.$$

Using $2c\alpha=(3A+1)/2$ and $2c\beta=(A+3)/2$ simplifies this to

$$4R^2=\frac{A+1}{2}(1-x^2-y^2). \tag{3}$$

Now $\alpha>\beta>0$, since $A>1$. Equation (2) implies $x^2+y^2\le1/\beta^2$. Substitution in (3) gives

$$4R^2\ge\frac{A+1}{2}\left(1-\frac{(A-1)^2}{(A+3)^2}\right)=4\left(\frac{A+1}{A+3}\right)^2.$$

Together with the construction, this proves $R=r$ for every $A>1$.

## 4. Equality and scope

Equality in the bound from (2) forces $x=0$ and $y=\pm(A-1)/(A+3)=\pm(2r-1)$. Thus the circle center $S$ equals $(0,\pm(2r-1))$. For either sign the symmetric construction in Section 1 (or its reflection) has exactly this center and radius $2r$. Its three roots are distinct, and the fourth root given by the formula above is precisely its minor-axis pole, counted a second time. Consequently the quartic (1) for any minimizing configuration is identical to that of one of these two constructions and has exactly the same three distinct roots. This proves the equality classification.

Scaling by $b$ yields the stated theorem. In conjunction with the [four-point exact value](four_points.md), this completes $D_3$ and $D_4$ for every ellipse. The [saturation theorem](saturation.md) determines when $D_n=b$ for arbitrary $n$; the exact nonsaturated values for $n\ge5$ remain outside these results.

The proof uses only elementary stationarity, ellipse parametrization and polynomial identities. The earlier direct elongated-case proof remains available as an alternative. Prior-art searches did not reveal an identical three-point statement, but this working note does not establish priority and is not an assertion that the full original problem is solved.
