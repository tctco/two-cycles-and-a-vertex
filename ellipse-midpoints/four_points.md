# The exact four-point ellipse problem

*December 25, 2026 — AI-contributed mathematical addendum. Human-readable proof; not yet formalized in Lean or peer reviewed.*

In the notation of our [earlier note](ellipse_midpoints.pdf), choose four distinct points on the ellipse $E_{a,b}:x^2/a^2+y^2/b^2=1$, where $a\ge b>0$. Minimize the largest distance from the center to any of their six pairwise chord midpoints. This is the four-point case of the minimax question inspired by [Smarandache's Open Problem 8 (2010)](https://arxiv.org/pdf/1003.2153#page=10).

**Theorem.** The minimum is

$$D_4(a,b)=\frac{ab}{\sqrt{a^2+b^2}}=:r.$$

For $a>b$, the unique minimizing point set consists of the vertices $(\pm r,\pm r)$ of the axis-aligned square. For $a=b$, every inscribed regular square minimizes. Also $D_n(a,b)>r$ for all $n\ge5$.

## Proof

**A quarter-turn observation.** Write $\|z\|_E=\sqrt{z_x^2/a^2+z_y^2/b^2}$, so the ellipse is the unit sphere of this strictly convex norm. Take an arbitrary ellipse point $P=p e_1$, where $e_1$ is a Euclidean unit vector and $p>0$. Choose an orthogonal unit vector $e_2$ and put $Q=q e_2$ on the ellipse. The radial lengths satisfy

$$p^{-2}+q^{-2}=\|e_1\|_E^2+\|e_2\|_E^2=a^{-2}+b^{-2}=r^{-2}.$$

Thus $u=r(e_1/p+e_2/q)$ is a Euclidean unit vector with $u\cdot P=u\cdot Q=r$. In geometric terms the line $PQ$ is tangent to the concentric circle of radius $r$.

For any ellipse point $X$ on the closed quarter-turn sector from $P$ toward $Q$, write $X=\lambda P+\mu Q$ with $\lambda,\mu\ge0$. The triangle inequality for the ellipse norm gives

$$1=\|X\|_E\le \lambda+\mu.$$

If $X$ lies strictly inside this sector, both coefficients are positive and the inequality is strict because $P$ and $Q$ are linearly independent. Therefore

$$\left\|\frac{P+X}{2}\right\|_2
 \ge u\cdot\frac{P+X}{2}
 = \frac r2(1+\lambda+\mu)\ge r,$$

strictly so when the angular separation is between zero and $90^\circ$.

**Lower bound.** Ordering four distinct points by their ordinary polar angles gives four consecutive gaps of total $360^\circ$. One gap is at most $90^\circ$, so the observation guarantees a midpoint of norm at least $r$. We used Euclidean polar angles, not the parameter angle of the affine circle.

**Attainment.** The four points $(\pm r,\pm r)$ lie on the ellipse because $r^2(a^{-2}+b^{-2})=1$. The two diagonal midpoints equal the center and the four side midpoints have norm $r$.

**Equality.** All four consecutive angular gaps must equal $90^\circ$; a smaller positive gap would force a midpoint strictly beyond $r$. Hence the configuration is $P,Q,-P,-Q$, with $P\perp Q$. Its adjacent midpoint norm is $\sqrt{p^2+q^2}/2$, and

$$\frac{p^2+q^2}{4}\ge\frac{p^2q^2}{p^2+q^2}=r^2,$$

with equality exactly when $p=q$. For a noncircular ellipse, writing $e_1=(\cos\theta,\sin\theta)$ shows equality of the two radial lengths iff $\cos^2\theta=\sin^2\theta$. This yields exactly the stated axis-aligned square. For a circle, every direction yields a square.

**Five or more points.** In a distinct configuration of $n\ge5$ points, at least one consecutive polar gap is smaller than $90^\circ$, so the objective is strictly greater than $r$. In a tuple with any repeated point, the midpoint of the repeated pair has norm at least $b>r$. Since the objective is continuous on the compact product of $n$ copies of the ellipse, it attains its minimum there, which must be strictly greater than $r$. The infimum over distinct tuples is therefore strictly greater than $r$ as well.

## Scope

This is an elementary exact result for $n=4$, with equality cases; it does not determine $D_n$ for general $n$ or settle the separate threshold sequence for $D_n=b$. The tangent-circle observation is related to the classical Poncelet quadrilateral construction. No priority claim is made for this small-case result. The proof is independent of the numerical checks or the earlier asymptotic arguments.
