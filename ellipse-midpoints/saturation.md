# Exact saturation thresholds for ellipse chord midpoints

*December 25, 2026. AI-contributed working addendum; independently checked as a mathematical argument within the project, not externally peer reviewed or formally verified in Lean.*

The [earlier note](ellipse_midpoints.pdf) studies a question inspired by [Smarandache's Open Problem 8 (2010)](https://arxiv.org/pdf/1003.2153#page=10): given distinct points on an ellipse, minimize the maximum distance of any pairwise chord midpoint from the center. Here we determine exactly when this minimax distance equals the minor semiaxis. This is a threshold classification for every finite point count, not an exact formula for the minimax distance below that threshold. The separate [four-point result](four_points.md) does give such a formula for four points.

## Statement

By scaling, the minor semiaxis is 1 and the squared major semiaxis is $A>2$. Write $P_<(A)$ and $P_\le(A)$ for the maximum number of distinct ellipse points for which every pairwise midpoint has norm respectively $<1$ and $\le1$.

Set

$$T=\arcsin(1/\sqrt A),\qquad t_0=2\arctan\sqrt{A-2},\qquad k=\sqrt{A-1}.$$

For $0\le s\le t\le\pi/2$, define

$$Q_A(t,s)=\tan((t-s)/2)-k\sin((t+s)/2).$$

Define $h_A(t)=0$ if $t\le t_0$; otherwise $h_A(t)$ is the unique root of $Q_A(t,s)=0$ in $0<s<t$. For $U=T$ or $U=\pi/2$, start at $u_0=U$ and iterate $u_{i+1}=h_A(u_i)$ while $u_i>t_0$. Let $K(U)$ be one plus the index of the first $u_i\le t_0$, and put

$$M=K(T),\qquad L=K(\pi/2).$$

**Theorem.** $L\in\{M,M+1\}$, and

$$\boxed{P_<(A)=P_\le(A)=2(M+L).}$$

Consequently, for $A>2$, the infimum $D_n(\sqrt A,1)$ equals 1 if and only if $n>2(M+L)$. Whenever it equals 1, the infimum is not attained by distinct points. Otherwise it is strictly less than 1 and attained. For $A\le2$ the earlier note proves that the capacities are infinite and $D_n<1$ for each finite $n$.

## 1. The greedy count on one quadrant

Parametrize the first quadrant by $p(t)=(\sqrt A\sin t,\cos t)$. For distinct angles $0\le s<t\le\pi/2$, the squared midpoint norm is

$$\cos^2((t-s)/2)\,[1+(A-1)\sin^2((t+s)/2)].$$

The strict (respectively weak) constraint is exactly $Q_A(t,s)>0$ (respectively $\ge0$). Writing $d=(t-s)/2$, $m=(t+s)/2$, we have

$$\partial_sQ_A=-\tfrac12(\sec^2 d+k\cos m)<0.$$

For $t>0$, $Q_A(t,0)>0$ iff $t>t_0$, since $Q_A(t,0)=\sin(t/2)(\sec(t/2)-k)$. Also $Q_A(t,t)<0$ for $t>0$. This proves the root definition and shows that a strict pair requires $t>t_0$ and $s<h_A(t)$.

The positive-root branch is strictly increasing: at any feasible pair $Q_A(t,s)\ge0$ with $t>s$, we have $\tan d\ge k\sin m\ge k\sin d$, hence $\sec d\ge k$. Therefore

$$\partial_tQ_A=\tfrac12(\sec^2d-k\cos m)\ge\tfrac12(k^2-k)>0.$$

Moreover, $\partial_t^2Q_A=\tfrac12\sec^2d\tan d+\tfrac k4\sin m>0$ on the ordered domain with $t>s$. Thus increasing the larger angle preserves a feasible pair, with strictness when it is increased. The root function is continuous by uniqueness and continuity of $Q_A$, including its zero extension at $t_0$, and is strictly increasing for $t>t_0$.

For a descending strict chain $t_1>\cdots>t_j$ in $[0,U]$, comparing successively with the greedy iterates gives $t_i\le u_{i-1}$. Its size is at most $K(U)$, because no angle at or below $t_0$ can have a smaller strict partner. Conversely, the greedy sequence can be perturbed into a strict chain of length $K(U)$: choose its first angle arbitrarily close to $U$ from below, then each next angle slightly below the root for the previous one. There are finitely many steps and all preterminal greedy angles exceed $t_0$, so sufficiently small perturbations preserve those inequalities and the last angle can be chosen positive. Nonconsecutive pairs are strict by the decrease of $Q_A(t,s)$ in $s$. A singleton needs no pair. The iteration terminates because an infinite decreasing sequence of iterates above $t_0>0$ would converge, by continuity, to a positive fixed point of $h_A$, but $h_A(t)<t$ for $t>t_0$ and $h_A(t_0)=0$.

It follows that $K(U)$ is exactly the strict quadrant capacity, with a chain attainable in the open interval $(0,U)$. Also $M\le L\le M+1$: in any strict quadrant chain at most one point has horizontal coordinate $\sqrt A\sin t\ge1$, as two such points would have midpoint horizontal coordinate at least 1.

## 2. Strict capacity on the whole ellipse

A finite strict configuration can be perturbed to avoid the axes, since the pair constraints are open. At most one point per left or right half-ellipse has $|x|\ge1$. In each half, at least one of its two quadrants therefore has all angles below $T$, contributing at most $M$, while the other contributes at most $L$. This gives $P_<\le2(M+L)$.

For the lower bound, a chain of $M$ positive angles less than $T$ can be reflected across both axes to give $4M$ points. Every reflected pair is strict: if the vertical signs agree, changing the horizontal sign can only decrease the norm of the sum for unequal angles, while equal reflected angles have midpoint norm $\cos t<1$. If the vertical signs differ, the squared norm of the sum is bounded by

$$g(s,t)=A(\sin s+\sin t)^2+(\cos s-\cos t)^2\quad (0<s\le t<T).$$

Its derivative in $s$ is nonnegative, since it is
$2[(A-1)\sin s\cos s+A\sin t\cos s+\cos t\sin s]$. Thus $g(s,t)\le g(t,t)=4A\sin^2 t<4$. This proves strictness for all vertical-sign-opposite pairs as well.

If $L=M$, these $4M$ points suffice. If $L=M+1$, instead take a strict quadrant chain of length $L$. It has exactly one angle above $T$ after a sufficiently small perturbation. Increase that angle to $\pi/2$, preserving all strict pairs by the monotonicity proved above. Reflect the other $M$ angles, all between 0 and $T$, across both axes and add both major-axis poles $(\pm\sqrt A,0)$. Each pole pairs strictly with the reflected chain by the original strict pairs and the fact that switching a horizontal sign can only reduce the absolute horizontal sum. The poles pair antipodally. Thus $4M+2=2(M+L)$ points are feasible in this case.

## 3. Why weak inequalities do not allow extra points

A chain of distinct **positive** angles in $(0,U]$ satisfying the weak condition still has length at most $K(U)$. In fact each successive smaller angle is positive and at most $h_A$ of its predecessor; the greedy upper-bound argument applies because no positive smaller partner exists for an angle at or below $t_0$.

Suppose such a chain also pairs weakly with the angle zero (the minor pole) and has length $K(U)$. Its last angle must be at least $t_0$, while the last greedy iterate is at most $t_0$. Hence both equal $t_0$. All its angles must coincide with the greedy sequence, by strict monotonicity of the positive-root branch applied backward, and in particular its first angle equals $U$. Two consequences are useful:

- If this happens for $U=T$, the corresponding iterates from $\pi/2>T$ are strictly larger up to the last iterate, so $L\ge M+1$, hence $L=M+1$.
- If it happens for $U=\pi/2$, then $M=L$. For $L=1$ this is immediate. Otherwise $h_A(\pi/2)<T$, because the major pole cannot form a weak pair with any point having horizontal coordinate at least 1. Comparing the iterates starting at $T$ with those starting at $h_A(\pi/2)$ shows that $h_A^{L-2}(T)>t_0$, so $M\ge L$.

Now take a weak configuration and first remove any minor-axis poles. Split the remaining points into left and right half-ellipses, each subdivided into upper and lower quadrants, assigning its major-axis pole to exactly one quadrant. At most one point on either half has $|x|>1$; if it exists, no other point there can have $|x|\ge1$. All quadrant angles are positive when reflected into the first quadrant. Thus each half contains at most $M+L$ points, including boundary points $|x|=1$ in the inner range. This finishes the upper bound if there were no minor poles.

If a minor pole was present, reflect vertically if necessary so the north pole is present, and assign each major pole to the upper quadrant. Consider either half-ellipse. Every upper quadrant angle must pair weakly with the north pole (angle zero).

1. If all upper angles are at most $T$, there are at most $M-1$ of them, except when there are $M$ and the endpoint argument forces the first angle to be $T$. In that exception, no point on the same half can have $|x|>1$, so its lower quadrant also has at most $M$. The endpoint argument also gives $L=M+1$; the total on this half is then at most $2M=M+L-1$.
2. If an upper angle exceeds $T$, the lower quadrant has at most $M$ points. The upper quadrant has at most $L-1$, except when it has $L$ and the endpoint argument forces the major pole to be present. In that exception $M=L$. Reflecting the lower quadrant points into the upper one and adjoining the major pole gives a positive weak chain of distinct angles: all the reflected pairs are still weak, and the pole pairs are preserved. Hence the lower count is at most $L-1$ and the half contains at most $2L-1=M+L-1$.

These cases show that each half contributes at most $M+L-1$ before the removed minor poles are restored. Adding at most two minor poles yields the bound $2(M+L)$. Together with the strict construction, this proves the theorem, including at the exact transition values. In particular, one cannot simply equate strict and weak quadrant capacities: at $A=3$, both poles in a single quadrant can form a weak pair even though the strict capacity there is one.

## 4. Exact sequence for every point count

Let $A_n$ be the squared axis ratio at which $D_n(\sqrt A,1)$ first equals 1, for $n\ge5$. The theorem gives the following equations (each has a unique root in $(2,3]$):

$$\begin{array}{ll}
n=4m+1,\ 4m+2: & h_A^{m-1}(\pi/2)=t_0(A),\\
n=4m+3,\ 4m+4: & h_A^{m-1}(T(A))=t_0(A),
\end{array}\qquad m\ge1.$$

Indeed $P_<\ge4m+1$ iff $L\ge m+1$, and $P_<\ge4m+3$ iff $M\ge m+1$. These are equivalent to the corresponding left-hand iterate being strictly greater than $t_0$. For either equation the left side is continuous and nonincreasing in $A$ (increasing $A$ decreases $Q_A$ and moves its root downward, and $T$ decreases), while $t_0$ strictly increases. As $A\downarrow2$, $t_0\to0$ but any fixed finite number of positive-root iterations at $A=2$ remains positive. At $A=3$ the left side is at most $t_0=\pi/2$. This proves existence, uniqueness and the strict classification below and above each threshold.

The two alternating threshold sequences strictly interlace. At a root for $T$, the corresponding iterate from $\pi/2>T$ is strictly larger than $t_0>0$. At the next root from $\pi/2$, use $h_A(\pi/2)<T$ and the strict increase along the positive-root iterates to obtain $h_A^{m-1}(T)>h_A^m(\pi/2)=t_0$. Thus the paired thresholds decrease strictly as $n$ grows; their limit is 2 by finiteness of the capacity for every $A>2$.

Some values, given as squared axis ratios rather than axis ratios:

| $n$ | $A_n$ |
| --- | --- |
| 5, 6 | $3$ |
| 7, 8 | $1+2/\sqrt3$ |
| 9, 10 | $2+z^2$, where $z>0$ solves $z^4+4z^3+4z^2+8z-1=0$ (about 2.01375717) |
| 11, 12 | approximately 2.00022789 |
| 13, 14 | approximately 2.000000179 |

The first two follow by equating the starting angle to $t_0$. For the third, $h_A(\pi/2)=t_0$, and with $z=\sqrt{A-2}$ this yields the displayed quartic after using $\sin t_0=2z/(1+z^2)$. Its positive root is unique since the polynomial increases strictly for $z>0$. The later approximations are numerical illustrations, not certified intervals.

Below any of these thresholds, compactness of the product of ellipses supplies an attaining configuration: a repetitive tuple could not achieve a value below 1. At or above it, the weak bound rules out a distinct configuration with midpoint norms all at most 1, while clustering distinct points arbitrarily close to a minor pole approaches 1. Thus the infimum is 1 but is not attained.

## 5. Algebraic pair test and reproducibility

For $u=\tan(t/2)$, $v=\tan(s/2)$, with $0\le v<u\le1$, the pair constraint reduces to the sign of

$$ (u-v)^2(1+u^2)(1+v^2)-(A-1)(u+v)^2(1+uv)^2. $$

Both sides of the unsquared inequality are nonnegative and denominators positive, so a positive sign is equivalent to the strict constraint and a nonnegative sign to the weak constraint. The endpoints in these coordinates are $\sqrt A-\sqrt{A-1}$, $1$ and the stop threshold $\sqrt{A-2}$. One can therefore implement the recurrence using real polynomial root isolation rather than subtracting nearly equal squared midpoint norms.

Run [the exact rational grid check](verify_saturation.mjs) with Node.js. It gives lower checks on the quadrant chain lengths for seven values of $A$, together with exact bracket signs for the quartic. These are independent numerical sanity checks, not the upper-bound proof or a substitute for it.

This result includes all saturation and nonattainment questions for finite $n$; the general value of $D_n$ in the nonsaturated regime remains undetermined here. We found no matching saturation theorem in our preliminary literature search; priority is unconfirmed. No claim of a complete solution to the original open problem or of Lean formalization is made.
