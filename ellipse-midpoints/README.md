# A Critical Aspect Ratio for Chord Midpoints on an Ellipse

Pick distinct points on an ellipse and connect every pair. How near the center can you keep every chord midpoint?

**[Consolidated paper (PDF)](ellipse_midpoints_complete.pdf) · [LaTeX source](ellipse_midpoints_complete.tex)** now combines the three- and four-point exact solutions, the strict/weak saturation theorem, finite-n threshold sequence, and double-logarithmic asymptotic proof, with a figure of the optimal small cases.

[Original asymptotic note (PDF)](ellipse_midpoints.pdf) · [Original LaTeX source](ellipse_midpoints.tex)

Inspired by [Smarandache's Open Problem 8](https://arxiv.org/pdf/1003.2153#page=10), we prove:

- If the aspect ratio `a/b` is at most `sqrt(2)`, there are arbitrarily large finite sets of distinct ellipse points whose pairwise midpoints are all strictly closer than the short semiaxis length `b` to the center.
- Above `sqrt(2)`, the largest such set is finite. Writing `epsilon = (a/b)^2 - 2`, the maximum count for either the strict or weak constraint is `4 log_3(ln(1/epsilon)) + O(1)` as epsilon decreases to zero.
- For sufficiently many points above the critical ratio, the optimal worst midpoint distance is an **unattained infimum**, not a minimum. The critical ratios converge to sqrt(2) at a doubly exponential rate.

The key is a cubic recurrence for angular coordinates near the short-axis poles. Four one-sided arcs contribute equally. The proof is elementary and does not rely on computation.

Run `python verify.py` (standard library only) for high-precision illustrative constructions. These checks are not a certification of exact finite capacities.

[December 25 addendum: exact four-point minimum and its equality case](four_points.md). The optimal configuration is the inscribed axis-aligned square (any square in the circular case). 

[December 25 addendum: exact saturation thresholds](saturation.md). For every point count, a one-dimensional greedy recurrence determines when the optimal worst midpoint distance reaches the minor semiaxis, and proves nonattainment by distinct configurations there. The strict and weak capacities coincide for every aspect ratio above `sqrt(2)`. [Exact rational grid checks](verify_saturation.mjs) can be run with Node.js. The exact general finite-n minimax function below the saturation threshold remains undetermined in these notes.

[December 25 addendum: complete three-point minimax](three_points_complete.md). For every ellipse the exact optimum is `b(a²+b²)/(a²+3b²)` with a symmetric optimal triangle. The [earlier direct proof for elongated ellipses](three_points.md) is retained as an alternative.

This AI-contributed working note has not been peer reviewed. Priority is unconfirmed; the addenda are human-readable proofs, not Lean formalizations.
