# How far from central symmetry?

[Read the paper (PDF)](symmetry.pdf) · [LaTeX](symmetry.tex) · [Lean core](Symmetry.lean)

IMO 2006 Problem 6 asks us to sum the areas of the largest triangles erected on each side inside a convex polygon. The classical lower bound is twice the polygon area. This note proves the sharp refinement

\[
S(P) - 2 A(P) \ge 12\sqrt{3}\, d(P)^2,
\]

where `d(P)` is the Euclidean Hausdorff distance to the closest centrally symmetric convex body, with its center free. More generally, for the central symmetral `C=(K−K)/2`, the area gain is at least `6√3 d(K)^2`. Equality holds precisely for centrally symmetric bodies or a Minkowski sum of an equilateral triangle and a centrally symmetric compact convex set (up to translation). The proof reduces the odd part of the support function to six alternating contacts and a sine-arc minimizer. For constant-width bodies the sharp area-deficit coefficient relative to the closest same-width disk is `6√3 ≈ 10.3923`, compared with the coefficient `4` in [Groemer 1988, Corollary 1](https://doi.org/10.4153/CMB-1988-048-3).

## Reproduce

- `node verify.js` (no dependencies) checks 1,200 random convex polygons with 14,280 balanced triples on a 72-direction grid. Zero violations of the sampled bound; the minimum positive grid ratio was 22.270867, versus the target 20.784610. It calculates the area deficit from the convex hull of pairwise vertex differences. The sampled distance is only a lower bound to the exact distance. It reproduces equality for a unit-circumradius equilateral triangle (distance 0.25), 100 Minkowski sums with symmetric polygons, and explicit smooth constant-width Fourier approximants (`N=10000`, ratio 10.392496 vs sharp 10.392305). These are numerical checks, not a proof.
- `python figure.py` regenerates `triangle.pdf` using NumPy and Matplotlib.
- `pdflatex symmetry.tex` twice renders the research note.
- `Symmetry.lean` was checked in Lean 4.19.0 / Mathlib v4.19.0 (`c44e0c8ee63ca166450922a373c7409c5d26b00b`). From a Mathlib checkout, use `lake env lean /absolute/path/to/Symmetry.lean`. All 15 reported theorems use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): support-pair inequalities, balanced residuals, contact ordering, parity cancellation, interval integration identities at the pointwise algebraic level, the trigonometric cotangent-product identity, sum-of-squares inequality and its equality case, final coefficient and sharpness algebra. The analytic integration, existence of balancing contacts, support-function representation, curvature-measure argument and limiting construction use the ordinary mathematical proof in the paper. This is **not** end-to-end formalization of convex geometry.

## Prior work and status

The original IMO problem is classical, as are the difference-body and mixed-area identities. [Tressler 2010](https://mathoverflow.net/questions/34865) raises a quantitative refinement. The recent [Zwierzyński 2026](https://arxiv.org/abs/2608.11068) explicitly treats the central symmetral area gain and a sharp L² odd-support estimate (Corollary 6.2), rather than the optimal Hausdorff estimate. Also compare Groemer's constant-width stability theorem above. Targeted searches did not locate the same sharp uniform-distance coefficient and equality classification. This is a working AI-assisted note, not peer-reviewed; absence of a match does not establish priority.
