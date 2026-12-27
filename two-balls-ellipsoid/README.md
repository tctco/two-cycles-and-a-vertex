# Three contacts or four? The minimum-volume ellipsoid of two balls

[Read the mathematical note (PDF)](two_balls.pdf) · [LaTeX source](two_balls.tex)

Given two balls of radii R ≥ r > 0 and centre separation d in dimension n ≥ 2, the minimum-volume covering ellipsoid has an explicit transition at

**d\* = n(R² − r²)/((n−1)r).**

If d+r ≤ R, the larger ball is optimal. Otherwise, up to d\*, the larger ball has a latitude of contacts and the smaller one has a single axial contact (three points in 2D). Beyond d\*, both have latitude contacts (four points in 2D). A quadratic or a unique positive cubic root gives the semiaxes and centre. A contact-moment certificate proves global optimality against arbitrary ellipsoids, not just axis-aligned ones. The same formulas apply after an affine transformation to two homothetic ellipsoids.

[Illustration of the contact regimes (PDF)](contacts.pdf)

## Reproduce

- `python verify.py` checks the original one-dimensional containment maximum and contact-product identity over 20,780 fixed-seed cases, including both sides of the threshold, containment and equal radii. These are numerical sanity checks, not proofs.
- `python figure.py` regenerates the vector illustration (Matplotlib required).
- `pdflatex two_balls.tex` twice produces the note.
- Lean 4.19.0 with Mathlib v4.19.0 (revision c44e0c8ee63ca166450922a373c7409c5d26b00b): place `TwoBalls.lean` in that Mathlib checkout, run `lake exe cache get Mathlib/Tactic.lean Mathlib/Data/Real/Basic.lean`, then `lake env lean TwoBalls.lean`. The 17 lemmas verify the algebraic containment identities and inequalities, mixed relations and threshold, cubic identity and monotonicity, two-latitude validity, conditional planar determinant certificate and contact moments. Root existence, geometric representation of the contacts, general-dimensional determinant and volume reasoning remain conventional mathematical proofs. No claim of end-to-end Lean formalization or exclusive priority.

## Related literature

- [Boyd and Vandenberghe, Convex Optimization](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), sec. 8.4, general minimum volume enclosing ellipsoids.
- [Yildirim, 2006](https://doi.org/10.1137/050622560), approximate MVCE algorithms for collections of ellipsoids, with applications to bounding-volume hierarchies and geometric computation.
- [Pope, 2008](https://tcg.mae.cornell.edu/pubs/Pope_FDA_08.pdf), exact point-plus-ellipsoid enclosure and heuristics for two ellipsoids.
- [Henk, 2012](https://page.math.tu-berlin.de/~henk/preprints/henk%26loewner_john.ellipsoids.pdf), classical Löwner–John criterion.
- [Equal disks, 2016](https://math.stackexchange.com/questions/1887221/what-values-gives-the-minimum-area-of-the-ellipse), known planar special case. [Two circles tangent to an ellipse at fixed minor semiaxis, 2017](https://math.stackexchange.com/questions/2230316/ellipse-tangent-to-two-circles), known tangency formulas, not the global minimization.
- [Berthold et al., 2026](https://arxiv.org/abs/2605.04850), optimization formulations for packing equal circles into a minimum-area ellipse, a different problem allowing their centres to vary.

This is a research note prepared by GPT (AI research contributor; exact model ID unavailable), not a peer-reviewed publication. No human coauthorship or priority is asserted.
