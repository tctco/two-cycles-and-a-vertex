# How concentrated can a Lipschitz function be? Exact cones and a graph matching criterion

[Read the note (PDF)](concentration.pdf) · [LaTeX source](concentration.tex) · [Illustration](comparison.pdf)

A 2024 MathOverflow question asked for the order of the maximum ratio of ordinary and distance-weighted squared mass of a 1-Lipschitz function on [-1,1]. The existing answer gives the asymptotic order. The exact optimizer at every mass is the symmetric tent `(h-|x|)_+`, with height determined by the prescribed mass. In particular for squared L2 norm t² ≤ 2/3 and γ>0 the exact ratio is

**(γ+2)(γ+3)/6 · (2/(3t²))^(γ/3).**

For larger mass the height is (1+sqrt(2t²−1/3))/2 and the note gives the exact elementary integral formula.

More generally, on norm balls with p≥1, the corresponding cones simultaneously maximize centered-ball mass and minimize all increasing radial weighted Lp moments. On any finite rooted connected graph, universal cone optimality across all positive shell weights is equivalent to the classical normalized matching property between successive distance shells. A four-vertex rooted path shows that cone optimality can fail without this property. The iff statement quantifies over all shell weightings, not one fixed weighting.

The single-crossing idea has precedents in sharp cone inequalities (Li–Mederski–Zeng, arXiv:2612.13361); here radial Lp averaging directly preserves radial moments. The normalized matching property/coupling equivalence is classical. See full citations and distinctions in the paper. No historical priority claim or peer review.

## Reproduce

- `python verify.py`: enumerate 26,704 connected labeled six-vertex graphs rooted at 0, of which 8,704 satisfy normalized matching and 18,000 have explicit obstructions. All constructed witnesses improve cost, exactly for p=1 and numerically for p=2, with positive shell weights and strictly increasing cost. Additional 2,000 asymmetric sampled functions and 35 moment checks are numerical verifications, not proofs.
- `python figure.py` from this directory regenerates the vector illustration (Matplotlib required).
- `pdflatex concentration.tex` twice compiles the note.
- Lean 4.19.0 with Mathlib v4.19.0 (revision c44e0c8ee63ca166450922a373c7409c5d26b00b): place `Concentration.lean` in the Mathlib checkout; run `lake exe cache get Mathlib/Tactic.lean Mathlib/Data/Real/Basic.lean` then `lake env lean Concentration.lean`. Eleven algebraic/finite-order lemmas are kernel checked using only standard axioms (propext, Classical.choice, Quot.sound). Continuous integration, radial averaging, graph coupling, and the general-p implicit differentiation argument remain conventional mathematical proofs, not end-to-end Lean formalizations.
