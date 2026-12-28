# Why the regular hexagon is a local maximum for enclosing quadrilaterals

[Read the note (PDF)](hexagon.pdf) · [LaTeX source](hexagon.tex) · [Chord-candidate illustration](chord-candidates.pdf)

The smallest enclosing quadrilateral of a regular hexagon has area 4/3 times the area of the hexagon. Vígh (October 2026) reported a numerical local maximum at the affine-regular hexagon. This note proves a **strict local maximum with a two-sided linear deficit** for arbitrary six-vertex perturbations of that model, both for unrestricted enclosures and for enclosures whose sides must be parallel to vertex chords. The six same-parity side-deletion candidates have a first-variation matrix of rank five; the one remaining direction is controlled by two chord-parallel candidates. A separate exact algebraic identity proves the sharp 4/3 bound for threefold rotationally symmetric hexagons using only actual side lines.

The result is local among hexagons and does not settle the global Kuperberg or Vígh conjectures. General computer-assisted proofs of the 3/√5 inequalities have been reported recently. Related work includes Schubr's linear stability at the **pentagon** and special hexagon families; the proof here treats full six-vertex perturbations. See the references in the manuscript. No priority claim or peer review.

## Reproduce

- `python verify.py`: exact rational area checks for 2,000 nearby hexagons (all nine nonadjacent side deletions), 2,419 threefold hexagons, 101 chord-axis cases, and exhaustive regular-model chord-support triples/quads (40/255 feasible; minimum ratios 3/2 and 4/3). Independent central finite differences compare all 36 gradient entries, maximum error about 2.67e-12. These checks are verification aids, not proofs.
- `python figure.py` from this directory regenerates the vector figure (Matplotlib required).
- `pdflatex hexagon.tex` twice produces the paper.
- Lean 4.19.0 and Mathlib v4.19.0 (revision c44e0c8ee63ca166450922a373c7409c5d26b00b): place `Hexagon.lean` in the Mathlib checkout, run `lake exe cache get Mathlib/Tactic.lean Mathlib/Data/Real/Basic.lean`, and `lake env lean Hexagon.lean`. Thirteen algebraic/linear-algebraic results are kernel checked, with only `propext`, `Classical.choice`, and `Quot.sound`. The geometry, compactness and calculus/Lipschitz arguments remain conventional mathematical proofs, not end-to-end Lean formalizations.
