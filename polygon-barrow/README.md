# A square-root bridge for the Erdős–Mordell–Barrow inequality

[Read the three-page note (PDF)](barrow.pdf) · [LaTeX source](barrow.tex)

For a convex polygon and an interior point, Jian Liu's 2019 paper ([DOI](https://doi.org/10.3390/math7080726), Conjectures 5 and 6) asks for sharp lower bounds on sums of square roots of side lengths squared plus four times the perpendicular (or bisector) lengths squared.

This note proves both conjectures and a common nonnegative remainder. The classical Wolstenholme–Ozeki cyclic inequality supplies the upper bound on a sum of auxiliary lengths; a one-line algebraic identity turns that into the desired lower bound. Equality occurs precisely for a regular polygon and its centre. The equality configurations of the classical auxiliary bound admit an ellipse/focus description.

**Verification scope:** six Lean 4.19/Mathlib v4.19.0 lemmas (scalar bridge and upper bound, finite sum remainder, equality gap, harmonic-geometric comparison and equality) with standard axioms only. Geometry and spectral proof are conventional written proofs, not fully Lean-formalized. The independent JS script checks 10,000 random convex polygons, 98 regular polygons and 500 elliptical configurations.

Run `node verify.js`. In a Mathlib v4.19 project run `lake env lean /path/to/Barrow.lean`. See [verification](verification.txt). Compile the PDF with `pdflatex barrow.tex` twice.

Conjecture 4 follows directly from known cyclic inequalities (explicitly cited). No priority claim is made for that bound, the spectral argument, or the two square-root results: targeted searches did not locate an equivalent proof of both, but are not exhaustive. Unrefereed AI-generated working note.
