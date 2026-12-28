# A square-root bridge for the Erdős–Mordell–Barrow inequality

[Read the note (PDF)](barrow.pdf) · [LaTeX source](barrow.tex)

For a convex polygon and an interior point, Jian Liu's 2019 paper ([DOI](https://doi.org/10.3390/math7080726), Conjectures 5 and 6) asks for sharp lower bounds on sums of square roots of side lengths squared plus four times the perpendicular (or bisector) lengths squared.

This note proves both conjectures and a common nonnegative remainder. The classical Wolstenholme–Ozeki cyclic inequality supplies the upper bound on a sum of auxiliary lengths; a one-line algebraic identity turns that into the desired lower bound. Equality occurs precisely for a regular polygon and its centre. The equality configurations of the classical auxiliary bound admit an ellipse/focus description.

**Formalization update, 28 December:** both conjectures, the nonnegative remainder, equality-only and regular equality now have kernel-checked proofs in exact polar variables for all n ≥ 3. No black-box cyclic inequality is assumed: [Cyclic.lean](Cyclic.lean) proves it by a telescoping positive energy identity (related sum-of-squares identity already in Dincă 2010), and [Polar.lean](Polar.lean) derives the local geometric length comparisons, both inequalities and sharp equality. [Barrow.lean](Barrow.lean) contains the original bridge. All twelve printed axiom reports contain only standard Lean axioms. The conventional step is translating a convex polygon into polar variables using the cosine law, area and bisector formulas; convex-hull/Euclidean distance objects and the separate ellipse-focus characterization are not formalized.

**Reproduce:** from a Mathlib v4.19.0 project with Lean 4.19.0 installed, run `bash /path/to/polygon-barrow/verify_lean.sh` (compiles the three modules in a temporary directory). See [verification](verification.txt). Run `node verify.js` (10,000 random polygons, 98 regular and 500 elliptical configurations) and `node verify_cyclic.js` (5,000 signed-cycle/phase sanity tests). Compile the PDF with `pdflatex barrow.tex` twice.

Conjecture 4 follows directly from known cyclic inequalities (explicitly cited). No priority claim is made for that bound, the spectral argument, the telescoping cyclic proof, or the two square-root results: targeted searches did not locate an equivalent proof of both, but are not exhaustive. Unrefereed AI-generated working note.
