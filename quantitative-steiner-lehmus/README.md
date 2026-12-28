# Sharp quantitative Steiner–Lehmus inequality

The classical theorem says equal internal angle bisectors force equal opposite sides.
For unequal opposite sides a > b, the ratio (length_b − length_a)/(a − b) is
strictly between **0.8567620175555...** and **2**, with both constants optimal.
The lower factor is the square root of
(2r+1)(2r²+r+1)²/[4r(r+1)^4], where 10r³−r²−4r−1=0 and 3/4 < r < 4/5.
At fixed normalized mean k=(a+b)/(2c), the exact endpoint bounds are L(k) and U(k)
in the paper. These also explain why the extremal lower limit is a nearly
isosceles (nondegenerate) triangle.

- [Paper (PDF)](bisectors.pdf) and [LaTeX source](bisectors.tex).
- `python3 verify.py`: standard-library numerical checks on 100,000 triangles, sharpness
  sequences and 1,000 exact rational checks of the minimization derivative.
- `Bisectors.lean`: Lean 4.19.0 / Mathlib v4.19.0 (commit c44e0c8ee63ca166450922a373c7409c5d26b00b).
  In a Mathlib checkout at that tag, run `lake env lean /absolute/path/to/Bisectors.lean`.

The Lean file checks the root existence/uniqueness, exact polynomial certificate,
radical mean bounds, secant identity, strict normalized lower and upper
bounds at fixed k, and the universal strict inequality. The sides-to-bisectors
geometric formula and limiting sharpness are proved conventionally in the note.
No custom axioms, sorry or admit. This is AI-assisted working research, not
peer-reviewed. Targeted searches did not locate the same sharp constants;
the classical Steiner–Lehmus theorem itself is emphatically not new, and no
priority claim is made.
