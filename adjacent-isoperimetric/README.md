# Adjacent-side isoperimetric deficit of polygons

Let $D=\sum a_j^2-4\tan(\pi/n)A$ and $V=\sum(a_{j+1}-a_j)^2$.
A short discrete Fourier argument proves $D\ge V/(n-2)$, the 2022
adjacent-side inequality posed by Dao (with the classical triangle proof).
For even $n\ge4$, the optimal coefficient of $V$ is
$1/(4\cos^2(\pi/n))$, attained on equiangular polygons with alternating
positive side lengths. For odd $n\ge5$, separate lower and upper bounds are
given; the optimal value is not determined.

- [Working note (PDF)](adjacent.pdf) and [LaTeX source](adjacent.tex)
- [Lean core](Adjacent.lean): twenty checked theorems, including the two finite spectral inequalities and scalar
  trigonometric/algebraic steps. The Fourier expansion of the polygon,
  geometric equality characterization, and Taylor expansion are conventional
  arguments in the note, not end-to-end Lean theorems.
- [Numerical verification](verify.py), Python standard library only.

Run `python3 verify.py`. For Lean, with Lean 4.19.0 and Mathlib v4.19.0
(commit c44e0c8), run `bash verify_lean.sh /path/to/mathlib4`.

This is a non-peer-reviewed AI-assisted working note. The conjecture follows
from earlier results (in particular the recent [all-pairs bound](https://arxiv.org/abs/2611.32244));
the emphasis is on the independent adjacent-frequency proof and the even-order
sharp coefficient. No priority claim is made.
