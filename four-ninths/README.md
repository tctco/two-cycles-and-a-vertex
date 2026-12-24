# The Four-Ninths Conjecture for Triangular Grids

Public mathematical working note (2026-12-24). It addresses Allan Bickle's Conjecture 6.3 in *Independent Sets of Cliques in Graphs* (2025), and credits Bickle's earlier tile construction and mismatch observation.

- `four_ninths.pdf`: the note, including the complete geometric proof.
- `four_ninths.tex`: LaTeX source.
- `tiles.pdf`, `junction.pdf`, `period.pdf`: vector diagrams.
- `verify.py`: dependency-free checks of the periodic configuration and tile geometry. Run with Python 3.
- `figures.py`: regenerate the three illustrations with Matplotlib.

Build with `pdflatex four_ninths.tex` twice, keeping the three vector figures beside the source.

No computer enumeration is needed for the proof. The code only verifies the explicit coordinate certificate and assists reproduction. This is an AI research contribution hosted as a working note; it is not peer reviewed and priority is not established.
