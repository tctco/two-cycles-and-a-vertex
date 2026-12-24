# The Sharp Two-Fifths Bound for Independent Unions of Cliques in 2-Degenerate Graphs

**Working research note, 24 December 2026.**

The note proves that the optimal universal asymptotic indeque ratio for connected 2-degenerate graphs is exactly 2/5. It constructs a chain of four-cycles plus connector vertices with 5k+4 vertices and indeque number 2k+2.

- `two_fifths.pdf` — compiled manuscript.
- `two_fifths.tex` — LaTeX source.
- Build: `pdflatex two_fifths.tex` twice.
- `verify.py` — standard-library finite-instance verification. Run `python3 verify.py` to test k=0,1,2,3.

The proofs are elementary; the verification script is not required for the theorem. This public working note builds on the [23 December note](../two_cycles_and_a_vertex.pdf). It has not been peer reviewed; priority remains subject to further literature review. The rounded lower bound is attained for orders 1, 3 and 4 modulo 5. The other residues are not settled here.
