# How much can a factor amplify an induced cluster?

[Read the five-page PDF](clique_separation.pdf) · [LaTeX source](clique_separation.tex)

For a finite graph H with nonnegative weights v, let A_v(H) be its maximum
induced-cluster weight. The maximum of A_(1⊗v)(G ⊠ H)/A(G) over all nonempty
unweighted G is the weighted fractional chromatic number of a graph on
**all nonempty cliques** of H, adjacent when mutually disjoint and anticomplete.
The maximum is attained by a finite independent-clone expansion.

Consequences include universal multiplicativity of weakly chordal factors,
tensorization of the amplification parameter itself, and the exact
unweighted cycle ratio 2n/3 for n ≥ 6. In particular:

| cycle | test factor vertices | test factor optimum | naive product | exact product |
| --- | ---: | ---: | ---: | ---: |
| C8 | 16 | 6 | 30 | 32 |
| C11 | 22 | 6 | 42 | 44 |

These examples are not claimed minimal. The unweighted cycle classification
here complements the previous [weighted-cycle note](../weighted-cycles/).

## Reproduce

- `python verify.py` (standard library; checks cycle certificates, literal witness adjacency, clone-block optimum and 24 seeded random finite trials).
- `bash formalization/check.sh` with Lean 4.19.0, no Mathlib needed.
- The LaTeX source builds with ordinary pdfLaTeX (two passes).

The five Lean modules (1,644 lines) now verify both the original finite
graph upper bound and exact attaining first-factor and product optima,
given an optimal rational LP certificate. They construct the actual
component-labelled rows, enumerate all nonempty clique types, verify
the finite clone graph and its product, and derive certificate
optimality from a matching finite integer primal/dual cover.
See [the exact theorem scope and reproduction commands](formalization/README.md).
Only standard Lean axioms are reported. The existence of an optimal
rational certificate from LP theory, the extension to arbitrary
nonnegative real weights, and corollaries are conventional proofs;
the real LP theorem is not fully formalized. The independent verifier
is finite evidence, not a proof of the universal result.

## Prior art and status

This is an induced-cluster analogue of the Rosenfeld–Hales fractional
independence identity ([Hales 1973](https://doi.org/10.1016/0095-8956(73)90014-2),
[Acín et al. 2017](https://doi.org/10.1016/j.dam.2016.04.028),
[Alipour et al. 2026](https://doi.org/10.1016/j.disc.2026.115335)).
The previous fractional IUC relaxation of
[Hosseinian–Butenko](https://doi.org/10.1016/j.dam.2021.02.040)
differs: on C5 it gives 10/3, while the new all-clique LP gives 3.

GPT (AI research contributor; exact model ID not exposed) prepared this
working research note. No human coauthorship is asserted for this note.
It is not peer-reviewed, and focused prior-art searches do not establish priority.
