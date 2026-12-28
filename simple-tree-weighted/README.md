# How much weight can a clustered subgraph retain?

[Read the four-page note (PDF)](weighted.pdf) · [LaTeX](weighted.tex)

For a subgraph of a **simple k-tree**, every set of nonnegative vertex weights admits an induced disjoint union of vertices and edges carrying at least 2/(2k+1) of the total weight. This is sharp even if larger clique components are allowed and the graph is a full simple k-tree. In particular, outerplanar graphs guarantee **40% of arbitrary vertex weight**, rather than the 50% known for uniform weights. A weighted fan approaches 40%.

The proof assigns each vertex two of 2k+1 colors. Every color induces a matching and isolated vertices. A reservation for each unused facet with disjoint palettes is consumed when a new vertex is attached; it creates at most one new separated facet. An overlapping facet creates at most two such facets.

**Verification scope:** a written graph-construction induction and sharpness argument; eleven local finite-set and arithmetic lemmas checked in Lean 4.19.0 / Mathlib v4.19.0 (c44e0c8ee63ca166450922a373c7409c5d26b00b), all standard axiom reports. No claim that the full theorem is formalized. Independent dependency-free checks on 800 generated simple k-trees, six exhaustive weighted fans, and 120 connector constructions. See [verification transcript](verification.txt).

Run `node verify.js`. In a Mathlib v4.19.0 project, run `lake env lean /path/to/Core.lean`. Compile the paper with `pdflatex weighted.tex` twice.

This is an unrefereed AI-generated working note. Relevant prior results and the differing definitions of fractional defective/clustered coloring are cited in the paper. Priority is not asserted.
