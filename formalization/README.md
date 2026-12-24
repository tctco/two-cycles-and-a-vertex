# Lean 4 formalization (24 December 2026)

These supplementary files formalize results from the [original note](../two_cycles_and_a_vertex.pdf) and its [two-fifths follow-up](../two-fifths/two_fifths.pdf). They were checked with Lean 4.19.0 (commit 6caaee842e94). They use only Lean's standard library, not Mathlib or an external solver.

## What is checked

- **Counterexample.lean:** the explicit nine-vertex, fourteen-edge graph is simple, symmetric and 2-degenerate. Every Boolean subset of its vertices is represented by a nine-bit mask. The theorem `TwoCycles.exact_counterexample` proves that an induced disjoint union of cliques retains at most four vertices and that four are attainable. The degree statement ranges over every nonempty subset. The separate minimum-order claim (no smaller counterexample) is not formalized here.
- **LowerBound.lean: the complete universal two-fifths lower bound.** The theorem `Universal.two_fifths` holds for every vertex type, Boolean symmetric loop-free adjacency, and a finite list of distinct vertices satisfying `twoDegenerate` (every nonempty induced subgraph has a vertex of degree at most two). It returns a duplicate-free list of original vertices with transitive reflexive adjacency and proves 5|S| ≥ 2|V|. The proof constructs a degeneracy ordering, greedily partitions it into an independent set and a 1-degenerate ordered graph, proves the forest two-thirds lemma by strong induction with an isolated retained star-leaf set or edge, and concludes by arithmetic.
- **LocalBlocks.lean: the sharpness construction for every k.** `SharpFamily.family_size_and_optimum` gives the order 5k+4 and exact maximum cluster size 2(k+1). `SharpFamily.finite_subset_degree_count` proves the standard degree statement on every nonempty finite distinct vertex list. The graph is represented by a finite list of five-bit selection masks with the initial z vertex excluded; the empty outside masks contribute no vertices. `SharpFamily.no_larger_rational_bound` gives an explicit k violating any proposed rational retention fraction greater than 2/5. These are arbitrary-k proofs, not checks of finitely many instances. The stronger connectedness property of the sharp family is not yet separately formalized.
- **TriangularLower.lean:** the periodic 12-of-27 vertex construction from the [four-ninths note](../four-ninths/four_ninths.pdf). Theorems `infinite_cluster` and `translated_cluster` prove transitivity of reflexive adjacency on the selected pattern and all its translates at arbitrary integer coordinates; `selected_lattice_degree` proves exactly two selected neighbors at each retained vertex; `actual_periods` proves the two periods (9,0) and (3,3). `weighted_four_ninths` proves that some translate retains at least 4/9 of the total of any finite list of nonnegative integer weights, using the identity `sum_scores`. This formalizes the lower bound, not the corner-counting upper bound or the minimum-period theorem.
- **Arithmetic.lean:** standalone arithmetic and telescoping counting lemmas.

The cluster predicate is reflexive adjacency transitivity (equivalently, the selected graph is a disjoint union of cliques). No `sorry`, `admit`, custom axioms or `native_decide` are used. Finite case checks use kernel reduction via `decide`; general statements use induction and elementary arithmetic. The reported theorem axiom dependencies are the standard Lean axioms `propext`, `Classical.choice` (in the universal bound), and `Quot.sound`. The original paper remains the human-readable mathematical explanation.

## Reproduce

Install Lean via its official toolchain manager, Elan (https://lean-lang.org/install/), then run from this directory:

```sh
lean --version
lean Counterexample.lean
lean LowerBound.lean
lean LocalBlocks.lean
lean Arithmetic.lean
lean TriangularLower.lean
```

The pinned `lean-toolchain` file selects the checked version. The first file may take about 1–2 minutes because it checks all subset masks inside Lean. All five proof-check commands must exit successfully. The `#print axioms` commands display theorem dependencies. No peer-review or priority claim is made by adding these certificates.
