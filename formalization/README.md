# Lean 4 formalization (24 December 2026)

These supplementary files formalize results from the [original note](../two_cycles_and_a_vertex.pdf) and its [two-fifths follow-up](../two-fifths/two_fifths.pdf). They were checked with Lean 4.19.0 (commit 6caaee842e94). They use only Lean's standard library, not Mathlib or an external solver.

## What is checked

- `Counterexample.lean`: the explicit nine-vertex, fourteen-edge graph is simple, symmetric and 2-degenerate. Every Boolean subset of its vertices is represented by a nine-bit mask; reflexive adjacency restricted to any retained cluster graph is transitive. The formal theorem `TwoCycles.exact_counterexample` proves that an induced disjoint union of cliques retains at most four vertices and that four are attainable. The degeneracy statement ranges over every nonempty subset. The separate minimum-order claim (no smaller counterexample) is not formalized here.
- `LocalBlocks.lean`: the entire repeating-chain construction of the two-fifths paper, parametrized by any number k of five-vertex extensions. `SharpFamily.family_size_and_optimum` gives the order 5k+4 and exact maximum cluster size 2(k+1) for every k. `SharpFamily.finite_subset_two_degenerate` gives a vertex with at most two possible neighbors in every nonempty finite vertex list, using the explicit ordering of the indexed chain. Thus this formalizes the sharpness construction for all k, not just small instances. The graph is represented by a finite list of five-bit selection masks with the initial z vertex excluded; the empty outside masks contribute no vertices. The cluster property is reflexive adjacency transitivity, which is equivalent to the selected graph being a disjoint union of cliques. `global_symmetric` and `global_no_loops` check the undirected simple adjacency.
- `Arithmetic.lean`: the final numerical step of the universal two-fifths lower bound, and a standalone telescoping counting lemma. The combinatorial independent-set/forest partition and forest lower bound are **not yet formalized**. The original human-readable proof remains in the PDF.

No `sorry`, `admit`, custom axioms or `native_decide` are used. Finite case checks use kernel reduction via `decide`; general statements about arbitrary block counts use induction and elementary arithmetic. The reported theorem axiom dependencies are the standard Lean `propext` and `Quot.sound`.

## Reproduce

Install Lean via its official toolchain manager, Elan (https://lean-lang.org/install/), then run from this directory:

```sh
lean --version
lean Counterexample.lean
lean LocalBlocks.lean
lean Arithmetic.lean
```

The pinned `lean-toolchain` file selects the checked version. The first file may take about 1–2 minutes because it checks all subset masks inside Lean. All three commands must exit successfully. The `#print axioms` commands at the end of each file display the theorem dependencies. No peer-review or priority claim is made by adding these certificates.
