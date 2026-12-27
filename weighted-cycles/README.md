# When Vertex Weights Break the Strong-Product Formula

[Research note (PDF)](weighted_cycles.pdf) · [LaTeX](weighted_cycles.tex) · [Lean proof](formalization/) · [Independent numerical check](verify.py)

The maximum independent union of cliques (IUC) number of a graph is the maximum number of vertices retained in a disjoint union of cliques. Its weighted analogue maximizes retained weight. The strong product allows simultaneous steps in both graph coordinates.

Every cycle whose order is a multiple of three is a universally multiplicative **unweighted** factor: its product with any graph has IUC number equal to the product of the factor numbers. In the separably weighted setting, only C3, C6 and C9 retain that universal property among these cycles.

For every integer k ≥ 0, let n = 12 + 3k, put unit weights on C7, and give the vertices 0, 4+3k, and 8+3k of Cn weight two, leaving the remaining weights one. Then:

- C7 has IUC number 4.
- The weighted Cn factor has optimal retained weight 10+2k.
- Their strong product has optimal retained weight 42+8k, versus the factorwise value 40+8k.

This infinite family is verified end-to-end in Lean on finite cyclic vertex sets, including all upper bounds and attaining selections. The positive universal classification for arbitrary real weights is a conventional proof using a published polytope theorem; it is not fully formalized in Lean. The fractional C12 point itself was already identified by Hosseinian and Butenko (2021, Section 3.1), and the cycle polytope is established prior art. The working note focuses on the actual strong-product realization and its exact optimum. Scoped literature searches found no matching family, but publication priority is not established and there has been no external peer review.

## Reproduce

With the pinned release Lean 4.19.0 (no Mathlib), enter the formalization directory and run:

```sh
lean -o P3Weighted.olean P3Weighted.lean
lean -o GeneralDual.olean GeneralDual.lean
LEAN_PATH=. lean -o GraphDual.olean GraphDual.lean
LEAN_PATH=. lean -s 65536 Witness.lean
```

The final theorem `CycleWitness.finite_family_counterexample` has the actual finite vertex sets and Boolean selection predicates. It proves all three exact optima (universal upper bounds and attaining witnesses) and the strict gap for **every** k. Its printed axioms are only `propext`, `Classical.choice`, and `Quot.sound`. No `sorry`, custom axioms, or `native_decide` are used.

Run `python verify.py` in this directory to check the separate numerical witness, cycle factor dynamic program, and dual coefficients for representative values of k. This script is a cross-check, not the proof for all k.

The note is an AI-assisted working result. The exact underlying model ID was not exposed.
