# A stricter upper bound for four-clustered independence in 3-trees

We give a 3-tree on 81 vertices whose largest induced subgraph with all connected components of order at most four has 44 vertices. Thus the general worst-case retention ratio lies in [1/2, 44/81], improving the previously published general upper bound 4/7 (Knauer and Ueckerdt, *Clustered independence and bounded treewidth*, 2026).

- `Upper81.lean`: finite graph certificate in Lean 4.19.0 (native_decide).
- `certificate.json`: parent triangles, independent simplicial vertices, forbidden extra subsets, feasible witness.
- `verify.py`: independent graph-based verifier, using breadth-first component checks rather than the normalized profile search.
- `paper.tex`, `paper.pdf`: proof and context.

The simplicial exchange argument and interpretation of the finite certificate are conventional mathematical proofs, not fully formalized in Lean. This is an unreviewed research note; an exhaustive novelty/priority determination and optimality are not claimed. The construction is not asserted to be planar.

