# Lean scope (27 December 2026, proof addendum)

Lean 4.19.0, no Mathlib. Run from this directory:

```sh
bash check.sh
```

The checker copies the five source files to a fresh temporary directory,
compiles their dependencies and checks the final theorems. All printed
axiom lists contain only standard Lean axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

## Final graph-level statements

- `IntegerMain.lean`: `Separation.rational_certificate_upper`.
  For finite first and second graph vertex lists with no duplicate
  vertices, a simple symmetric adjacency on the first factor, arbitrary
  nonnegative integer weights, and an actual P3-free product selection,
  the score satisfies the denominator-cleared LP ratio upper bound.
  The first factor's capacity is stated in terms of actual P3-free
  sublists of its finite vertex universe.
- `IntegerMain.lean`: `Separation.rational_certificate_attainment`.
  Given the same rational LP certificate on the second factor, constructs
  an explicit nonempty finite unweighted first graph. Both its exact
  induced-cluster maximum and its product's exact weighted cluster maximum
  are proved directly in the original graph model.
- `IntegerMain.lean`: `Separation.rational_optimum_from_cover`.
  A finite feasible integer load vector with a tight stable set, a
  finite collection of stable-set cover masks with nonnegative integer
  multiplicities, and matching denominator-cleared objective values
  imply the required rational LP optimality certificate. The proof
  does not assume weak or strong LP duality as an axiom.

The formal vertex model is finite lists with pairwise distinct entries.
Subsets are represented by ordered sublists; arbitrary distinct selected
lists can be canonicalized without changing their score. Strong
adjacency is defined by unequal ordered pairs and closed adjacency in
both coordinates. Cluster sets are defined by the absence of induced
three-vertex paths. Clique types are *all* nonempty cliques, obtained
from sublists of the second factor's vertex list. No abstract row or
fibre hypotheses occur in the final graph-level statements.

## Dependency modules

- `Separation.lean`: original integer combinatorial projection and
  false-twin expansion mechanism (historical core).
- `GraphRows.lean`: actual P3-free product graph to canonical labelled
  rows, all-clique enumeration, exact objective and projection.
- `GraphWitness.lean`: actual finite clone factor, factor optimum and
  product witness with exact score.
- `GraphFinite.lean`: finite-universe upper bound and canonical selection.
- `IntegerMain.lean`: frozen graph-level upper, exact attainment and
  finite primal/dual optimality certificate theorems listed above.

**Boundary:** This is an end-to-end graph-level *integer certificate*
theorem. The existence of a rational optimal LP certificate for every
finite graph and integer objective is a conventional consequence of
finite rational linear programming and strong duality, not formalized
here. The paper's arbitrary real weight extension and subsequent
structural and cycle corollaries are also conventional proofs. The
finite Python checks complement the proofs but do not establish the
universal statements or priority.
