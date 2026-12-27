# Lean scope (28 December 2026, proof addendum)

Lean 4.19.0, no Mathlib. Run from this directory:

```sh
bash check.sh
```

The checker copies the ten source files to a fresh temporary directory,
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

## Dependency modules (general certificate)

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
here. The arbitrary real weight extension and structural corollaries are
conventional proofs. The cycle corollaries have the additional checked
lemmas detailed below, with the remaining graph-level arguments in the paper. The
finite Python checks complement the proofs but do not establish the
universal statements or priority.


## Constant-size cycle factors (28 December)

Four new modules (480 lines) verify essential parts of the cycle
corollaries without imposing a fixed cycle length.

- `CycleRigidity.lean`: `word_short` checks separation for a cyclic
  word formed by repeated 012 blocks and a final m-letter block for
  every m >= 7; `tight_score_no_singleton` and `tight_edge_uniform`
  prove the arithmetic equality case, including divisibility by three.
- `GraphRigidity.lean`: `no_periodic_three_cluster` rules out an
  n-periodic sequence with distinct, nonadjacent first-coordinate pairs
  at distances one and two in any graph with cluster capacity at most
  three when n is coprime to three.
- `ProductWord.lean`: constructs the actual product points, proves
  injection and adjacency iff they are opposite endpoints of the
  same selected vertical edge, and checks `witnesses_cluster`,
  `witnesses_nodup` and `witnesses_count` (exactly 4n vertices).
- `BaseCapacity.lean`: the actual finite universes and product
  coverage, hereditary finite subset check, exact cluster capacity
  six for the 14- and 16-vertex factors (both upper and lower).
  Both finite branch checks use Lean kernel `decide`, not
  `native_decide`; this takes roughly a minute.

The original-graph row-count bridge in the minimal cluster number
theorem, the fixed 22-vertex amalgamation, and the general cycle
upper ratio rely on the conventional paper proofs. The 22-vertex
factor and all explicit cycles n=6..100 also have independent Python
checks. There is no claim of priority.

## Exact factor order at C7 and C8 (28 December)

- `MinOrder.lean` (221 lines): `cover_seven` and `cover_eight`
  check the finite covering property by explicit index cases and kernel
  reduction. `no_reuse` rules out reuse of any base vertex across
  distinct edge starts under tight projection constraints.
  `tight_projection_order` proves the resulting uniform-size counting
  bound; `order_seven_or_eight` derives the sharp lower bound 2n from
  rows of size at least two. The row hypotheses follow from an attaining
  graph's product cluster by the conventional proof in the paper.

Together with the previously checked small-factor construction, the
corollary gives minimum orders 14 and 16, and the conventional
universal order interval [16, 22]. No claim is made about priority or
minimum orders at larger lengths.
