# Lean 4 formalization (24 December 2026)

These supplementary files formalize results from the [original note](../two_cycles_and_a_vertex.pdf) and its [two-fifths follow-up](../two-fifths/two_fifths.pdf). They were checked with Lean 4.19.0 (commit 6caaee842e94). They use Lean's standard library, not Mathlib. The earlier files use kernel reduction and induction; the triangular upper certificate uses the standard `bv_decide` SAT/LRAT proof-checking infrastructure.

## What is checked

- **Counterexample.lean:** the explicit nine-vertex, fourteen-edge graph is simple, symmetric and 2-degenerate. Every Boolean subset of its vertices is represented by a nine-bit mask. The theorem `TwoCycles.exact_counterexample` proves that an induced disjoint union of cliques retains at most four vertices and that four are attainable. The degree statement ranges over every nonempty subset. The separate minimum-order claim (no smaller counterexample) is not formalized here.
- **LowerBound.lean: the complete universal two-fifths lower bound.** The theorem `Universal.two_fifths` holds for every vertex type, Boolean symmetric loop-free adjacency, and a finite list of distinct vertices satisfying `twoDegenerate` (every nonempty induced subgraph has a vertex of degree at most two). It returns a duplicate-free list of original vertices with transitive reflexive adjacency and proves 5|S| ≥ 2|V|. The proof constructs a degeneracy ordering, greedily partitions it into an independent set and a 1-degenerate ordered graph, proves the forest two-thirds lemma by strong induction with an isolated retained star-leaf set or edge, and concludes by arithmetic.
- **LocalBlocks.lean: the sharpness construction for every k.** `SharpFamily.family_size_and_optimum` gives the order 5k+4 and exact maximum cluster size 2(k+1). `SharpFamily.finite_subset_degree_count` proves the standard degree statement on every nonempty finite distinct vertex list. The graph is represented by a finite list of five-bit selection masks with the initial z vertex excluded; the empty outside masks contribute no vertices. `SharpFamily.no_larger_rational_bound` gives an explicit k violating any proposed rational retention fraction greater than 2/5. These are arbitrary-k proofs, not checks of finitely many instances. The stronger connectedness property of the sharp family is not yet separately formalized.
- **TriangularLower.lean:** the periodic 12-of-27 vertex construction from the [four-ninths note](../four-ninths/four_ninths.pdf). Theorems `infinite_cluster` and `translated_cluster` prove transitivity of reflexive adjacency on the selected pattern and all its translates at arbitrary integer coordinates; `selected_lattice_degree` proves exactly two selected neighbors at each retained vertex; `actual_periods` proves the two periods (9,0) and (3,3). `weighted_four_ninths` proves that some translate retains at least 4/9 of the total of any finite list of nonnegative integer weights, using the identity `sum_scores`. This formalizes the lower bound.
- **TriangularUpper.lean:** a separate computer-checkable proof of the matching periodic upper bound. `local_nat` proves the integer charge inequality on every radius-two 19-site configuration with no induced three-vertex path; `mask_valid` checks all geometric incidences for the actual integer triangular lattice, and the six `move` lemmas identify incoming and outgoing charges under lattice translations. `periodic_upper` sums the charge inequality over any finite list of period-quotient sites whose six translations permute the list and whose lifted colors obey those translations. `periodic_density` proves 9|S| ≤ 4n in that representation. This is a different proof from the original geometric corner argument. The finite-domain approximation remains in the human-readable note, not formalized here.
- **TriangularPeriod.lean:** completes the periodic equality case and minimum period. `star_table` checks the six elementary-triangle roles at the center for every 7-bit star using pure kernel `decide`. The demand bound forces each retained site in an optimum quotient to belong to exactly one elementary triangle (`periodic_equality_triangle_roles`). Three role counts per face orientation agree by translation, so the number of retained sites is divisible by 3. Together with density 4/9 this implies the period index is divisible by 27 (`periodic_index_multiple_27`). `witness_periodic_27` supplies the attaining 27-site quotient using the existing construction in `TriangularLower.lean`: its lifted coloring is a cluster graph, its six translations are permutations, and the density is exactly 4/9. The divisibility/equality theorems inherit the upper file's `Lean.ofReduceBool` dependency; the 27-site witness does not.
- **Arithmetic.lean:** standalone arithmetic and telescoping counting lemmas.

The cluster predicate is reflexive adjacency transitivity (equivalently, the selected graph is a disjoint union of cliques). No `sorry`, `admit`, custom axioms or `native_decide` are used. The earlier files' finite case checks use kernel reduction via `decide`; general statements use induction and elementary arithmetic. The triangular upper file uses `bv_decide` to check a SAT solver's LRAT certificate and reports an additional standard dependency `Lean.ofReduceBool`. As documented in Lean 4.19's `Init/Core.lean`, this trusts the Lean compiler/interpreter, so we do not describe that file as compiler-independent kernel reduction. Otherwise the reported dependencies are `propext`, `Classical.choice`, and `Quot.sound`. The original paper remains a separate human-readable mathematical proof.

## Local-charge certificate for the periodic upper bound

Number the bits of a seven-site star starting with the central vertex (bit 0); bits 1–6 describe the neighbors in counterclockwise order starting in the direction of the neighbor receiving a charge. Let \(p\) be the encoded star and identify reflected orientations around the first ray. Assign the integer transfer \(f(p)\) by the following table, with all unlisted values zero:

| Canonical star mask | 1 | 5 | 9 | 13 | 17 | 25 | 76 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Transfer | 6 | 6 | 9 | 6 | 2 | 9 | -3 |

The Lean file uses the nonnegative weight \(g=f+3\) and defines demand 60 at a selected isolated vertex, 56 at a selected vertex of selected degree one, 54 at other selected vertices, and 0 at unselected vertices. For each site, demand plus the six incoming weights is at most 24 plus the six outgoing weights. There are 87 forbidden induced paths on the 19-site radius-two neighborhood; of all 524,288 masks, 23,360 satisfy the constraints. The independent Python verifier below checks each one exactly and finds minimum slack zero. The table was discovered using linear programming, but checking it uses integer arithmetic only. Over a periodic quotient every incoming transfer cancels with an outgoing transfer. Consequently, counting singleton and two-vertex clique components by N1 and N2 in a periodic selection gives 27|S| + 3N1 + 2N2 ≤ 12n. In particular 4/9 is an upper bound and attaining it requires every selected component to be a triangle. The verified demand-sum theorem is the finite algebraic statement underlying this interpretation. The relevant open problem is Bickle's Conjecture 6.3, credited in the [four-ninths note](../four-ninths/four_ninths.pdf); no priority claim for this alternative certificate is made.

## Reproduce

Install Lean via its official toolchain manager, Elan (https://lean-lang.org/install/), then run from this directory:

```sh
lean --version
lean Counterexample.lean
lean LowerBound.lean
lean LocalBlocks.lean
lean Arithmetic.lean
lean -o TriangularLower.olean TriangularLower.lean
lean -o TriangularUpper.olean TriangularUpper.lean
LEAN_PATH=. lean TriangularPeriod.lean
python verify_triangular_upper.py
```

The pinned `lean-toolchain` file selects the checked version. The first file may take about 1–2 minutes because it checks all subset masks inside Lean. All seven proof-check commands must exit successfully. The `#print axioms` commands display theorem dependencies. No peer-review or priority claim is made by adding these certificates.
