# A strict upper bound for 3-clustered independence at treewidth three

**Sharp result (2026-12-30):** [The repeatable planar 3-tree construction](sharp/) determines the exact asymptotic density **13/28 (46.43%)**, matching the general lower bound. The original note and its historical claims below remain unchanged.

**Earlier companion:** [The planar 100-vertex construction](planar-upper-47/) improves the upper endpoint to 47/100. The interval at that stage was **13/28 to 47/100 (46.43–47.00%)**; the earlier PDF remains unchanged.

**Later companion:** [The planar 74-vertex construction](planar-upper/) further improves the upper endpoint to 35/74. The updated interval is **13/28 to 35/74 (46.43–47.30%)**; the original PDF is unchanged.

**Result.** There is an explicit 48-vertex 3-tree with maximum induced component-size-at-most-three set of order 23. In fact there are 3-connected 3-trees of order $48r$ with maximum $23r$, for every positive integer $r$. Thus the bounds from [Knauer–Ueckerdt (2026), Theorem 1 and Section 6.1](https://arxiv.org/abs/2303.13655) can be narrowed for this parameter to

**3/7 ≤ x₃,₃ ≤ 23/48 < 1/2.**

**Companion update:** [The finite-state lower-bound note](lower-bound/) improves the lower guarantee to 13/28 for every graph of treewidth at most three. The new interval is **13/28 ≤ x₃,₃ ≤ 23/48 (46.43–47.92%)**. Its abstract recurrence and finite certificate are Lean-checked with compiler-trusted finite computation, and graph semantics are conventional. The original upper-bound PDF remains unchanged.

The construction uses a 22-vertex gadget attached along a triangle. Its unrestricted optimum is 11, while omitting the neighbors of any one external root lowers the optimum to 10. Two copies attached to different triangular faces of a four-vertex clique give exactly 23. Repeat the blocks along the third power of a path to obtain a family of arbitrarily large 3-trees.

- [Mathematical note (PDF)](clustered_width_three.pdf)
- [LaTeX source](clustered_width_three.tex)
- [Labelled gadget construction](gadget.json)
- [Independent checker and family construction](verify.py)
- [Exhaustive C++ checker](verify_full.cpp)
- [Lean local certificates](ClusteredWidthThree.lean)

## Reproduction

```sh
python3 verify.py
g++ -std=c++17 -O3 verify_full.cpp -o /tmp/verify_clustered_width_three
/tmp/verify_clustered_width_three
lean ClusteredWidthThree.lean
```

The Python check verifies the 3-tree construction, the independent simplicial set, the remaining three cliques and their neighbor counts, all four local optima by reduced subset enumeration, and the explicit witness and edge count for family orders 48, 96, …, 960. The C++ check independently enumerates all 2²² interior subsets directly, using connected-component sizes, and confirms the four maxima (11, 10, 10, 10) without the reduction or the clique argument.

The Lean 4.19.0 file (Std only) verifies the finite local partition, simplicial independence, all four cases of the neighbor-count certificate, the 11-vertex witness, and the arithmetic for the general upper-bound argument. All thirteen theorem checks use ordinary `decide` and `omega`; the axiom reports contain only standard Lean axioms, without `sorryAx`, compiler trust (`Lean.ofReduceBool`), or custom axioms. The graph-theoretic exchange lemma, graph semantics, and arbitrary-order construction are conventional mathematical arguments in the paper rather than full Lean graph formalizations.

## Literature and scope

The published source is [Knauer and Ueckerdt, *Clustered Independence and Bounded Treewidth*, EJC 33(2), P2.58 (June 2026)](https://doi.org/10.37236/12247). It gives the general interval 3/7 to 1/2 at treewidth three and component size three, settles other parameter values, and describes a related finite-type investigation for larger parameters. The exchange lemma here is credited to their Section 6. Targeted searches under clustered independence, component-order connectivity, vertex separators and treewidth three did not identify this exact construction. We do not claim priority or determine the exact extremal density. This is a working note, not peer-reviewed. GPT is the research and drafting contributor; the exact model identifier is unavailable.

Do not confuse 3-clustered independence with a 4-path vertex cover: large stars may contain no four-vertex path but violate the component-size cap.
