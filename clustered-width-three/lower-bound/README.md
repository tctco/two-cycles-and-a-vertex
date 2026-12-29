# Lower bound companion: 13/28 for 3-clustered independence

**Sharp result (2026-12-30):** [The repeatable planar 3-tree construction](../sharp/) determines the exact asymptotic density **13/28 (46.43%)**, matching the general lower bound. The original note and its historical claims below remain unchanged.

**Earlier companion:** [The planar 100-vertex construction](../planar-upper-47/) improves the upper endpoint to 47/100. The interval at that stage was **13/28 to 47/100 (46.43–47.00%)**; the earlier PDF remains unchanged.

**Later companion:** [The planar 74-vertex construction](../planar-upper/) further improves the upper endpoint to 35/74. The updated interval is **13/28 to 35/74 (46.43–47.30%)**; the original PDF is unchanged.

**Result.** Every graph on n vertices with treewidth at most three has a 3-clustered set (each induced connected component has at most three vertices) of order at least 13n/28. Together with the [48-vertex upper-bound construction](../), this narrows the worst-case density to **46.43–47.92%**. The benchmark general interval was 3/7–1/2 (Knauer–Ueckerdt, EJC 2026, [DOI](https://doi.org/10.37236/12247)). This is working research, not peer-reviewed; the exact density and priority are not established.

[Read the paper](lower_bound.pdf) · [LaTeX](lower_bound.tex)

## Reproduction

Run in this directory (C++17, Python 3.10+ and Lean 4.19.0):

```sh
g++ -O3 -std=c++17 cert.cpp -o /tmp/cluster-cert
/tmp/cluster-cert
g++ -O3 -std=c++17 witness.cpp -o /tmp/cluster-witness
/tmp/cluster-witness
python generate.py
python witness_patch.py
cat base Generated.fast end.witness > regenerated.lean
cmp regenerated.lean Witness.lean
lean Witness.lean
```

The discovery and direct verification report 234 lower profiles; 54,756 parallel possibilities (1,059 full checks) and 12,812,904 introduction possibilities (26,471 full checks). `profiles.tsv` stores the 234 rows; `par-wit.txt` and `intro-wit.txt` store witness indices as two hex digits per transition, including 234 for a good transition. The verified cutoff skips the remaining transitions by a symbolic arithmetic argument. The algorithm is a finite invariant proof for arbitrary rooted expressions, not a sampled graph-size check. The Lean file checks the recurrence's monotonicity, flooring, finite certificate closure, and abstract induction. The graph-to-expression correspondence is conventional mathematics in the paper. Finite checks use compiler-trusted `native_decide`; no claim of a kernel-only computation.
