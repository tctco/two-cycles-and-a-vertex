# Four-clustered independence: a certified universal lower bound

For every nonempty graph of treewidth at most three, the maximum number of vertices that can be retained with all induced connected components of order at most four is at least 13/25 of its vertices. Together with [the 81-vertex upper-bound certificate](../four-cluster-upper), this gives

**13/25 (52%) ≤ x₃,₄ ≤ 44/81 (54.321%).**

The source of the previous general bound is Knauer and Ueckerdt, *Clustered independence and bounded treewidth* (2026), [arXiv:2303.13655](https://arxiv.org/abs/2303.13655). We do not claim priority or sharpness; this is an unreviewed research note.

- `paper.pdf` / `paper.tex`: mathematical argument.
- `profiles.tsv`: 227 normalized lower profiles, in the fixed mask/budget coordinate order.
- `verify.cpp`: independent direct finite closure checker. Run `g++ -O3 -std=c++17 verify.cpp -o verify && ./verify profiles.tsv`.
- `FourLower.lean`: finite checks and abstract monotone induction in Lean 4.19.0 using compiler-trusted `native_decide`. The graph interpretation/minimal-counterexample reduction are conventional proofs. Run `lean FourLower.lean`.
