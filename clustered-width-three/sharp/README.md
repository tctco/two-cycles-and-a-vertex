# Exact asymptotic 3-clustered independence density: 13/28

**Theorem.** For every integer r ≥ 0, the explicit stacked planar 3-tree G_r has 106+112r vertices and largest induced subgraph with components of size at most three of order 50+52r. Its retention ratio tends to **13/28 = 46.42857%**. The [general lower bound](../lower-bound/) proves at least 13/28 for every graph of treewidth at most three. Combined, these determine the exact asymptotic worst-case density x₃,₃ = 13/28, even within planar 3-trees. This is not a claim about all planar graphs or the exact optimum at every finite order.

The construction uses a rooted triangular-face expression with one repeatable context. It adds 112 vertices, preserves all seventeen normalized dynamic-programming states, and increases the optimum by 52. Iteration is therefore exact, not extrapolated from a finite sequence of experiments.

- [Mathematical note (PDF)](sharp.pdf)
- [LaTeX source](sharp.tex)
- [Explicit expression dictionary](sharp.json)
- [Independent Python verifier](verify.py)
- [Lean 4.19.0 certificate](Sharp.lean)

## Reproduction

Run from this directory:

```sh
python3 verify.py
lean Sharp.lean
```

The Python verifier uses the unnormalized recurrence for r=0,...,10 and separately reconstructs the graphs, verifies a simplicial exchange upper certificate and checks an induced-subgraph witness for r=0,1,2. Lean proves the normalized-profile identity, substitution and induction for arbitrary r, vertex-count formula, and arithmetic. Finite closed computations use compiler-trusted `native_decide`; graph semantics linking the recurrence to induced components remain conventional mathematical reasoning. The lower-bound certificate is proved separately in the companion note.

The prior published range was 3/7–1/2 in Knauer and Ueckerdt, *Clustered Independence and Bounded Treewidth*, EJC 33(2), P2.58 (2026), [DOI](https://doi.org/10.37236/12247). Targeted literature searches have not identified the exact constant, but priority is not established. This is a working note, not peer-reviewed.
