# Exact clustered independence ratios at bounded treewidth

**Working research note, 30 December 2026.** [PDF](paper.pdf) · [LaTeX](paper.tex)

For fixed positive integers k and c, let x(k,c) be the infimum of the fraction retained in a largest induced subgraph with all connected components of order at most c, over graphs of treewidth at most k.

This note proves that x(k,c) is rational and effectively computable. The exact finite optimization uses normalized boundary shapes, discards conditional entries whose loss exceeds the selected boundary size, and optimizes a linear potential over the resulting grammar. The proof includes both directions, so the LP returns the exact ratio in principle. This is a termination result, not a practical complexity bound.

## Reproducible checks

- [Grammar.lean](Grammar.lean): general arbitrary-arity, integer-scaled potential criterion in both directions. Lean 4.19.0, pure kernel, no custom axioms or sorry/admit. The iff theorem uses propext, Classical.choice and Quot.sound.
- [Example23.lean](Example23.lean): independently evaluates all transitions of the 129-state (k,c)=(2,3) certificate, verifies reachability, root potential, and the sparse upper dual. Compiler-trusted native_decide checks use Lean.ofReduceBool; not a full graph-semantics formalization.
- [test.py](test.py): small-case prototype, Python 3 + NumPy/SciPy. HiGHS proposes an LP solution; primal and dual certificates are checked with exact Python fractions. Run without Python's -O flag. The prototype stops above 1,000 states and is not an efficient solver for arbitrary parameters.
- [verify_graph.py](verify_graph.py): independent direct graph enumeration against ordinary and clipped DPs on 360 small expressions for (2,3), (2,4), and (3,4).

```sh
lean Grammar.lean
lean Example23.lean
python verify_graph.py
python test.py 2 3
python test.py 2 4
```

| k | c | Shapes | Transition rules | Exact ratio |
|---|---|---:|---:|---:|
| 2 | 3 | 129 | 25,026 | 5/9 |
| 2 | 4 | 377 | 213,382 | 8/13 |

Both numerical values are already in [Knauer and Ueckerdt, 2026](https://arxiv.org/abs/2303.13655); they validate the method, rather than establish new constants. The note relates its finite state construction to [finite integer index](https://arxiv.org/abs/2104.09950) and the [de Fluiter property](https://arxiv.org/abs/1806.01667). The graph interpretation, clipping proof and rational LP theorem are conventional arguments, with the integer-scaled abstract criterion and an explicit example Lean-checked.

Related results: [three-cluster sharp ratio](../sharp), [four-cluster lower bound](../four-cluster-lower), [four-cluster upper bound](../four-cluster-upper). The exact value of x(3,4) has not yet been computed by this implementation.

AI-assisted research note, not peer-reviewed; priority is not established.
