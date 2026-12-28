# A finite-state certificate for the known treewidth-three dissociation bound

**Result.** Every graph of treewidth at most three has a dissociation set of size at least `ceil(2n/5)`. Equivalently, its minimum 3-path vertex cover is at most `floor(3n/5)`. The constants are sharp even on connected 3-trees. This provides an alternative computational induction proof of the `k=3, omega=4` inequality in [Bujtás–Jakovac–Tuza, arXiv:2105.02018, Conjecture 29](https://arxiv.org/abs/2105.02018) (published in Networks 80 (2022), 63–76, DOI [10.1002/net.22079](https://doi.org/10.1002/net.22079)) on partial 3-trees. **Prior-art correction (December 29, 2026):** this bound was already proved for treewidth at most three by Chappell and Pelsmajer (2013), and Knauer and Ueckerdt (2026) proved the exact dissociation bound for every treewidth. This note is a reconstruction with a particular finite certificate, not a new resolution of the conjecture.

A 3-path cover hits ordinary, not just induced, three-vertex paths; its complement consists of isolated edges and vertices. This is a more restrictive goal than arbitrary disjoint cliques. The result is unweighted.

- [Mathematical note (PDF)](width_three.pdf)
- [LaTeX](width_three.tex)
- [Finite certificate (37 rows)](profiles.json)
- [Independent checker](verify.py)
- [Optional heuristic profile discovery](discover.js)
- [Lean recurrence and induction](WidthThree.lean)
- [Optional packed-bitvector alternative closure check](BVClosure.lean)

## Reproduction

Run in this directory:

```sh
python3 verify.py
node discover.js     # optional, recreates the lower profiles
lean WidthThree.lean
lean BVClosure.lean  # optional, takes longer
```

The Python checker uses Python 3.10+ and the standard library only. It expands the 14 printed representatives to the 37 profiles, reconstructs all legal score transitions from the boundary budgets, and checks all 1,369 parallel and 50,653 introduction transitions without capping scores. It independently enumerates subsets for 336 random rooted expressions (up to 16 total vertices) and path-cube sharpness examples up to 20 vertices. It emits a local `transitions.json` with witnesses for the checked transitions. The optional discovery script starts with the zero row, forms a componentwise minimal antichain, and rounds upper scores to the appropriate congruence class modulo five (cap 10); values below −8 become minus infinity. It reproduces the same 37 rows after removing residue labels and redundant rows. This cutoff is a discovery heuristic only; the verification never caps scores.

The Lean 4.19.0 file (Std only; no Mathlib needed) defines scores in `Option Int`, with `none` representing minus infinity, proves monotonicity of the transitions, verifies the finite certificate, and proves by structural induction `WidthThree.allExpressionsNonnegative` for every expression. The finite closure checks use `native_decide`, so the axiom report includes `Lean.ofReduceBool` (Lean's compiler trust), `propext`, and `Quot.sound`. **This is not a pure kernel-reduction check**. There are no `sorry`, `admit`, or user-defined axioms. The graph-to-expression correspondence, interpretation of the transitions as graph selections and sharpness argument are conventional proofs in the note, not formalized graph-theoretic Lean statements.

The optional BVClosure file checks the same finite closure by symbolic bitvector reasoning (`bv_decide`, with compiler-trusted LRAT verification in Lean 4.19.0). Each ten-coordinate vector is packed into 80 bits, with each signed byte holding −64 for minus infinity or a finite score; finite inputs are between −8 and 6, and the operations cannot overflow or collide with −64. It does not formalize the equivalence between encodings. Its axiom reports include the built-in `Lean.ofReduceBool`. The independent Python checker does not use either Lean checker or the bitvector encoding.

## Literature and status

The initial version overlooked [Chappell and Pelsmajer, Maximum Induced Forests in Graphs of Bounded Treewidth, EJC 20(4), P8 (2013)](https://doi.org/10.37236/3826), which explicitly proves the same bound for treewidth at most three. [Knauer and Ueckerdt, Clustered Independence and Bounded Treewidth, EJC 33(2), P2.58 (2026)](https://doi.org/10.37236/12247) proves the general bound for all treewidths; their Section 6.1 also describes a closely related finite-type induction strategy for larger component-size parameters ([arXiv v4](https://arxiv.org/html/2303.13655v4#S6.SS1)). We retain the Lean-checked numerical certificate and independent checker as a reproducible alternative proof of the known special case. Originality of the proof method is not established. The note is not peer reviewed, and makes no new theorem, priority, or weighted-bound claim. GPT was the research and drafting contributor; the exact model identifier is not available.
