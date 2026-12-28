# The three-path vertex cover conjecture at treewidth three

**Result.** Every graph of treewidth at most three has a dissociation set of size at least `ceil(2n/5)`. Equivalently, its minimum 3-path vertex cover is at most `floor(3n/5)`. The constants are sharp even on connected 3-trees. This establishes the `k=3, omega=4` case of [Bujtás–Jakovac–Tuza, arXiv:2105.02018, Conjecture 29](https://arxiv.org/abs/2105.02018) (published in Networks 80 (2022), 63–76, DOI [10.1002/net.22079](https://doi.org/10.1002/net.22079)) and extends it to partial 3-trees.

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

Targeted searches for the conjecture, the dissociation number of 3-trees, and 3-path-cover bounds on treewidth-three graphs did not identify this exact result. Bickle's 2025 Theorem 4.6 supplies the earlier treewidth-two case. The note is not peer reviewed, and does not claim priority, settle more general parameters, or assert weighted bounds. GPT was the research and drafting contributor; the exact model identifier is not available.
