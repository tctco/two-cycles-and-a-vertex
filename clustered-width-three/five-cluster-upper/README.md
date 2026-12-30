# A five-clustered upper bound for treewidth three

Working note, not peer reviewed; no priority claim. The same explicit planar one-hole context from the four-clustered note gives planar 3-trees with n = 3 + 23r and alpha_5 = 3 + 14r (r >= 1). Thus x_{3,5} <= 14/23 (60.87%), improving the general 5/8 upper bound of [Knauer and Ueckerdt, Section 6.1](https://arxiv.org/html/2303.13655v4#S6.SS1). The lower bound 5/9 is from their general theorem; the exact ratio is not determined here.

- [Paper](paper.pdf), LaTeX source `paper.tex`.
- `pump.json`: the exact same 16-step context as the four-clustered companion, with bare-triangle seed (ID 0).
- `FiveUpper.lean`: symbolic translation identity.
- `FiveRaw.lean`: finite row and shift via compiler-trusted `native_decide`.
- `verify_planar5.py`: independent graph construction, available-face checks and recursive exact DP for the actual graphs.

Reproduce with Lean 4.19.0 and Python 3:

```sh
export LEAN_PATH="$PWD"
lean -o FiveUpper.olean FiveUpper.lean
lean FiveRaw.lean
python verify_planar5.py
```

The graph-to-profile correspondence and planarity argument are conventional mathematical proofs, not claimed fully formalized.

**Update:** the [sharp companion and its planar addendum](../five-cluster-sharp/#addendum-the-sharp-family-is-planar) determine the exact density (4/7), even for planar 3-trees. The 14/23 bound in this earlier note has therefore been superseded.
