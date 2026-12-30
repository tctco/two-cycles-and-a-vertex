# Sharp four-clustered independence density for treewidth three

Working note (not peer reviewed). For every graph of treewidth at most 3, at least 12/23 of the vertices can be retained so that each induced connected component has at most 4 vertices. A family of 3-trees of orders 37+23r has optimum 21+12r, proving the asymptotic constant is exactly 12/23. No priority claim. **Update:** the [planar companion](planar/) proves the same sharp density for planar 3-trees using a bare-triangle seed and the same context.

**Finite-order supplement (31 December):** [sharp additive correction](finite-size.pdf): for every nonempty graph, alpha_4 >= ceil((12n+8)/23), with equality at n=7. The extra root check and seven-vertex example are in `RootSharp.lean`.

## Files and reproduction

- `paper.tex`, `paper.pdf`: mathematical argument, including graph-to-profile translation and monotonic induction.
- `lower-inputs.tgz`: ordered profile potential discovery data (two text files). These are **only inputs to generating the finite certificate**, not trusted mathematical claims.
- `absgen.py`, `absw.cpp`, `genabslean.py`: generate the 229/1400 lower rows and 425,482 indexed witnesses, then encode them for Lean.
- `Absolute.lean`: exhaustively validates all closure witnesses, zero row and root conditions from the generated data. The finite checker uses `native_decide` (compiler-trusted), no custom axiom or `sorry`.
- `pump.json`, `verify_upper.py`: independent exact unpruned Python evaluation of the explicit seed and one-hole context.
- `UpperSymbolic.lean`, `Raw.lean`: symbolic shift identity (kernel-checked) and finite raw seed/pump equality (compiler-trusted `native_decide`). The correspondence between graph and dynamic program is conventional mathematics.

Run from this directory, using Python 3 + NumPy, an AVX2-capable C++ compiler, and Lean 4.19.0:

```sh
tar -xzf lower-inputs.tgz
python absgen.py
g++ -O3 -march=native absw.cpp -o absw
./absw
python genabslean.py
export LEAN_PATH="$PWD"
lean -o AbsoluteData.olean AbsoluteData.lean
lean Absolute.lean
lean RootSharp.lean
lean -o UpperSymbolic.olean UpperSymbolic.lean
lean Raw.lean
python verify_upper.py
```

The lower checker directly tests the witness rows against raw monotone recurrences. It does not rely on correctness of any heuristic pruning or LP optimizer. All proof-certificate conditions must pass; failure to generate a certificate is not evidence of the theorem.
