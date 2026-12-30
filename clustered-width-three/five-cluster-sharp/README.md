# Sharp five-clustered independence density for treewidth three

Working note, not peer reviewed, no priority claim. The exact asymptotic infimum is 4/7. Every nonempty graph of treewidth at most 3 satisfies alpha_5 >= ceil((4n+3)/7). A family of 3-trees of order 27+7r has optimum 17+4r. This supersedes the earlier unrestricted 14/23 upper bound; that earlier construction remains relevant for planar 3-trees.

- `paper.tex`, `paper.pdf`: mathematical argument.
- `lower-inputs.tgz`: canonical shape rows and exact integer potentials used only to generate the certificate.
- `absgen5.py`, `absw5.cpp`, `genabslean.py`: generate 281/2228 lower rows and 783,990 witnesses.
- `Absolute.lean`: checks every witness and the root condition with Lean 4.19.0 `native_decide`.
- `pump5.json`, `verify_sharp.py`: explicit construction and independent exact graph DP.
- `SharpUpper.lean`, `SharpRaw.lean`: symbolic shift and finite unpruned recurrence checks.

Reproduce with Python 3 + NumPy, an AVX2-capable C++ compiler, and Lean 4.19.0:
```sh
tar xzf lower-inputs.tgz
python absgen5.py potential_4_7.json
g++ -O3 -march=native absw5.cpp -o absw5
./absw5 4 7
python genabslean.py
export LEAN_PATH="$PWD"
lean -o AbsoluteData.olean AbsoluteData.lean
lean Absolute.lean
lean -o SharpUpper.olean SharpUpper.lean
lean SharpRaw.lean
python verify_sharp.py
```
The lower checker uses raw monotone recurrences, independent of any pruning or potential discovery process. Graph semantics and the monotonic induction remain conventional mathematical proof.
