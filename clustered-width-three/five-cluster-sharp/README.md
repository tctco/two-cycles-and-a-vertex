# Sharp five-clustered independence density for treewidth three

Working note, not peer reviewed, no priority claim. The exact asymptotic infimum is 4/7. Every nonempty graph of treewidth at most 3 satisfies alpha_5 >= ceil((4n+3)/7). A family of planar 3-trees of order 27+7r has optimum 17+4r. This supersedes the earlier 14/23 upper bound, even for planar 3-trees.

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

## Addendum: the sharp family is planar

The same exact construction already in `pump5.json` proves the infimum 4/7 even when restricted to planar 3-trees. This strengthens the scope of the original PDF; its lower and upper DP certificates remain unchanged.

Start with a bounding triangle, and insert each new vertex in an unused triangular face, creating three smaller faces. In the JSON grammar a `pair` places rooted structures on the distinct faces opposite vertices 0 and 1 of a four-clique; `intro` adds the remaining structure on face 2 and forgets vertex 3. A face occupied by a nonempty structure is no longer available for another such structure. Relabeling a bag maps occupied faces by the inverse permutation.

There are no parallel-root composition nodes in this witness. The only bag nodes (ID : occupied face indices) are 1 : none; 5 : 1; 10 : 0,1; 12 : 1; 16 : 0,1. Every introduction uses the identity bag permutation except node 17, whose permutation [0,1,3,2] fixes the occupied indices 0 and 1. Thus every introduction attaches its third child to the vacant face 2. Root triangle permutations only relabel the boundary, and all other child structures satisfy the same condition inductively. In particular each of the four pump steps has a single planar rooted hole, never multiple insertions on the same bounding face. This proves planarity for the seed and every iteration, not just the finitely tested graphs.

A separate graph-generation sanity check consumed each face at most once and found exactly 2n-5 unused interior faces for the seed and ten pump iterations (n = 27,34,...,97). The original independently checked alpha_5 values and the existing Lean row/shift certificates are unaffected. The new planarity argument is conventional, not a new Lean theorem. Together with the unrestricted lower bound it establishes sharpness for planar 3-trees as well; it does not assert the same bound for all planar graphs of unbounded treewidth.
