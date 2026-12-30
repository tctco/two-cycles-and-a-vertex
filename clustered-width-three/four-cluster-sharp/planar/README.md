# The planar subclass is sharp too

This companion strengthens the parent note without changing its proof for all graphs of treewidth at most three. The same 16-step one-hole context, starting from a bare triangle rather than the earlier nonplanar seed, produces stacked triangulations with n=3+23r and alpha_4=4+12r (r≥1). Consequently the asymptotic worst-case retention rate 12/23 is exact even in planar 3-trees. This is a working note, not a peer-reviewed priority claim.

- `planar.tex`, `planar.pdf`: proof of the face-insertion structure and matching density.
- `PlanarRaw.lean`: finite seed, shift equality and ten repetitions, checked using Lean 4.19.0 (native_decide).
- `verify_planar.py`: independent construction of actual insertion lists and exact DP on their face trees. It checks every insertion uses an available face, and checks r=1..10.
- `planar_seed_faces.json`: the 23 insertion triangles for r=1 (new vertices numbered 3..25).

From the parent `four-cluster-sharp` directory, run:

```sh
export LEAN_PATH="$PWD"
lean -o UpperSymbolic.olean UpperSymbolic.lean
lean -o Raw.olean Raw.lean
lean planar/PlanarRaw.lean
python planar/verify_planar.py
```

The Python verifier uses the parent `pump.json` and writes the seed face list in the current directory. The parent's symbolic shift proof applies unchanged; graph semantics and planarity induction are conventional mathematics, not fully Lean-formalized.
