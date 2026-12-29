# Planar 3-trees: 35/74 upper bound

**Sharp result (2026-12-30):** [The repeatable planar 3-tree construction](../sharp/) determines the exact asymptotic density **13/28 (46.43%)**, matching the general lower bound. The original note and its historical claims below remain unchanged.

**Earlier companion:** [The planar 100-vertex construction](../planar-upper-47/) improves the upper endpoint to 47/100. The interval at that stage was **13/28 to 47/100 (46.43–47.00%)**; the earlier PDF remains unchanged.

A planar 3-tree on 74 vertices has maximum 3-clustered set of order 35. An infinite 3-connected planar 3-tree family has exactly 35r retained among 74r vertices. Together with the [general lower bound](../lower-bound/), the worst-case density is between **13/28 and 35/74 (46.43–47.30%)**, including within the planar subclass. No priority or sharpness claim.

[PDF](planar_upper.pdf) · [LaTeX](planar_upper.tex) · [Gadget](gadget.json)

Reproduce with Python 3 and Lean 4.19.0:

```sh
python verify.py
lean StackedSeventyFour.lean
```

The 14 Lean checks verify local finite certificates, face insertion, witness and arithmetic; finite checks use compiler-trusted `native_decide`. The graph exchange and arbitrary-order construction arguments are conventional. The independent Python verifier checks the group incompatibilities and all 20 sample family sizes. The full graph proof is in the PDF.
