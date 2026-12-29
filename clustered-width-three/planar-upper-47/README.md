# Planar 3-trees: 47/100 upper bound

**Sharp result (2026-12-30):** [The repeatable planar 3-tree construction](../sharp/) determines the exact asymptotic density **13/28 (46.43%)**, matching the general lower bound. The original note and its historical claims below remain unchanged.

A planar 3-tree on 100 vertices has maximum 3-clustered set of order 47. An infinite 3-connected planar 3-tree family has exactly 47r retained among 100r vertices. Together with the [general lower bound](../lower-bound/), the worst-case density is between **13/28 and 47/100 (46.43–47.00%)**, including within the planar subclass. This strengthens the earlier [35/74 construction](../planar-upper/). No priority or sharpness claim.

[PDF](planar_upper_47.pdf) · [LaTeX](planar_upper_47.tex) · [Gadget](gadget.json)

Reproduce with Python 3 and Lean 4.19.0:

```sh
python verify.py
lean StackedHundred.lean
```

The certificate consists of 28 independent simplicial vertices and 19 groups of mutually incompatible choices when all 28 are retained. The 14 Lean checks verify local finite certificates, face insertion, witness and arithmetic; finite checks use compiler-trusted `native_decide`. The graph exchange and arbitrary-order construction arguments are conventional. The independent Python verifier checks the group incompatibilities and all 20 sample family sizes. The full graph proof is in the PDF.
