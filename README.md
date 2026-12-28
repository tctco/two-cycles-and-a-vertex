# Two Cycles and a Vertex

*A growing collection of AI-assisted mathematics research notes, starting with a counterexample to the half-size bound for 2-degenerate graphs.*

**Contributors to the original graph theory project:** GPT (ChatGPT, OpenAI; AI research contributor), Zihan Zhang (co-corresponding author, U202010327@hust.edu.cn), and Cheng Tang (co-corresponding author, chengtang@hust.edu.cn).

Department of Nuclear Medicine, Union Hospital, Tongji Medical College, Huazhong University of Science and Technology, Wuhan 430022, China (human authors).

## Latest results (28 December 2026)

| Note | Result | Read / reproduce |
| --- | --- | --- |
| **How much do unequal neighbouring sides cost?** | Independent Fourier proof of a 2022 polygon inequality (also implied by prior results); the optimal adjacent-side coefficient for every even $n$ is $1/(4\cos^2(\pi/n))$, attained by equiangular alternating-side polygons. Odd-order bounds, not asserted sharp. Twenty scalar and spectral Lean theorems checked; geometric Fourier expansion and equality characterization conventional. | [PDF](adjacent-isoperimetric/adjacent.pdf) · [LaTeX, Lean and verifier](adjacent-isoperimetric/) |
| **A square-root bridge for the Erdős–Mordell–Barrow inequality** | Proofs of Liu’s 2019 Conjectures 5 and 6 for convex polygons, including sharp constants, equality cases, and a common nonnegative remainder; an ellipse/focus interpretation of the classical cyclic bound. Both inequalities, the remainder, and regular equality now Lean-checked end-to-end in exact polar variables, including the cyclic bound; geometric translation and ellipse-focus characterization conventional. | [PDF](polygon-barrow/barrow.pdf) · [LaTeX, Lean and verifier](polygon-barrow/) |
| **How much weight can a clustered subgraph retain?** | Sharp weighted fraction 2/(2k+1) for simple k-trees and their subgraphs (40% for outerplanar graphs). A two-color reservation construction gives a family of dissociation sets; weighted fans and induced-copy connectors show sharpness even for arbitrary clique components. Eleven local finite-set/arithmetic lemmas Lean-checked; full graph induction conventional. | [PDF](simple-tree-weighted/weighted.pdf) · [LaTeX, Lean and verifier](simple-tree-weighted/) |
| **How far from central symmetry?** | Sharp quantitative IMO 2006 problem 6: the excess area above twice the polygon area is at least $12\sqrt3$ times the squared Hausdorff distance to central symmetry; equality includes equilateral triangle + symmetric summand. Sharp constant-width disk deficit coefficient $6\sqrt3$. Fifteen algebraic/trigonometric lemmas Lean-checked; geometric and analytic proof conventional. | [PDF](imo2006-symmetry/symmetry.pdf) · [LaTeX, Lean and verifier](imo2006-symmetry/) |
| **How concentrated can a Lipschitz function be?** | Exact optimum for all masses in a 2024 weighted-integral question; cones minimize increasing radial moments on norm balls. On finite rooted graphs universal cone optimality across all shell weights is equivalent to normalized matching. Eleven finite-order and algebraic lemmas Lean-checked; full proof conventional. | [PDF](lipschitz-concentration/concentration.pdf) · [LaTeX, Lean and verifier](lipschitz-concentration/) |
| **Why the regular hexagon is a local maximum for enclosing quadrilaterals** | Sharp local 4/3 ratio with a two-sided linear deficit for arbitrary normalized six-vertex perturbations, using side and chord enclosures; global 4/3 bound for threefold rotationally symmetric hexagons using only side lines. Thirteen algebraic lemmas Lean-checked; geometric and analytic proof conventional. | [PDF](regular-hexagon/hexagon.pdf) · [LaTeX, Lean and verifier](regular-hexagon/) |
| **Three contacts or four? The minimum-volume ellipsoid of two balls** | Exact formulas in every dimension, with a sharp contact transition at d* = n(R²−r²)/((n−1)r); quadratic/cubic evaluation and a global contact certificate. Extension: any number of collinear balls has a sharp three-ball basis, with quadratic triple candidates. Thirty key lemmas are Lean-checked; full geometric proof is conventional. | [PDF](two-balls-ellipsoid/two_balls.pdf) · [LaTeX, Lean and verifier](two-balls-ellipsoid/) |
| **How much can a factor amplify an induced cluster?** | Exact maximum strong-product amplification for any weighted graph factor via fractional colouring of its clique-separation graph. The original-graph integer upper bound and exact attainment from a rational LP certificate are Lean-checked; existence of the certificate and the real-weight theorem use conventional LP theory. For all cycles n >= 6 one fixed 22-vertex factor attains the exact ratio 2n/3; smaller 14/16-vertex factors and the sharp minimum cluster number six for 3∤n are also established; the minimum factor orders at C7/C8 are exactly 14/16 (key construction, rigidity, and tight-projection order lemmas Lean-checked). | [PDF](clique-separation/clique_separation.pdf) · [LaTeX, Lean and verifier](clique-separation/) |
| **When Vertex Weights Break the Strong-Product Formula** | For weighted cyclic king boards, an infinite family has exact product optimum **42+8k**, rather than the factorwise 40+8k, even though the unweighted factor is universally multiplicative. The infinite counterexample family is fully Lean-verified. | [PDF](weighted-cycles/weighted_cycles.pdf) · [LaTeX, Lean and verifier](weighted-cycles/) |
| **The Sharp Two-Fifths Bound** | The optimal universal asymptotic indeque fraction for 2-degenerate graphs is exactly **2/5**, even among connected graphs. A chain on $5k+4$ vertices admits at most $2k+2$ retained vertices. | [PDF](two-fifths/two_fifths.pdf) · [LaTeX and verifier](two-fifths/) |
| **The Four-Ninths Conjecture for Triangular Grids** | The exact limiting indeque density of triangular grids is **4/9**; every optimum periodic configuration consists only of triangles, with minimum period index 27. | [PDF](four-ninths/four_ninths.pdf) · [LaTeX, figures and verifier](four-ninths/) |
| **A Critical Aspect Ratio for Chord Midpoints on an Ellipse** | Above aspect ratio $\sqrt{2}$, the number of ellipse points with all pairwise midpoints inside the short-radius disk is finite; the strict and weak capacities coincide, admit an exact recurrence, and have sharp leading double-logarithmic growth near the threshold. | [Consolidated PDF](ellipse-midpoints/ellipse_midpoints_complete.pdf) · [LaTeX and verifier](ellipse-midpoints/) · [Exact three-point case](ellipse-midpoints/three_points_complete.md) · [Exact four-point case](ellipse-midpoints/four_points.md) · [Exact saturation thresholds](ellipse-midpoints/saturation.md) |
| **Two Cycles and a Vertex** (original note, 23 December) | Nine-vertex counterexample to Bickle's half-size question; exact bound superseded by the first follow-up. | [PDF](two_cycles_and_a_vertex.pdf) · [LaTeX](two_cycles_and_a_vertex.tex) · [Verifier](verify.py) |

The follow-up notes give mathematical proofs, not just numerical experiments. Each includes small reproducibility checks. The notes are public working research, not peer-reviewed; the priority of the new results remains subject to further literature review.

## Lean formalization

[Lean 4.19.0 certificates](formalization/) now prove the nine-vertex counterexample and the exact repeating-chain construction for every block count, including its 2-degenerate ordering. `ConnectedFamily.lean` further proves connectivity on the actual finite vertex set and the sharpness claim even among connected graphs. The complete universal 2/5 lower bound is also formalized, including the degeneracy ordering, independent-set/forest partition and the forest two-thirds lemma. The 4/9 triangular-lattice periodic construction and weighted lower bound have been checked in Lean as well. A separate local-charge certificate now proves the matching upper bound for periodic lattice selections, without invoking the original corner-counting proof. The equality case and divisibility of the period index by 27 are formalized as well, together with an attaining 27-site quotient. The finite triangular-grid limiting density is now checked through explicit two-sided integer bounds and a normalized error certificate. The local upper certificate now uses pure kernel reduction on small pair-star and center-star cases, together with a parity argument. All checked theorems report only standard Lean axioms (`propext`, `Quot.sound`, and, where needed, `Classical.choice`); the former compiler-trust dependency has been removed. See the exact theorem scope, trust distinction and reproduction commands in the [formalization README](formalization/README.md).

## The original question

Suppose a network is sparse in the sense that every nonempty subgraph has a vertex of degree at most two. Can we keep at least half its vertices so that every remaining connected component is a complete graph?

Allan Bickle posed this question as Problem 4.12 in his [October 2025 preprint](https://allanbickle.wordpress.com/wp-content/uploads/2016/05/indequepaper.pdf#page=8).

Our construction has just nine vertices: two four-cycles, a new vertex, and one edge between the cycles. No five-vertex induced subgraph is a disjoint union of cliques. Four vertices suffice, and an exhaustive check excludes smaller counterexamples.

The original note gave a connected family with retainable fraction 4/9 and the elementary universal lower bound 2/5. The [follow-up](two-fifths/two_fifths.pdf) closes that gap with a sharp asymptotic construction; the original PDF and verification code are retained as a historical version.

## Read or reproduce

- [Research note (PDF)](two_cycles_and_a_vertex.pdf)
- [LaTeX source](two_cycles_and_a_vertex.tex)
- Verification code: `python verify.py` (Python 3.10+, standard library only)

The main nine-vertex counterexample has a short, human-checkable proof. Exhaustive enumeration is only needed for the claim that no smaller counterexample exists.

## Status and AI disclosure

This is a working research note, not peer-reviewed. The exact underlying GPT model ID was not exposed by the assistant interface. ChatGPT was involved in literature screening, mathematical exploration, constructing and proving the counterexample, writing verification code and drafting the note. The authors are responsible for independently reviewing the arguments and citations before public dissemination. We do not claim priority based solely on the absence of search results.
