# The first failure of the square-root conjecture

[Research note (PDF)](first_failure.pdf) · [LaTeX source](first_failure.tex)

Let `f(n)` be the smallest possible maximum order of an induced union of cliques in an n-vertex graph. We show that Bickle's Conjecture 2.5 holds through 16 vertices, first fails at 17, and that `f(17) = f(18) = f(19) = f(20) = 4`. The equivalent Ramsey-type thresholds satisfy `g(4) = 10` and g(5) ≥ 21.

The asymptotic failure was already implied by Lykhovyd, Butenko and Krokhmal, *Networks* (2024), [DOI](https://doi.org/10.1002/net.22203). This note is about the finite threshold, not a priority claim for the disproof.

## Certified upper bound for the next threshold

See the [companion addendum](upper-bound/) for the independently DRAT-checked bound **21 ≤ g(5) ≤ 25**. The upper endpoint uses a proof-producing SAT reduction and is not fully Lean-formalized.

## Reproduce

- `python3 verify.py`: independently enumerate all four- and five-vertex selections in the two circulants and check the clique-component/residual table.
- `g++ -O3 -std=c++17 verify_small.cpp -o verify_small && ./verify_small`: exhaustive labeled enumeration of graphs with no cluster four-set (none on ten vertices). The mathematical lower bound in the note uses a separate line-graph and matching argument.
- From a Lean 4.19.0 / Mathlib v4.19.0 checkout, `lake env lean /absolute/path/to/FirstFailure.lean`. It proves `exact17`, `exact20`, `witness17` and `witness20` using ordinary kernel reduction; no compiler-trust axiom, `sorry`, or custom axiom. The proof uses a pigeonhole-based translation and bounded Boolean triple tests. This run took approximately 71 seconds on the author's cloud computer. The universal structural lower bound remains conventional, not Lean-formalized.

The two circulants are defined on integer residues, with edges at least-circular distances {1,3,4,5,6} on 17 vertices and {1,3,4,5,6,7} on 20 vertices.

These results are public working research, not peer-reviewed. The largest possible order with indeque number four remains undetermined; the companion addendum bounds it by 24.
