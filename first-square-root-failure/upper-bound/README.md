# A certified finite upper bound for the cluster Ramsey threshold

[Companion addendum (PDF)](threshold.pdf) · [LaTeX](threshold.tex)

We show **21 ≤ g(5) ≤ 25**, where g(5) is the smallest order guaranteeing a five-vertex induced cluster set. The order-20 example in the [original note](../) gives the lower bound. The upper bound uses a graph-theoretic reduction to independent-center neighborhood profiles and a checked propositional unsatisfiability proof. No priority claim or exact threshold is made.

## Reproduce the certified upper bound

Python 3.12 and PySAT 1.9.dev28 (CaDiCaL195) were used. The output files are deliberately generated on demand; the raw proof is large.

```sh
python -m pip install python-sat==1.9.dev28
mkdir -p certificate
python enumerate_profiles.py 25 certificate/profiles.json
python certify_upper.py 25 certificate/profiles.json certificate --conf-budget 2000000
python audit_formula.py 25 certificate/profiles.json certificate/cert_25_4.cnf
```

The two independent profile enumerations agree on 3,206 canonical profiles. The separate semantic formula audit checks all 394,502 clauses, including the truth table of every triple-definition clause and all profile-imposed edge restrictions. The second enumerator visits 855,228 recursion states. The solver returned UNSAT on the formula with 10,681 variables and 394,502 clauses, and emitted the DRAT proof. A successful solver status alone is not the certificate: verify the proof independently.

Build [DRAT-trim](https://github.com/marijnheule/drat-trim) from the pinned source revision and check:

```sh
git clone https://github.com/marijnheule/drat-trim.git
cd drat-trim
git checkout 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
gcc -D_GNU_SOURCE -std=c99 -O2 drat-trim.c -o drat-trim
cd ..
./drat-trim/drat-trim certificate/cert_25_4.cnf certificate/cert_25_4.drat
```

Expected checker result: `s VERIFIED`. The reference run checked 335,259 lemmas in the proof core, 36,768,914 resolution steps, and no RAT lemmas in that core. All commands were run on an isolated cloud CPU. The published scripts were rerun and reproduced the exact checked formula and proof bytes.

### Reference SHA-256 hashes

| Generated artifact | SHA-256 |
| --- | --- |
| profiles.json | aab64d71a121ba6d89231fae4dca06bf5c41b52ea3b0b57671b7a95f64d8e361 |
| cert_25_4.cnf | 5b1d54a11eef0b6162e8747b07494e1de0ccdb75faaffc513d8ad619d2feda31 |
| cert_25_4.drat | 3aef0951447a1a9fe873058e0bdd7d546553d8d0f45e86f62e31b713be56a4a3 |

A different solver version can produce a different valid DRAT certificate of the same formula. Always check the certificate, not just its hash. If the solver returns UNKNOWN or fails to produce a checked proof, no upper bound follows from that run.

The lower examples are Lean-checked in the original note. The upper bound is a separate certificate-checked computer-assisted proof, with a conventional graph and Boolean encoding argument; it is **not** fully Lean-formalized.
