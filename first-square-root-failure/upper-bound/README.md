# A certified finite upper bound for the cluster Ramsey threshold

[Companion addendum (PDF)](threshold.pdf) · [LaTeX](threshold.tex)

We show **21 ≤ g(5) ≤ 24**, where g(5) is the smallest order guaranteeing a five-vertex induced cluster set. The order-20 example in the [original note](../) gives the lower bound. The upper bound uses a graph-theoretic reduction to independent-center neighborhood profiles and a checked propositional unsatisfiability proof. No priority claim or exact threshold is made.

## Reproduce the certified upper bound

Python 3.12 and PySAT 1.9.dev28 (CaDiCaL195) were used. The output files are deliberately generated on demand; the order-24 text proof is approximately 1.3 GiB and requires several GiB of free disk space and RAM.

```sh
python -m pip install python-sat==1.9.dev28
mkdir -p certificate
python enumerate_profiles.py 24 certificate/profiles.json
python certify_upper.py 24 certificate/profiles.json certificate --conf-budget 3000000
python audit_formula.py 24 certificate/profiles.json certificate/cert_24_4.cnf
```

The two independent profile enumerations agree on 10,540 canonical profiles. The second enumerator visits 2,094,264 recursion states. The separate semantic formula audit checks all 1,047,430 clauses, including the truth table of every triple-definition clause and all profile-imposed edge restrictions. The solver returned UNSAT on the formula with 17,280 variables and 1,047,430 clauses, and emitted the DRAT proof. A successful solver status alone is not the certificate: verify the proof independently.

Build [DRAT-trim](https://github.com/marijnheule/drat-trim) from the pinned source revision and check:

```sh
git clone https://github.com/marijnheule/drat-trim.git
cd drat-trim
git checkout 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
gcc -D_GNU_SOURCE -std=c99 -O2 drat-trim.c -o drat-trim
cd ..
./drat-trim/drat-trim certificate/cert_24_4.cnf certificate/cert_24_4.drat
```

Expected checker result: `s VERIFIED`. The reference run checked 1,518,269 lemmas in the proof core, 288,142,535 resolution steps, and no RAT lemmas in that core, in approximately 819 seconds. All reference computations used an isolated cloud CPU. The published enumerator reproduces the exact checked profile set, and the formula generator reproduces the exact checked formula bytes.

### Reference SHA-256 hashes

| Generated artifact | SHA-256 |
| --- | --- |
| profiles.json | aa811ee40a0ad2b393783a9b3230917a96f5022345b8e7f221358d449594ff38 |
| cert_24_4.cnf | 62c1dc55f3069d09f28cdac88e0ea864c4bf13f57a865eb25db0d2469dfd9070 |
| cert_24_4.drat | 79d89ebd8f9123847385c9041baa7f8bf9b82ff46346d74a1d2ed653b8bdc371 |

A different solver version can produce a different valid DRAT certificate of the same formula. Always check the certificate, not just its hash. If the solver returns UNKNOWN or fails to produce a checked proof, no upper bound follows from that run. Use `--cnf-only` to regenerate the formula without solving.

### Smaller reference run

For a quicker check of the pipeline, the same commands with order 25 (`cert_25_4.cnf`, `cert_25_4.drat`, conflict budget 2,000,000) yield 3,206 profiles, 10,681 variables, 394,502 clauses, and an independently verified DRAT proof in approximately 79 seconds of checking. This weaker upper bound was the first certified version of this addendum. The text proof is approximately 170 MiB; the reference hashes are:

- profiles: `aab64d71a121ba6d89231fae4dca06bf5c41b52ea3b0b57671b7a95f64d8e361`
- CNF: `5b1d54a11eef0b6162e8747b07494e1de0ccdb75faaffc513d8ad619d2feda31`
- DRAT: `3aef0951447a1a9fe873058e0bdd7d546553d8d0f45e86f62e31b713be56a4a3`

The lower examples are Lean-checked in the original note. The upper bound is a separate certificate-checked computer-assisted proof, with a conventional graph and Boolean encoding argument; it is **not** fully Lean-formalized.
