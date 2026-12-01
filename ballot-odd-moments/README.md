# Supercongruences for normalized odd moments of ballot numbers

Islam Mederov. [Read the preprint](Ballot-Odd-Moments.pdf) · [LaTeX source](main.tex)

For every positive odd degree the paper proves integrality of the normalized ballot moment and a supercongruence for every odd prime, with the exponent at 3 given separately. The [Lean project](anc/lean/README.md) includes all ten proof modules, a pinned toolchain and a verification script. These sources and the author PDF reproduce the version prepared for arXiv.

Install Git, Python 3 and the Lean toolchain manager Elan. From this directory run

```sh
python3 anc/verify.py
cd anc/lean
lake exe cache get
python3 verify.py
```

The verifier rebuilds each proof module and replays its proof terms with Lean's kernel checker. The audit includes `BallotOdd.paper_theorem`, the separate theorem at 3, the prime-power tower and the exact exceptional-prime sharpness example. The Lean project README credits the proofs from which the supporting lemmas were drawn. [Verification output](verification.txt)

The [single-file edition](single-file/BallotOddMomentsProof.lean) collects the same proof modules and their credits. In a project with the pinned Mathlib it can be checked with `lake env lean BallotOddMomentsProof.lean`.

To build the manuscript, run `tectonic main.tex` or run `pdflatex main.tex` twice.
