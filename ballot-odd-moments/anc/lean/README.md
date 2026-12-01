# Lean proof of Theorem 1.1

**Supercongruences for normalized odd moments of ballot numbers**  
Islam Mederov

For a positive integer $N$, take the successive differences of adjacent binomial coefficients in row $2N-1$, starting with 1 and ending at index $N-1$. Write $S_d(N)$ for the sum of their $d$-th powers and $C_N$ for the binomial coefficient at that last index. The paper studies the rational quotient $A_d(N)=S_d(N)/C_N$.

`BallotOdd.paper_theorem` in [BallotOddMoments.lean](BallotOddMoments.lean) proves the three assertions of Theorem 1.1.

1. For every positive odd degree `d` and every `N ≥ 1`, the quotient agrees in the rationals with an integer. The statement spells out both the finite sum and the binomial denominator.
2. For any odd prime `p` and positive `M`, the difference `A_d(pM) − A_d(M)` is divisible by `p^(λ + 3v_p(M))`, where `λ = 2` for `p = 3` and `λ = 3` for primes at least 5.
3. For any positive `n` and `r`, the exponent for the step from `n p^(r−1)` to `n p^r` is `λ + 3(r−1) + 3v_p(n)`.

`BallotOdd.at_three` states the full ternary step separately. [Audit.lean](Audit.lean) prints both statements and checks the exact cubic difference `A₃(3) − A₃(1) = 18`, which shows the exponent 2 at this prime can be sharp.

## Reproduce the verification

Install Lean's Elan toolchain manager, Git, and Python 3. From the extracted directory run the following commands in a shell.

```sh
lake exe cache get
python3 verify.py
```

The package pins Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The verifier checks the dependency revisions, compiles all ten proof modules into a new temporary directory, runs Lean's `leanchecker` on each module, and checks the transitive axiom list of five public declarations. The audited set is `propext`, `Classical.choice`, and `Quot.sound`. Python orchestrates these checks. The proof terms are checked by Lean.

With a matching prebuilt Lake project, `python3 verify.py --packages /path/to/.lake/packages` reuses its mathlib installation. For interactive work, `lake build` builds the proof library.

## Proof sources

| Files | Mathematical role |
| --- | --- |
| BallotBase, RowMoments | Weighted divisibility via Gaussian binomials, integrality of odd moments and divisibility of both weighted binomial rows |
| Ternary, Ratio | Interpolation of the unit factorial, including the cubic correction at 3, and relative scaling of the central binomial coefficient |
| Multiple, UnitShell, ShellSum | Contributions at multiples of the prime and between successive multiples, followed by block summation |
| PowerExpansion, Normalize | Binomial expansion and telescoping, exact division by the central coefficient and passage to prime-power towers |
| BallotOddMoments, Audit | The manuscript theorem, its ternary specialization and the axiom audit |

BallotBase extracts and exposes selected supporting results from Mederov's accepted fifth-power proof. The modules for arbitrary degrees and the ternary estimates extend that development. The earlier fifth- and seventh-power proofs are available at pinned revisions. [A361889](https://github.com/lefttosolve2/open-math-agents/blob/ec453d6c49ad116efb557223222ebc7b6e6bae2e/proofs/oeis-a361889.lean) · [A361892](https://github.com/lefttosolve2/open-math-agents/blob/a323fef4f816c13d0dc2f0013b463735ffe6ec30/proofs/oeis-a361892.lean)

The Gaussian-binomial development builds on work by Tomek Czajecki. The factorial-splitting helpers build on work by Epoch Research adapted by Wentao Li and Matt Gaiser. The corresponding notices and provenance are retained in BallotBase. [A361888](https://github.com/lefttosolve2/open-math-agents/blob/10dfe8d5c83a4931a36cb62040b8ae5460348a73/proofs/oeis-a361888.lean) · [A003162](https://github.com/lefttosolve2/open-math-agents/blob/10dfe8d5c83a4931a36cb62040b8ae5460348a73/proofs/oeis-a003162.lean)

OpenAI Codex assisted with the formalization and its verification.
