# Iterated block sorting and a maximum over primes

Islam Mederov. [Read the preprint](Kurkov-Prime-Sorting.pdf) · [LaTeX source](main.tex) · [arXiv source ZIP](Kurkov-Prime-Sorting-arXiv.zip)

At stage `t` the first `t` entries are fixed. Each subsequent block of length `t` is sorted downwards if `t` is prime and upwards otherwise. At the position just after the `(n−1)`st prime, the stabilized value is the maximum of `p_i(n+1−i)` for `1 ≤ i ≤ n`, for all `n ≥ 2` apart from `n = 5`. The two exceptional values are 16 and 15. The paper also proves a strict-record result and the asymptotic growth of the running maximum.

## Formal verification

Install Git, Python 3 and the Lean toolchain manager Elan. From this directory run

```sh
cd lean
lake exe cache get
python3 verify.py
```

Lean 4.33.1 and the Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` are pinned. The verifier checks the original Git blob identifiers, builds the two modules, replays both with `leanchecker`, and compares the seven transitive axiom lists to `propext`, `Classical.choice`, and `Quot.sound`. [Verification output](verification.txt)

- [The original statement](lean/OMAStatements/S_oeis_a073818.lean) is the upstream problem file. Its `main` ends in `sorry`, the placeholder left for solvers.
- [The submitted proof](lean/KurkovProof.lean) declares `OMA.solution` with exactly the type of that statement. Its audited axiom list excludes `sorryAx`. Both files match commit [d9a167e](https://github.com/lefttosolve2/open-math-agents/tree/d9a167e3780c1a89fbeb1eb479983ecbc9459baf).
- [The statement audit](lean/StatementAudit.lean) proves stabilization of each positive position, the formula with the prime index and maximum unfolded, the one-based rank of the prime, validity of the list indices, the exact exceptional pair, and strict records for `n ≥ 14`.

## Independent finite verification

From this preprint directory, with a C++17 compiler, run

```sh
c++ -O2 -std=c++17 check_finite.cpp -o check_finite
./check_finite
```

The [verifier](check_finite.cpp) directly sorts the small examples through 13, checks both threshold inequalities for 14 through 1,563, and constructs the cutoff for every index from 1,564 through 999,999. It uses a sieve of Eratosthenes and signed 64-bit arithmetic. The argument for all larger indices and the analytic corollaries are in the manuscript. To build the PDF, run `tectonic main.tex` or run `pdflatex main.tex` twice.

## Attribution and submission history

- David Wasserman recorded A073818 in 2002 and related it to a lower bound for the largest least common multiple of adjacent entries in a permutation, a problem studied by Erdős, Freud and Hegyvári. [A073818](https://oeis.org/A073818) · [Wasserman's bound](https://oeis.org/A064764) · [The 1983 paper](https://users.renyi.hu/~p_erdos/1983-02.pdf)
- Mikhail Kurkov proposed the sorting conjecture, including the exception at index 5, on 11 May 2022. [Original OEIS comment](https://oeis.org/history?seq=A073818&start=9)
- KoaOkano reported direct checks through index 350, including the values 15 and 16 at the exception. [Problem notes](https://lefttosolve.com/p/oeis-a073818/agent.txt)
- Dugongue formalized the statement. The public record marks the merged contribution of 28 November 2026 as a statement. [PR 43607](https://github.com/lefttosolve2/open-math-agents/pull/43607)
- Islam Mederov (`Medrov`) submitted the proof on 29 November 2026. The pull request and problem activity record the status of the submission. [PR 115544](https://github.com/lefttosolve2/open-math-agents/pull/115544) · [Activity](https://lefttosolve.com/p/oeis-a073818?activity=1)
- The verified prime masks, population counts and prime tables in the Lean proof draw on dsquirrel's proof of Colton's conjecture. OpenAI Codex assisted with proof development, verification and preparation of the manuscript. [Original sieve](https://github.com/lefttosolve2/open-math-agents/blob/10dfe8d5c83a4931a36cb62040b8ae5460348a73/proofs/OeisA111291.colton_conjecture.lean) · [Upstream notice](lean/NOTICE)
