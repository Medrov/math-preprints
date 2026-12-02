# Long simultaneous runs of composite values for even powers

Islam Mederov. First posted 2 December 2026, both editions revised 3 December 2026. [Expanded preprint (13 pages)](Even-Power-Windows.pdf) · [LaTeX](main.tex) · [Short version (4 pages)](short/Even-Power-Windows-Short.pdf) · [Short LaTeX](short/main.tex)

For a fixed even degree $d$, how long can both $q+m^d$ and $qm^d+1$ stay composite as $m$ runs from 1 upwards? Write $s=\tau(d)$ for the number of divisors of $d$. For every $\varepsilon>0$ and every sufficiently large $X$, the paper proves that $X^{1-o(1)}$ prime parameters $q$ in $(X,2X]$ work simultaneously for every $m\le \log X\,(\log\log X)^{s+1-\varepsilon}$. The parameters may be taken in any fixed reduced arithmetic progression. On the shorter interval $m\le B\log X$, for fixed $B>0$, a positive proportion of the primes in the progression work for every fixed degree $d\ge2$.

The two editions share the main theorem and its corollary on irreducible binomials $T^d+a$. The expanded edition includes the positive-proportion theorem, a reproducible example for squares, and a discussion of the different quantifiers in Erdős problem 203.

## Formal verification

**Corollary 2 has a complete Lean proof.** For each fixed even degree $d\ge2$, arbitrarily large positive integers $a$ make $T^d+a$ irreducible over $\mathbb Q$ and $m^d+a$ composite at every integer
$$
0\le m\le C_d\,\frac{\log a\,(\log_2 a)^{\tau(d)+1}}{(\log_3 a)^{d+\tau(d)+4}}.
$$
Here $C_d>0$ and $\log_j$ denotes the $j$-fold iterated natural logarithm. The final declaration is `EvenPowerWindows.corollaryTwo`. The declaration immediately above it proves the strict inequality between the number of uncovered arguments and the number of reserve primes. [Final theorems](lean/CorollaryTwo.lean) · [Definitions](lean/CorollaryReduction.lean)

| Step | Proof |
| --- | --- |
| Intermediate primes | A two-residue upper sieve bounds the survivors on each progression. Summing over the cofactors of $m-1$ and $m+1$ and bounding smooth neighbors gives a uniform estimate on the whole window. [Interval sieve](lean/ReserveUpperSieve.lean) · [Middle count](lean/ReserveMiddleFinal.lean) |
| Small primes | Allowing $a\equiv0\pmod p$ makes the miss probability independent of $m$. A reciprocal-prime lower bound in fixed reduced progressions yields the exponent $\tau(d)$ in the product over primes. [Residue choices](lean/ReserveSmall.lean) · [Progression estimate](lean/ReserveMertensAP.lean) · [Product bound](lean/ReserveMertensProduct.lean) |
| Reserve | For arbitrarily large $x$, the upper dyadic interval contains at least $(\log 2)x/(16\log x)$ primes. At the chosen window length, the number of remaining arguments is strictly smaller. Distinct reserve primes finish the covering, and CRT and Eisenstein produce the coefficient. [Prime supply](lean/ReserveSupply.lean) · [Strict comparison](lean/ReserveEndBound.lean) · [Assembly](lean/ReserveAssembly.lean) |

Two other results have complete Lean proofs. The square certificate gives simultaneous compositeness of both values at every $1\le m\le4096$ for every $q>853$ in the stated class, and yields arbitrarily large prime parameters on this fixed interval. A separate construction gives a common coefficient for all positive degrees on the shorter interval $0\le m\le(\log a)/12$. The growing-window theorems for prime parameters and the comparison with McCurley have proofs in the manuscript. [Square certificate](lean/EvenPowerCover.lean) · [Logarithmic construction](lean/CorollaryLogWindow.lean)

With Git, Elan and Python 3.9 or newer installed, run the following commands from this directory.

~~~sh
cd lean
lake exe cache get
python3 verify.py
~~~

The package pins Lean 4.33.1 and Mathlib. The fixed-progression proof imports the reciprocal-prime estimates from the formalization accompanying the Erdős–Straus work of Sushaan Kandukoori, Shrikrishna Ramesh and Pranava Kumar. Its dependency is pinned separately. The verifier checks the types of both final theorems, audits the transitive axioms of the companion’s public theorems and replays the companion modules and the 52 modules imported from that dependency. [Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474) · [Erdős–Straus dependency and source credits](https://github.com/sushaan-k/erdos-straus-lean/tree/f6c99eaaca6ec7a7226a7a16bef1cd2b09e36660) · [Verification record](verification.txt)

## Reconstructing the square certificate

From the preprint directory run the [integer verifier](check_square_cover.py) with Python 3.8 or later. It only uses the standard library.

~~~sh
python3 check_square_cover.py
~~~

The program chooses the covering residues, reconstructs $R$ and $M$ by the Chinese remainder theorem, and checks both gcds at all 4,096 arguments. Of the 8,192 divisibility conditions, 1,976 remain after the intermediate primes and 52 after the small primes. The final class uses all 147 primes up to 853. The program prints both CRT integers in full. The Lean check starts from those integers and tests the divisibility conditions independently of the construction.

## Sources and manuscript build

The comparison concerns the explicit bound in McCurley's Theorem 3 for irreducible $T^d+a$ at fixed even $d$. The paper cites the sieve and prime-distribution results used in its proofs. OpenAI Codex assisted with the arguments, the manuscript and the checks. The analytic arguments and the priority of the improvement await independent expert review. [McCurley (1986)](https://doi.org/10.4153/CJM-1986-045-9) · [Thorner and Zaman, Theorem 1.1](https://arxiv.org/abs/2108.10878v2)

Build the expanded PDF with `tectonic main.tex` in this directory. Run the same command in `short/` to build the short edition. Both sources use XeTeX and select Latin Modern Roman if STIXGeneral is unavailable.
