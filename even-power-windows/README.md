# Long simultaneous runs of composite values for even powers

Islam Mederov. First posted 2 December 2026, expanded edition revised 3 December 2026. [Expanded preprint (13 pages)](Even-Power-Windows.pdf) · [LaTeX](main.tex) · [Short version (4 pages)](short/Even-Power-Windows-Short.pdf) · [Short LaTeX](short/main.tex)

For a fixed even degree $d$, how long can both $q+m^d$ and $qm^d+1$ stay composite as $m$ runs from 1 upwards? Write $s=\tau(d)$ for the number of divisors of $d$. For every $\varepsilon>0$ and every sufficiently large $X$, the paper proves that $X^{1-o(1)}$ prime parameters $q$ in $(X,2X]$ work simultaneously for every $m\le \log X\,(\log\log X)^{s+1-\varepsilon}$. The parameters may be taken in any fixed reduced arithmetic progression. On the shorter interval $m\le B\log X$, for fixed $B>0$, a positive proportion of the primes in the progression work for every fixed degree $d\ge2$.

The two editions share the main theorem and its corollary on irreducible binomials $T^d+a$. The expanded edition includes the positive-proportion theorem, a reproducible example for squares, and a discussion of the different quantifiers in Erdős problem 203.

## Formal verification

The [Lean companion](lean/EvenPowerCover.lean) checks the local congruence for even powers and the transfer of divisors from one representative to its entire residue class. For the explicit modulus $M$ and residue $R$ in section 9 it proves that both values are composite for **every** $q>853$ congruent to $R\bmod M$ and **every** $1\le m\le4096$. It also proves that there are arbitrarily large prime parameters for this fixed interval. The long-interval asymptotics for prime parameters, the positive-proportion theorem and the comparison with McCurley are proved in the manuscripts.

Section 11 gives a second unconditional result with a complete Lean proof. For arbitrarily large $a$, the same coefficient works for **all positive degrees** $d$: the binomial is irreducible and its values are composite for every integer $0\le m\le (\log a)/12$. The proof uses $N=\prod_{p\le H}p$ and $a=N(2N+3)$, so that $a+1=(N+1)(2N+1)$. [Construction and theorem](lean/CorollaryLogWindow.lean)

### Progress on the longer interval in Corollary 2

| Part of the argument | Checked in Lean |
| --- | --- |
| Intermediate primes | The two affine roots give exactly $2^{\omega(r)}$ classes for a squarefree modulus under the determinant and unit conditions. The weighted Selberg denominator retains at least half its mass after truncation. [Affine roots](lean/CorollaryAffineRoots.lean) · [Truncation](lean/CorollarySieve.lean) |
| Smooth neighbors | Rankin's inequality and a bound for its Euler product give the stated seventh power saving, with explicit constants and cutoff. [Rankin estimate](lean/CorollaryRankin.lean) |
| Small primes | The size of the power image and both local hit fractions are exact. Averaging over the finite choices gives one assignment with at most the mean number of missed labels. For squares the full small-prime miss product satisfies a one-sided bound of order $1/(\log y)^2$. [Power residues](lean/CorollaryPowerImage.lean) · [Averaging](lean/CorollaryAverage.lean) · [Square product](lean/CorollarySquareProduct.lean) |
| Final construction | Distinct reserve primes complete the covering. CRT adjoins the residue 2 modulo 4, Eisenstein gives irreducibility over the rationals, and the logarithmic comparison transfers the interval length from the modulus to the coefficient. [Reserve primes](lean/CorollaryCover.lean) · [Algebra](lean/CorollaryAlgebra.lean) · [Scale comparison](lean/CorollaryScale.lean) |

The declaration `corollaryTwo_of_reserve` proves the exact printed consequence **assuming** `ReserveOutnumbersSurvivors d`. That premise asks for small and intermediate residues for which fewer arguments survive than there are reserve primes, at the full interval length of Corollary 2. The remaining formal work includes the uniform interval upper sieve for the pairs of large prime factors, summation over their cofactors, and the small-prime estimates with the argument's prime divisors excluded. For general even degrees the reciprocal-prime estimate in fixed progressions used to obtain the coefficient $\tau(d)$ also remains to be supplied. [Exact statement and reduction](lean/CorollaryReduction.lean)

With Git, Elan and Python 3 installed, run the following commands from this directory.

~~~sh
cd lean
lake exe cache get
python3 verify.py
~~~

The project pins Lean 4.33.1 and [Mathlib revision 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The verifier builds the twelve modules, replays them with Lean's kernel checker, and audits all 59 public theorems for transitive axiom dependencies. [Verification record](verification.txt)

## Reconstructing the square certificate

From the preprint directory run the [integer verifier](check_square_cover.py) with Python 3.8 or later. It only uses the standard library.

~~~sh
python3 check_square_cover.py
~~~

The program chooses the covering residues, reconstructs $R$ and $M$ by the Chinese remainder theorem, and checks both gcds at all 4,096 arguments. Of the 8,192 divisibility conditions, 1,976 remain after the intermediate primes and 52 after the small primes. The final class uses all 147 primes up to 853. The program prints both CRT integers in full. The Lean check starts from those integers and tests the divisibility conditions independently of the construction.

## Sources and manuscript build

The comparison concerns the explicit bound in McCurley's Theorem 3 for irreducible $T^d+a$ at fixed even $d$. The paper cites the sieve and prime-distribution results used in its proofs. OpenAI Codex assisted with the arguments, the manuscript and the checks. The analytic arguments and the priority of the improvement await independent expert review. [McCurley (1986)](https://doi.org/10.4153/CJM-1986-045-9) · [Thorner and Zaman, Theorem 1.1](https://arxiv.org/abs/2108.10878v2)

Build the expanded PDF with `tectonic main.tex` in this directory. Run the same command in `short/` to build the short edition. Both sources use XeTeX and select Latin Modern Roman if STIXGeneral is unavailable.
