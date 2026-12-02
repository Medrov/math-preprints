# Long simultaneous runs of composite values for even powers

Islam Mederov, 2 December 2026. [Expanded preprint (12 pages)](Even-Power-Windows.pdf) · [LaTeX](main.tex) · [Short version (4 pages)](short/Even-Power-Windows-Short.pdf) · [Short LaTeX](short/main.tex)

For a fixed even degree $d$, how long can both $q+m^d$ and $qm^d+1$ stay composite as $m$ runs from 1 upwards? Write $s=\tau(d)$ for the number of divisors of $d$. For every $\varepsilon>0$ and every sufficiently large $X$, the paper proves that $X^{1-o(1)}$ prime parameters $q$ in $(X,2X]$ work simultaneously for every $m\le \log X\,(\log\log X)^{s+1-\varepsilon}$. The parameters may be taken in any fixed reduced arithmetic progression. On the shorter interval $m\le B\log X$, for fixed $B>0$, a positive proportion of the primes in the progression work for every fixed degree $d\ge2$.

The two editions share the main theorem and its corollary on irreducible binomials $T^d+a$. The expanded edition includes the positive-proportion theorem, a reproducible example for squares, and a discussion of the different quantifiers in Erdős problem 203.

## Formal verification

The [Lean companion](lean/EvenPowerCover.lean) checks the local congruence for even powers and the transfer of divisors from one representative to its entire residue class. For the explicit modulus $M$ and residue $R$ in section 9 it proves that both values are composite for **every** $q>853$ congruent to $R\bmod M$ and **every** $1\le m\le4096$. It also proves that there are arbitrarily large prime parameters for this fixed interval. The estimates for growing intervals, the positive-proportion theorem and the comparison with McCurley are proved in the manuscripts.

With Git, Elan and Python 3 installed, run the following commands from this directory.

~~~sh
cd lean
lake exe cache get
python3 verify.py
~~~

The project pins Lean 4.33.1 and [Mathlib revision 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The verifier rebuilds the module, replays it with Lean's kernel checker, and reads the transitive axioms for five public declarations. [Verification record](verification.txt)

## Reconstructing the square certificate

From the preprint directory run the [integer verifier](check_square_cover.py) with Python 3.8 or later. It only uses the standard library.

~~~sh
python3 check_square_cover.py
~~~

The program chooses the covering residues, reconstructs $R$ and $M$ by the Chinese remainder theorem, and checks both gcds at all 4,096 arguments. Of the 8,192 divisibility conditions, 1,976 remain after the intermediate primes and 52 after the small primes. The final class uses all 147 primes up to 853. The program prints both CRT integers in full. The Lean check starts from those integers and tests the divisibility conditions independently of the construction.

## Sources and manuscript build

The comparison concerns the explicit bound in McCurley's Theorem 3 for irreducible $T^d+a$ at fixed even $d$. The paper cites the sieve and prime-distribution results used in its proofs. OpenAI Codex assisted with the arguments, the manuscript and the checks. The analytic results and their priority await independent expert review. [McCurley (1986)](https://doi.org/10.4153/CJM-1986-045-9) · [Thorner and Zaman, Theorem 1.1](https://arxiv.org/abs/2108.10878v2)

Build the expanded PDF with `tectonic main.tex` in this directory. Run the same command in `short/` to build the short edition. Both sources use XeTeX and select Latin Modern Roman if STIXGeneral is unavailable.
