# Sufficient starting sizes for three petals

For $z=1/\sqrt{27}$, $q=1-2z$, $\rho=q^{1/3}$, $c_3=1+\rho$ and $G=\sqrt{3q}$ the estimate $s_3(n)<Kc_3^n$ holds for $n\ge n_0$. The second column bounds each residue individually. The third uses the full binomial sum. No minimality is claimed.

| $K$ | Worst residue | $n_0$ using all residues | $h$ | $b$ | $T_0$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| 1.21 | 462,000 | 391,200 | 4 | 1 | 6 |
| 1.17 | 13,100,000 | 12,050,000 | 7 | 2 | 19 |
| 1.15 | 4,000,000,000 | 3,944,000,000 | 17 | 5 | 96 |
| 1.14302 | $10^{32}$ | $7.46\cdot10^{31}$ | 1,018,085 | 300,233 | 1,401,918 |

## Middle layers

Let $F_j$ consist of the members of size $j$ and set $N=n-j$. For $n/4\le j\le3n/4$, choose $T$ among the three integers centered at $T_0$ with $Th\equiv N\bmod 3$. The rows have $3\nmid h$. Choose the nearest integer $m$ to $Nz/q$ in the class $Tb+2\bmod 3$, breaking ties arbitrarily. Then $|m-Nz/q|\le3/2$. Set $D=(N-Th)/3$, $v=(m-Tb-2)/3$. Both are nonnegative integers since the [rational checks](threshold.py) give $4Th\le n_0$, $Tb+2+3/2\le3n_0/40\le Nz/q$. We have $b\le h$ and $W=2Th/3+2\le n_0/200$.

The exact [layer estimate](../Effective.lean) gives
$$
  |F_j| \le \binom nj \rho^N G e^{E_n}
   \frac{1}{T+1}\sum_{\ell=0}^T e^{-(\ell-T/3)x},
  \qquad x=b\log z-h\log q,\quad
  E_n=(8W^2+49W+21)/n .
$$
This is equation (15). It follows in Lean from the [block bound](../Blocks.lean#L55), [range estimates](../Ranges.lean), [Stirling error](../StirlingPair.lean), [tangent bounds](../Tangent.lean), [combined error](../ErrorBound.lean) and [logarithm conversion](../Convert.lean). The error decreases with $n$ for each choice of $T$.

Here $x>0$ throughout. Write $A_s$ for an upper bound for the coefficient of $\binom nj \rho^N$ at the starting size in residue $s=Th\bmod3$. Instead of comparing the sum to an integral, use the exact geometric sum. An upper bound before rounding is
$$
 \frac{G}{1-E_{n_0}}\cdot
 \frac{e^{Tx/3}(1-e^{-(T+1)x})}{(T+1)(1-e^{-x})}.
$$
Indeed $0<E_{n_0}<1$ and $e^a\le(1-a)^{-1}$ on $0\le a<1$.

## Why we can average the three coefficients

Let $p_s(n)$ be the probability of residue $s$ for a binomial random variable with $n$ trials and success probability $\rho/(1+\rho)$. These are the exact weights of the three classes in the binomial expansion of $c_3^n$ using $N$ successes. Put $u_s=p_s-1/3$, with indices modulo three. On adding a trial,
$$
 u'_s=\frac{u_s+\rho u_{s-1}}{1+\rho},
 \qquad \sum_s (u'_s)^2=\frac{1-\rho+\rho^2}{(1+\rho)^2}\sum_s u_s^2.
$$
The identity uses $\sum_s u_s=0$. The factor is less than $(3/5)^2$, since $17/20<\rho<1$. The initial sum of squares is $2/3$. Hence each $p_s\le1/3+(3/5)^n$.

All $A_s$ are positive and below two. Extending the middle layer majorant to all $N$ gives an upper bound for the middle contribution divided by $c_3^n$ of
$$
 \sum_s p_s A_s \le (A_0+A_1+A_2)/3 + 6(3/5)^n.
$$
Some individual coefficients exceed $K$. The improved starting sizes refer to the total family.

For $j\le n/4$, the binomial theorem at $1/3$ gives $\sum_{j\le n/4}\binom nj\le(4/3)^n3^{n/4}$. Symmetry gives the same bound at the other end. Since $(4/3)3^{1/4}<0.95(1+17/20)$, both tails together contribute at most $2(0.95)^n$ after normalization. This and the residue error sum to less than $10^{-10}$ for $n\ge1000$. The [record](expected/threshold.txt) bounds the average plus this allowance by a rational strictly below $K$ in every row. For the worst residue column the same script instead compares each coefficient plus the allowance directly to $K$ at the larger starting size.

## Exact evaluation and verification record

The calculation brackets $z$ and $G$ by integer square roots. For $0<y<1$ put $a=(1-y)/(1+y)$. The first 100 terms of $2\sum_{i\ge0}a^{2i+1}/(2i+1)$ give a lower bound on $-\log y$ and the omitted part is at most $2a^{201}/(201(1-a^2))$. The resulting bounds for $x$ are rounded outward to a grid of width $10^{-24}$. For $0<u<4$ the first 36 exponential terms give a lower bound, with remainder at most $u^{36}/(36!(1-u/37))$. Use upper endpoints in the numerator and a lower endpoint for $1-1/e^x$ in the denominator. The comparisons use fractions throughout. Each displayed decimal upper bound is rounded upward.

A [second calculation](dyadic.py) avoids logarithms, exponential series and subtraction of nearly equal powers. It encloses $y=q^h\sqrt{27}^{\,b}$ by simultaneous binary powering of both factors. Then it brackets the cube root of the lower endpoint, bounds $y^{-T/3}$ from above and bounds $1+y+\cdots+y^T$ using the upper endpoint, splitting the sum in halves recursively. Every multiplication is rounded in the prescribed direction on a grid of width $2^{-448}$. The [second record](expected/dyadic.txt) agrees at all twelve displayed decimal places for every combined multiplier.

**PASS** for all twelve choices. Run from the parent directory with Python 3.10 or newer. A successful comparison is silent.

~~~sh
set -eo pipefail
python3 -B numerics/threshold.py | cmp - numerics/expected/threshold.txt
python3 -B numerics/dyadic.py | cmp - numerics/expected/dyadic.txt
~~~

The choices of the integer parameters, summation over residues and final numeric table remain outside Lean. The formal statement of equation (15) applies to one layer with explicit hypotheses.
