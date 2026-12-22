# Finite and asymptotic bounds for families avoiding sunflowers

**Cody Mitchell · Version 1.0.0 · 21 December 2026**

[Preprint PDF](https://github.com/SproutSeeds/erdos-problems/blob/erdos-857-v1.0.0/paper/problems/857/finite-bounds-v1/paper.pdf) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Checks](VERIFICATION.md) · [Thresholds](numerics/THRESHOLDS.md)

How many distinct subsets of $n$ points can we keep before three of them must have identical pairwise intersections? Sets of different sizes are allowed, and the common intersection can be empty. This is the three-petal case of [Erdős problem 857](https://www.erdosproblems.com/857).

Write $s_3(n)$ for the largest size avoiding such a triple, $\rho=(1-2/(3\sqrt{3}))^{1/3}$ and $c_3=1+\rho$. [Della Fiore, Theorem 2](https://doi.org/10.5281/zenodo.25411724) gives $(n+1)c_3^n$ for general families and $c_3^n$ for antichains. Theorem A gives

$$
s_3(n)\le \tfrac54 c_3^n.
$$

The multiplier improves for every $n\ge 1$. At $n=1000$ the ratio of the two general upper bounds is $1001/1.25=800.8$. This comparison measures the bounds. The true maximum may be smaller. Taking $n$th roots leaves the same limiting upper base, approximately 1.8504495064. The exact asymptotics remain open.

## Three statements a reader can check

[Challenge.lean](Challenge.lean) imports only Mathlib. Each template has a matching theorem in [Solution.lean](Solution.lean). All three apply to every natural $n$, including zero.

| Declaration under `SunflowerBounds` | Meaning |
| --- | --- |
| `five_fourths` | Counts all members, allowing different sizes. The two intersection equalities and three inequalities test precisely the forbidden triple. |
| `weighted` | Gives $\sum_{A\in F} x^{\lvert A\rvert} \le (5/4)(x+\rho)^n$ for $3\rho^2x\ge\sqrt{1/3}$. The parameter lets a reader give different weights to different set sizes. |
| `forcing_bound` | Gives $m(n,3)\le(5/4)c_3^n+1$ in the [Formal Conjectures convention](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjectures/ErdosProblems/857.lean). A family of at least $\lfloor(5/4)c_3^n\rfloor+1$ elements forces the triple. |

## Proof map

The proof counts a family in many smaller intervals of the Boolean lattice. It looks at the polynomial degree needed to distinguish a member from its larger neighbors and then from its smaller neighbors. A bound on the probability of hitting all proper extensions controls the cost of using both orders. Grouping three assignments of one point yields the constant $5/4$.

| Paper | Where to look | Scope |
| --- | --- | --- |
| Pages 2–4 | [Oriented](Oriented.lean), [Blocker](Blocker.lean), [FiveDegrees](FiveDegrees.lean), [FiveTail](FiveTail.lean) | Directional degree counts, residual families and probability estimate |
| Pages 5–7 | [FiveRows](FiveRows.lean), [FiveColumns](FiveColumns.lean), [FiveGroup](FiveGroup.lean), [FivePartition](FivePartition.lean), [FiveBound](FiveBound.lean) | Local estimates, grouped average and weighted theorem |
| Page 8 | [FiveRank](FiveRank.lean), [FiveLimit](FiveLimit.lean) | Bounded rank on at most three times as many points and a limitation of the local argument |
| Pages 9–10 | [Lubell](Lubell.lean), [Blocks](Blocks.lean), [Mixed](Mixed.lean) | Covering inequality and finite block bound with its layer sum for three petals |
| Pages 11–13 | [Constants](numerics/constants.py), [direct computation](numerics/direct.py), [second computation](numerics/blocks.py) | Paper proof of the limits and the rank asymptotic, exact calculations for the displayed examples |
| Pages 14–15 | [Effective](Effective.lean), [numerical proof](numerics/THRESHOLDS.md) | Equation (15) in Lean for one layer under its hypotheses. Residue averaging and the final thresholds use paper arguments and exact arithmetic. |

Theorem B gives an eventual multiplier below 1.15105 for each fixed $k\ge3$ and below 1.14302 for three petals. The general-$k$ argument, limits and final numerical table are outside the three compared statements. The bounded-rank estimates require the ground-set restriction. The unrestricted question in [problem 20](https://www.erdosproblems.com/20) is separate.

## Reproduce locally

From this directory with Elan, Git and Python 3.10 or later, run the following commands. The first retrieves the cache for the pinned Mathlib version. The proof checks run on the local computer.

~~~sh
lake exe cache get
bash verify.sh
bash replay.sh
~~~

For a separate, sandboxed comparison on a supported Linux machine with Bubblewrap, start from a fresh checkout and run `lake comparator --config comparator.json`. [VERIFICATION.md](VERIFICATION.md) distinguishes this from the local export comparison.

## Provenance and limits

The 38 supporting modules build on [Stefano Della Fiore’s Lean development](https://github.com/stedellafiore/sunflower-lean/tree/d7abd36b21b9ba027e3d421a125535dccd6275b7). The ten upstream Lean files are included unmodified for reproducibility. [NOTICE](NOTICE) identifies imported work. This project is distributed under [Apache 2.0](LICENSE).

AI systems contributed substantially to the mathematics, Lean proofs, computational checks, writing and review. [formalization.yaml](formalization.yaml) describes their role and the scope of verification. Independent human refereeing and public priority remain open.
