# Direct logarithmic pricing for three-petal sunflower capacity

Cody Mitchell · 29 December 2026 · Article 1.0.1 · Lean archive 1.0.0

[Preprint](https://doi.org/10.5281/zenodo.25736890) · [Lean archive with exported proof](https://doi.org/10.5281/zenodo.25736430) · [Original certificate](https://github.com/enaslund/shannon-capacity-of-hypergraphs/blob/6e1c7b0092eb838bd6e2e02209f1ab9603ddad59/formalizations/2026-12-28-capset-sunflower-bound/Shannon/SunCertificate.lean#L47-L53)

For every sufficiently large n, there is a family of more than **1.5860586704673303540600560969ⁿ** distinct subsets of an n-element set avoiding three distinct members with equal pairwise intersections. The core may be empty. The stronger capacity statement says that the limiting nth root of the maximum size is **strictly greater than 1.5860586704673303540600560969**. The decimal is exact. The exact capacity remains unknown.

The proof uses Eric Naslund's 497 contacts, weights and 1,263 comparisons unchanged. It replaces the tangent cost for each logarithm with an integer cost certified by 80 downward-rounded squarings. A final 64 squarings turn the log bound into a rational threshold. The gain over Naslund's strict bound of 1.586054912365 is 0.0000037581023303540600560969.

## What to check

- [DirectPrice.lean](direct/DirectPrice.lean) proves soundness of each price. [DirectGain.lean](direct/DirectGain.lean) combines the 15 groups. The declarations are `Shannon.Flower.Wide.Direct.improved` for capacity and `Shannon.Flower.Wide.Direct.ordinary` for eventual existence. The latter follows from the strict bound. [RateLimit.lean](https://github.com/enaslund/shannon-capacity-of-hypergraphs/blob/6e1c7b0092eb838bd6e2e02209f1ab9603ddad59/formalizations/2026-12-28-capset-sunflower-bound/Shannon/RateLimit.lean#L75-L80) identifies the capacity with the ordinary growth rate.
- [LogRefinement.lean](LogRefinement.lean) contains the squaring lemma and the earlier endpoint using the original prices. `Direct.strict_gain` compares two decimals only. The theorem about sunflower capacity is `Direct.improved`.
- [check_prices.py](review/check_prices.py) checks both sides of each rounding interval. Its extra comparison with an intermediate rational estimate is diagnostic. Lean proves the upper inequality it uses independently of Python.

## Reproduce locally

From this directory, using Python 3.11 or newer, run the integer check. It needs no dependencies. Expect 1,263 successful pairs of tests and numerator 15860586704673303540600560969 over 10²⁸.

```sh
python3 -IB review/check_prices.py review/references.txt
```

The **DirectPricing-Lean.zip** archive includes `direct.jsonl` at the top level. The Git branch omits this large file. For an offline proof replay with the pinned Lean toolchain already installed, run the following from the extracted archive.

```sh
shasum -a 256 -c review/direct.sha256
python3 -IB review/inspect_export.py direct.jsonl \
  Shannon.Flower.Wide.Direct.ordinary Shannon.Flower.Wide.Direct.improved \
  Shannon.Flower.Wide.Direct.strict_gain Shannon.sunflower_rate_tendsto
elan run leanprover/lean4:v4.35.0-rc3 leanchecker --from-export direct.jsonl
```

Expect four distinct declarations, the three standard axioms `Classical.choice`, `Quot.sound`, `propext`, and “Lean default kernel accepts the solution”. For the second implementation put `nanoda_bin` from Lean 4.37.0 on PATH and run `python3 -IB review/nanoda_check.py`. The local run checked 31,694 declarations on one thread. Allow several minutes and at least 10 GiB of free memory. Check [Nanoda's output](review/nanoda.log) against the [digest](review/direct.sha256).

### Rebuild the source

Install Git, Bash, Python 3.11+, shasum and elan. Use an empty working directory for the upstream checkout. The default build needs network access for the pinned Lean and mathlib dependencies. All computation is local.

```sh
git clone --no-checkout https://github.com/enaslund/shannon-capacity-of-hypergraphs.git upstream
git -C upstream switch --detach 6e1c7b0092eb838bd6e2e02209f1ab9603ddad59
project=upstream/formalizations/2026-12-28-capset-sunflower-bound
bash replay.sh "$project"
```

The script verifies 261 upstream files by SHA-256, builds the two imported modules, compiles the extension in a new temporary directory, re-extracts every weight and reference, checks the prices and replays the fresh export. It prints the directory and the hash. Pass `--source-check` as a second argument to check the input files only. Pass `--built` to reuse an already built upstream project with the same pins. The release check used this mode with an empty extension build directory. The rebuilt export matched [the archived digest](review/direct.sha256) byte for byte. If a new export differs, compare the inputs and toolchain and replay it before drawing conclusions.

## Credit and scope

I thank Rob Osterman for collaborating with me on the computational search for three-petal sunflowers. He brought Eric Naslund’s certificate to my attention and helped identify repricing as a promising direction. That led me to study the logarithmic costs in the December 28 certificate.

Version 1.0.1 adds the acknowledgment to the paper. The mathematical statements and the Lean archive are unchanged.

The upstream project is Eric Naslund's work. This extension uses its Apache 2.0 terms. See [NOTICE](NOTICE) and [LICENSE](LICENSE). The paper is licensed CC BY 4.0. AI systems contributed substantially to the research, formalization, verification and writing. Both checkers ran locally. External human peer review remains open.
