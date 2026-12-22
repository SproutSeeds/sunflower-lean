# Verification record for version 1.0.0

21 December 2026 · Local macOS arm64 · Lean 4.37.0 · Python 3.15.2

## Build and statement checks

**PASS.** The default targets build the proof libraries and the solution. The separate challenge module contains three deliberate statement templates. Its three `sorry` warnings are expected. The solution never imports it. The upstream files retain their original warnings.

- Lean commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`.
- Mathlib commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`.
- The [axiom record](results/axioms.txt) covers 49 supporting declarations and all three statements in [Solution.lean](Solution.lean). Each uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
- The [Comparator report](results/comparator.json) records acceptance for all three statement comparisons, their axiom checks and the Lean kernel. The inputs were locally built and exported twice with the primitive targets, axioms and additional quotient declarations required by this Lean version. Both exports of each module were byte-identical.

The comparison used the two export-file options on macOS, with a separate macOS process sandbox and the Linux Bubblewrap option disabled. The report correctly records `sandboxed: false` and skips build and export steps inside Comparator. Those steps ran separately. This is local evidence. It does not establish a Palomar workflow result, registry entry or human review.

## Local reproduction

With Elan, Git and Python 3.10 or later in a clean checkout, run the following commands in order. The first step downloads the pinned dependencies and cache. The subsequent checks use local CPU and disk. The replay writes its exports under `.lake/`.

~~~sh
lake exe cache get
bash verify.sh
bash replay.sh
~~~

**PASS.** The final verification line is `PASS local verification`. The [replay log](results/kernels.txt) covers the three compared theorems and eight additional declarations listed in [replay.sh](replay.sh). It records module replay, duplicate export comparison, Lean's checker, its paranoid variant, Lean4Lean, verified Con-Ron and NanoDa. It ends with `PASS nanoda`. The counts of internal declarations can differ between checkers. Exact export hashes record this run, and may vary with toolchain or environment.

For a separate full source comparison, use a fresh checkout on Linux with Bubblewrap. Run `lake comparator --config comparator.json` before creating a build directory. That procedure builds both sides inside Comparator.

## Computational scope

**PASS.** [verify.py](verify.py) runs all six scripts with assertions enabled. It compares standard output to the [reference outputs](numerics/expected) byte for byte. The scripts use integers, fractions and directed rounding.

| Script | Coverage |
| --- | --- |
| [finite.py](numerics/finite.py) | Small cases through four points, with 65,814 candidate families and 3,764 eligible ones, plus 2,746 minimal intersecting systems through five points. The latter are a separate test. |
| [blocks.py](numerics/blocks.py) | Indicator checks through three block labels and a feasible construction on the displayed examples. |
| [direct.py](numerics/direct.py) | Independent layer sums for the four examples on page 13. Every layer is capped at its full size. |
| [constants.py](numerics/constants.py) | Rational inequalities used for the three-, four- and higher-petal cases of the limiting bound. |
| [threshold.py](numerics/threshold.py) | Series enclosures, all three residues in each of four rows and both tails. |
| [dyadic.py](numerics/dyadic.py) | Second calculation of the four thresholds by 448-bit directed rounding and geometric sums. |

The [threshold argument](numerics/THRESHOLDS.md) explains how the layer inequalities combine. These checks reproduce specific estimates. They do not optimize over parameters or prove the paper's general asymptotic argument.

## Integrity

Run `shasum -a 256 -c SHA256SUMS` in this project directory. Each listed file should print `OK`. The project excludes cached dependencies, build products and temporary exports.
