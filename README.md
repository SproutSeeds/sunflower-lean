# Five joins for three-petal sunflowers

Cody Mitchell · December 2026

[Preprint](https://doi.org/10.5281/zenodo.25673904) · [Proof export and reproducibility files](https://doi.org/10.5281/zenodo.25673906) · [Sources](REFERENCES.md)

Write b = 15742607028659 / 10000000000000. The limsup of the nth root of the maximum size of a three-petal sunflower-free family of subsets of n points exceeds b. For every sufficiently large n, a family larger than b^n exists. The three members must be distinct and their common intersection can be empty. Family members may have different sizes.

[Specification.lean](Specification.lean) gives the definitions. [Bands.lean](Bands.lean) proves both conclusions in `Upgrade.Reused.lower`. [Solution.lean](Solution.lean) exposes that result as `Problem857.five_joins`. [Challenge.lean](Challenge.lean) states the problem independently and contains a single Comparator placeholder. The proof imports no part of the Challenge.

Use Lean 4.37.0 and the pinned manifest. Run `lake exe cache get` and `lake build Solution Challenge`. See the companion archive for the independent integer and proof checks. A source release does not imply registry acceptance or human review.

AI systems contributed substantially to the research, formalization, verification and writing. See LICENSE and NOTICE for attribution and reuse.
