module

public import Bands

@[expose] public section
open Filter
namespace Problem857
/-- For three petals, the asymptotic capacity exceeds 1.5742607028659.
Every sufficiently large ground set supports a family exceeding this base
raised to its size. The three sets must be distinct. No condition on the
cardinalities of the members or on the size of the core is imposed. -/
theorem five_joins :
    (15742607028659 : ℝ) / 10000000000000 < mu 3 ∧
      ∀ᶠ n : ℕ in atTop, ∃ F : Finset (Finset (Fin n)),
        free 3 n F ∧ ((15742607028659 : ℝ) / 10000000000000) ^ n < F.card :=
  Upgrade.Reused.lower

end Problem857
#print axioms Problem857.five_joins
