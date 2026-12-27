module

public import Mathlib

@[expose] public section

/-! # Five joins for three-petal sunflowers

The bound is a lower bound on the largest family avoiding a sunflower
and on the limit superior of its nth root. See the theorem on page 1 of
Cody Mitchell, DOI 10.5281/zenodo.25673904. -/

open Finset Filter
namespace Problem857

/-- Forbid distinct members with identical pairwise intersections.
There is no restriction on set sizes or on the common intersection. -/
def free (k n : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ X : Fin k → Finset (Fin n), (∀ i, X i ∈ F) →
    ¬(Function.Injective X ∧
      ∃ I : Finset (Fin n), ∀ i j, i ≠ j → X i ∩ X j = I)

open Classical in
/-- The maximum size of a family avoiding a sunflower. -/
noncomputable def s (k n : ℕ) : ℕ :=
  ((univ : Finset (Finset (Finset (Fin n)))).filter (free k n)).sup Finset.card

/-- Limsup as the number of points tends to infinity, with k fixed. -/
noncomputable def mu (k : ℕ) : ℝ :=
  limsup (fun n : ℕ => (s k n : ℝ) ^ ((n : ℝ)⁻¹)) atTop

/-- For three petals, the asymptotic capacity exceeds 1.5742607028659.
Every sufficiently large ground set supports a family exceeding this base
raised to its size. The three sets must be distinct. No condition on the
cardinalities of the members or on the size of the core is imposed. -/
theorem five_joins :
    (15742607028659 : ℝ) / 10000000000000 < mu 3 ∧
      ∀ᶠ n : ℕ in atTop, ∃ F : Finset (Finset (Fin n)),
        free 3 n F ∧ ((15742607028659 : ℝ) / 10000000000000) ^ n < F.card := by
  sorry

end Problem857
