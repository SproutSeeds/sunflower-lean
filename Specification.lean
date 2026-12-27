module

public import Mathlib

@[expose] public section

/- The quantities in the three papers. This file needs Mathlib alone. -/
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

/-- The first family size that forces a sunflower. -/
noncomputable def forcing (k n : ℕ) : ℕ :=
  sInf {a : ℕ | ∀ F : Finset (Finset (Fin n)), a ≤ F.card → ¬ free k n F}

/-- Limsup as the number of points tends to infinity, with k fixed. -/
noncomputable def mu (k : ℕ) : ℝ :=
  limsup (fun n : ℕ => (s k n : ℝ) ^ ((n : ℝ)⁻¹)) atTop

end Problem857
