module

public import Mathlib

@[expose] public section

open Finset
namespace SunflowerBounds

/-- A family of subsets with no three distinct members whose pairwise
intersections coincide has the stated bound, even for mixed sizes. -/
theorem five_fourths {n : ℕ} (F : Finset (Finset (Fin n)))
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
      A ∩ B = A ∩ C → A ∩ B = B ∩ C → False) :
    (F.card : ℝ) ≤ (5/4:ℝ) * (1 + (1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3:ℝ))) ^ n := by
  sorry

/-- The size generating polynomial satisfies the same bound after replacing
one by x, for all x at least (1/√3)/(3ρ²), with ρ the explicit cube root. -/
theorem weighted {n : ℕ} (F : Finset (Finset (Fin n)))
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
      A ∩ B = A ∩ C → A ∩ B = B ∩ C → False)
    (x : ℝ) (hx : Real.sqrt (1 / 3) ≤ x * (3 * ((1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3:ℝ)))^2)) :
    ∑ A ∈ F, x ^ A.card ≤ (5/4:ℝ) * (x + (1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3:ℝ))) ^ n := by
  sorry

/-- The least natural number forcing three distinct sets with a common
pairwise intersection, in the set convention of Erdős problem 857. -/
theorem forcing_bound (n : ℕ) :
    ((sInf {t : ℕ | ∀ F : Set (Set (Fin n)), t ≤ F.ncard →
      ∃ S ⊆ F, S.ncard = 3 ∧ ∃ D : Set (Fin n), S.Pairwise (fun A B => A ∩ B = D)} : ℕ) : ℝ) ≤
      (5/4:ℝ) * (1 + (1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3:ℝ))) ^ n + 1 := by
  sorry

end SunflowerBounds
