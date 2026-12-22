module

public import FiveBound

@[expose] public section

open Finset
/-- A literal statement. Distinct sets can have any sizes, and the common
    intersection of a forbidden triple is allowed to be empty. -/
theorem five_fourths_check {n : ℕ} (F : Finset (Finset (Fin n)))
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
      A ∩ B = A ∩ C → A ∩ B = B ∩ C → False) :
    (F.card : ℝ) ≤ (5/4:ℝ) *
      (1 + (1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3:ℝ))) ^ n := by
  have hf : Sunflower.SunflowerFree 3 F := by
    rintro X hX ⟨hi,D,he⟩
    exact h _ (hX 0) _ (hX 1) _ (hX 2)
      (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
      ((he 0 1 (by decide)).trans (he 0 2 (by decide)).symm)
      ((he 0 1 (by decide)).trans (he 1 2 (by decide)).symm)
  simpa only [Fintype.card_fin, Sunflower.ck_three] using Five.family_bound hf

#print axioms Five.tail
#print axioms Five.budget
#print axioms Five.classify
#print axioms Five.mixed_floor
#print axioms Five.pair_floor
#print axioms Five.grouped
#print axioms Five.assignments
#print axioms Five.full_ground
#print axioms Five.bridge
#print axioms Five.uncharge
#print axioms Five.lower
#print axioms Five.upper
#print axioms Five.weighted
#print axioms Five.family_bound
#print axioms Five.sp_bound
#print axioms Five.bounded_ground
#print axioms Five.strict_improvement
#print axioms five_fourths_check
