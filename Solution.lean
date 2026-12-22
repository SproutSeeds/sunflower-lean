module

public import Mathlib
public import FiveAudit

@[expose] public section

open Finset
namespace SunflowerBounds

/-- A family of subsets with no three distinct members whose pairwise
intersections coincide has the stated bound, even for mixed sizes. -/
theorem five_fourths {n : ℕ} (F : Finset (Finset (Fin n)))
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
      A ∩ B = A ∩ C → A ∩ B = B ∩ C → False) :
    (F.card : ℝ) ≤ (5/4:ℝ) * (1 + (1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3:ℝ))) ^ n := by
  exact five_fourths_check F h

/-- The size generating polynomial satisfies the same bound after replacing
one by x, for all x at least (1/√3)/(3ρ²), with ρ the explicit cube root. -/
theorem weighted {n : ℕ} (F : Finset (Finset (Fin n)))
    (h : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
      A ∩ B = A ∩ C → A ∩ B = B ∩ C → False)
    (x : ℝ) (hx : Real.sqrt (1 / 3) ≤ x * (3 * ((1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3:ℝ)))^2)) :
    ∑ A ∈ F, x ^ A.card ≤ (5/4:ℝ) * (x + (1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3:ℝ))) ^ n := by
  have hf : Sunflower.SunflowerFree 3 F := by
    rintro X hX ⟨hi,D,he⟩
    exact h _ (hX 0) _ (hX 1) _ (hX 2)
      (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
      ((he 0 1 (by decide)).trans (he 0 2 (by decide)).symm)
      ((he 0 1 (by decide)).trans (he 1 2 (by decide)).symm)
  have hr : Five.ρ = (1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3:ℝ)) := by
    exact add_left_cancel (Five.base_eq.trans Sunflower.ck_three)
  have ht : Five.t = Real.sqrt (1 / 3) := by unfold Five.t; norm_num
  rw [← hr, ← ht] at hx
  simpa only [hr, Fintype.card_fin] using Five.weighted hf hx

/-- The least natural number forcing three distinct sets with a common
pairwise intersection, in the set convention of Erdős problem 857. -/
theorem forcing_bound (n : ℕ) :
    ((sInf {t : ℕ | ∀ F : Set (Set (Fin n)), t ≤ F.ncard →
      ∃ S ⊆ F, S.ncard = 3 ∧ ∃ D : Set (Fin n), S.Pairwise (fun A B => A ∩ B = D)} : ℕ) : ℝ) ≤
      (5/4:ℝ) * (1 + (1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3:ℝ))) ^ n + 1 := by
  classical
  let b : ℝ := (5/4:ℝ) * (1 + (1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3:ℝ))) ^ n
  have hb : 0 ≤ b := by
    have hr : 0 < Real.sqrt 3 := by positivity
    have hs : 1 ≤ Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have hq : 0 ≤ 1 - 2 / (3 * Real.sqrt 3) := sub_nonneg.mpr
      ((div_le_iff₀ (by positivity)).mpr (by linarith))
    unfold b
    positivity
  refine le_trans (b := ((⌊b⌋₊ + 1 : ℕ) : ℝ)) ?_ ?_
  · apply Nat.cast_le.mpr
    apply Nat.sInf_le
    intro F hF
    by_contra hn
    let G := F.toFinite.toFinset.image (fun A : Set (Fin n) => A.toFinset)
    have hc : G.card = F.ncard := by
      rw [Set.ncard_eq_toFinset_card F F.toFinite]
      exact Finset.card_image_of_injOn fun _ _ _ _ e => Set.toFinset_inj.mp e
    have hg : (G.card : ℝ) ≤ b := by
      apply five_fourths G
      intro A ha B hb' C hc' hab hac hbc h₁ h₂
      apply hn
      have mem : ∀ X ∈ G, (X : Set (Fin n)) ∈ F := by
        intro X hx
        obtain ⟨Y, hy, rfl⟩ := Finset.mem_image.mp hx
        simpa using hy
      have ab : (A : Set (Fin n)) ≠ ↑B := Finset.coe_injective.ne hab
      have ac : (A : Set (Fin n)) ≠ ↑C := Finset.coe_injective.ne hac
      have bc : (B : Set (Fin n)) ≠ ↑C := Finset.coe_injective.ne hbc
      refine ⟨{↑A, ↑B, ↑C}, ?_, ?_, ↑(A ∩ B), ?_⟩
      · simp [Set.insert_subset_iff, mem _ ha, mem _ hb', mem _ hc']
      · rw [Set.ncard_insert_of_notMem (by simp [ab, ac]), Set.ncard_pair bc]
      · intro X hx Y hy hxy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        all_goals try exact (hxy rfl).elim
        all_goals rw [← Finset.coe_inter]
        all_goals apply congrArg (fun U : Finset (Fin n) => (U : Set (Fin n)))
        all_goals first
          | exact h₁.symm
          | exact h₂.symm
          | exact Finset.inter_comm _ _
          | exact (Finset.inter_comm _ _).trans h₁.symm
          | exact (Finset.inter_comm _ _).trans h₂.symm
    rw [hc] at hg
    exact (Nat.not_succ_le_self _) (hF.trans (Nat.le_floor hg))
  · rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le hb) 1

end SunflowerBounds
