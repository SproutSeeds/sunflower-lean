module

public import Specification
public import Sunflower

@[expose] public section

namespace Problem857

theorem size_eq (k n : ℕ) : s k n = Sunflower.sp k n := rfl

/-- The translation between the maximum and the threshold also holds
in the vacuous case where every subset may be used. -/
theorem forcing_eq (k n : ℕ) (hk : 1 ≤ k) : forcing k n = s k n + 1 := by
  let Q : Set ℕ := {a | ∀ F : Finset (Finset (Fin n)), a ≤ F.card → ¬ free k n F}
  have hu : s k n + 1 ∈ Q := by
    intro F he hf
    have hp : F.card ≤ s k n := Sunflower.card_le_sp (k := k) hf
    omega
  refine le_antisymm (Nat.sInf_le hu) ?_
  have ht : sInf Q ∈ Q := Nat.sInf_mem ⟨_,hu⟩
  obtain ⟨F,hf,hc⟩ := Sunflower.exists_card_eq_sp (n := n) hk
  have hl : ¬sInf Q ≤ F.card := fun h => ht F h hf
  rw [← size_eq] at hc
  change s k n + 1 ≤ sInf Q
  omega

end Problem857

#print axioms Problem857.forcing_eq
