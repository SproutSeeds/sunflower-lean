module

public import Sunflower

@[expose] public section

/- The state is the codimension j still available and s unexposed ones.
   At j = 0 no active system is possible. Its continuation is multiplied
   by zero, so the dummy values in that state have no effect. -/
namespace Growth.Erase

def numer : ℕ → ℕ → ℕ
  | 0,_ => 1
  | _+1,0 => 0
  | s+1,j+1 => numer s (j+1) + (2^(j+1)-2)*2^(s+1)*numer s j

def denom (s j : ℕ) := 2^(j*(s+1))

noncomputable def chance (s j : ℕ) := (numer s j : ℝ)/(denom s j : ℝ)

lemma chance_zero (j : ℕ) : chance 0 j = 1 / 2^j := by simp [chance,denom,numer]

lemma chance_pos (s j : ℕ) : 0 ≤ chance s j := by unfold chance; positivity

lemma chance_next (s j : ℕ) :
    chance (s+1) (j+1) = (1/2^(j+1))*chance s (j+1) +
      (1-2/2^(j+1))*chance s j := by
  have ht : (2:ℕ) ≤ 2^(j+1) := by
    simpa using (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (show 1 ≤ j+1 by omega))
  unfold chance denom
  rw [numer,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ht]
  push_cast
  rw [Nat.mul_add (j+1) (s+1), Nat.mul_one, pow_add,
    Nat.add_mul j 1 (s+1), Nat.one_mul, pow_add]
  field_simp
  ring

def bound (t : ℕ) : ℕ := if t = 1 then 22064302 else 16903543

set_option maxHeartbeats 30000000 in
theorem finite_chance :
    ∀ j ∈ List.range 25, ∀ t ∈ List.range 3, 0 < j → t ≤ j →
      bound t * denom (j-t) j * 8388608 ≤ 100000000 * numer (j-t) j * 8388607 := by
  decide +kernel

end Growth.Erase
#print axioms Growth.Erase.finite_chance
