module

public import Lubell

@[expose] public section

open Finset
noncomputable section
namespace Windows

/-- A cover averaged over a finite experiment. If the expected entry depends
    only on the number of labels in the slot, one sum over ranks suffices. -/
lemma packed {σ : Type*} [Fintype σ] [Nonempty σ] {t : ℕ}
    (f : σ → Fin 3 → Finset (Fin t) → ℕ) (g : ℕ → ℚ)
    (hc : ∀ x, Hits univ (f x))
    (hg : ∀ (i : Fin 3) (J : Finset (Fin t)),
      (∑ x, (f x i J : ℚ)) = (Fintype.card σ : ℚ) * g J.card) :
    ((t+1 : ℕ) : ℚ) ≤ 3 * ∑ a ∈ range (t+1), g a := by
  have slot (i : Fin 3) :
      (∑ x, (mass univ (f x i) : ℚ)) =
        (Fintype.card σ : ℚ) * t.factorial * ∑ a ∈ range (t+1), g a := by
    simp only [mass, Nat.cast_sum, Nat.cast_mul, card_univ, Fintype.card_fin]
    rw [sum_comm]
    simp_rw [← sum_mul, hg]
    rw [sum_powerset, card_univ, Fintype.card_fin, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_powersetCard a univ (fun k => (Fintype.card σ : ℚ) * g k *
      k.factorial * (t-k).factorial), card_univ, Fintype.card_fin, nsmul_eq_mul]
    have he : (t.choose a : ℚ) * a.factorial * (t-a).factorial = t.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp ha))
    rw [← he]
    ring
  have one (x : σ) : ((t+1).factorial : ℚ) ≤ ∑ i, (mass univ (f x i) : ℚ) := by
    rw [← Nat.cast_sum]
    have h := partition_cover univ (f x) (hc x)
    simp only [card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hs := sum_le_sum (s := univ) (fun x _ => one x)
  rw [sum_const, card_univ, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul, sum_comm] at hs
  simp only [slot, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  have hp : 0 < (Fintype.card σ : ℚ) * t.factorial :=
    mul_pos (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast Nat.factorial_pos t)
  apply le_of_mul_le_mul_left _ hp
  convert hs using 1 <;> ring

#print axioms Windows.packed
end Windows
