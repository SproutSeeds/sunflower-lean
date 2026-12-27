module

public import ChanceBound
public import EraseTest

@[expose] public section

namespace Growth.Erase
open Finset

noncomputable def rate (s d : ℕ) := if near d s then chance s (d+1) else 0

lemma rate_nn (s d : ℕ) : 0 ≤ rate s d := by
  unfold rate
  split
  · apply chance_pos
  exact le_rfl

theorem total_rate (N s : ℕ) (hs : s < N) :
    (55871388:ℝ)/100000000 ≤ ∑ d ∈ range (N+1), rate s d := by
  have sub (A : Finset ℕ) (h : ∀ d ∈ A, d ≤ N) :
      ∑ d ∈ A, rate s d ≤ ∑ d ∈ range (N+1), rate s d :=
    sum_le_sum_of_subset_of_nonneg (fun d hd => mem_range.mpr (Nat.lt_succ_iff.mpr (h d hd)))
      (fun d _ _ => rate_nn _ _)
  cases s with
  | zero =>
    refine le_trans ?_ (sub {0,1} (by simp; omega))
    norm_num [rate,near,chance_zero]
  | succ s =>
    refine le_trans ?_ (sub {s,s+1,s+2} (by simp; omega))
    rw [sum_insert (by simp),sum_insert (by simp),sum_singleton]
    have a := uniform_chance (show 0 < s+1 by omega) (show 0 ≤ 2 by decide) (by omega)
    have b := uniform_chance (show 0 < s+2 by omega) (show 1 ≤ 2 by decide) (by omega)
    have c := uniform_chance (show 0 < s+3 by omega) (show 2 ≤ 2 by decide) (by omega)
    rw [show s+2-1=s+1 by omega] at b
    rw [show s+3-2=s+1 by omega] at c
    norm_num [bound] at a b c
    simp only [rate,ite_eq_left (show near s (s+1) by unfold near; omega),
      ite_eq_left (show near (s+1) (s+1) by unfold near; omega),
      ite_eq_left (show near (s+2) (s+1) by unfold near; omega)]
    change (55871388:ℝ)/100000000 ≤ chance (s+1) (s+1) + (chance (s+1) (s+2) + chance (s+1) (s+3))
    linarith

end Growth.Erase
#print axioms Growth.Erase.total_rate
