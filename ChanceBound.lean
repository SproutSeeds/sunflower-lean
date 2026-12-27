module

public import Chances

@[expose] public section

namespace Growth.Erase

private lemma base {j t : ℕ} (hj : 0 < j) (hg : j ≤ 24) (ht : t ≤ 2) (he : t ≤ j) :
    (bound t:ℝ) / 100000000 ≤ 8388607/8388608 * chance (j-t) j := by
  have h := finite_chance j (List.mem_range.mpr (by omega)) t (List.mem_range.mpr (by omega)) hj he
  have h' : (0:ℝ) < denom (j-t) j := by unfold denom; positivity
  unfold chance
  field_simp
  have g : (bound t : ℝ) * denom (j-t) j * 8388608 ≤ 100000000 * numer (j-t) j * 8388607 := by
    exact_mod_cast h
  linarith

private lemma carry {j : ℕ} (hj : 24 ≤ j) :
    (8388607/8388608:ℝ) + 2/2^(j+1) ≤ (1 - 2/2^(j+1)) * (8388607/8388608+2/2^j) := by
  have hj' : (16777216:ℝ) ≤ 2^j := by
    exact (show (16777216:ℝ) ≤ 2^24 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hj)
  rw [pow_succ]
  field_simp
  linarith

private lemma tail_est {t : ℕ} (ht : t ≤ 2) (j : ℕ) (hg : 24 ≤ j) :
    (8388607/8388608 + 2/2^j) * chance (24-t) 24 ≤ chance (j-t) j := by
  induction j, hg using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have e : 0 ≤ (1:ℝ)-2/2^(j+1) := sub_nonneg.mpr
      ((div_le_one (by positivity)).mpr (by
        simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ j+1 by omega)))
    rw [show j+1-t = (j-t)+1 by omega,chance_next]
    refine (mul_le_mul_of_nonneg_right (carry hj) (chance_pos _ _)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih e).trans
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (chance_pos _ _)))

theorem uniform_chance {j t : ℕ} (hj : 0 < j) (ht : t ≤ 2) (he : t ≤ j) :
    (bound t:ℝ) / 100000000 ≤ chance (j-t) j := by
  by_cases h : j ≤ 24
  · exact (base hj h ht he).trans (mul_le_of_le_one_left (chance_pos _ _) (by norm_num))
  exact (base (by decide : 0 < 24) le_rfl ht (by omega)).trans
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2/2^j))
       (chance_pos _ _)).trans (tail_est ht j (by omega)))

end Growth.Erase
#print axioms Growth.Erase.uniform_chance
