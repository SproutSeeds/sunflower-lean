module

public import Sunflower

@[expose] public section

open Real Filter
noncomputable section
namespace Scale

/-- Telescope Robbins' one step inequality before taking the Stirling limit. -/
theorem log_error {n : ℕ} (hn : 0 < n) :
    log (Stirling.stirlingSeq n) - log (sqrt π) ≤ 1 / (12 * (n : ℝ)) := by
  have step (k : ℕ) (hk : n ≤ k) :
      log (Stirling.stirlingSeq n) - log (Stirling.stirlingSeq k) ≤
        1 / (12 * (n : ℝ)) - 1 / (12 * (k : ℝ)) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hk' : 0 < (k : ℝ) := by exact_mod_cast hn.trans_le hk
      have h := Stirling.log_stirlingSeq_sdiff_le k
      have hdiv : 1 / (12 * (k : ℝ) * (k + 1)) =
          1 / (12 * (k : ℝ)) - 1 / (12 * ((k+1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [hdiv] at h
      linarith only [ih, h]
  have hlim := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  refine le_of_tendsto (tendsto_const_nhds.sub hlim) ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  exact (step k hk).trans (sub_le_self _ (by positivity))

private lemma expand_factorial {n : ℕ} (hn : 0 < n) :
    log (n.factorial : ℝ) = log (Stirling.stirlingSeq n) +
      (log 2 + log n)/2 + n * (log n - 1) := by
  rw [Stirling.log_stirlingSeq_formula, log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_exp]
  ring

/-- The common Stirling constants and linear terms cancel for a balanced
    pair of factorial products. Only the two numerator errors are needed. -/
theorem log_pair {m r d w : ℕ} (hm : 0 < m) (hr : 0 < r) (hd : 0 < d) (hw : 0 < w)
    (hs : m+r=d+w) :
    Real.log (((m.factorial : ℝ) * r.factorial) / (d.factorial * (w.factorial : ℝ))) ≤
      (m : ℝ)*Real.log m + (r : ℝ)*Real.log r - (d : ℝ)*Real.log d - (w : ℝ)*Real.log w +
      (Real.log m + Real.log r - Real.log d - Real.log w)/2 +
      1/(12*(m:ℝ)) + 1/(12*(r:ℝ)) := by
  have hs' : (m : ℝ) + r = d + (w : ℝ) := by exact_mod_cast hs
  have low {k : ℕ} (hk : 0 < k) : log (sqrt π) ≤ log (Stirling.stirlingSeq k) :=
    log_le_log (by positivity) (Stirling.sqrt_pi_le_stirlingSeq hk.ne')
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), expand_factorial hm, expand_factorial hr,
    expand_factorial hd, expand_factorial hw]
  linarith only [hs', log_error hm, log_error hr, low hd, low hw]

#print axioms Scale.log_error
#print axioms Scale.log_pair
end Scale
