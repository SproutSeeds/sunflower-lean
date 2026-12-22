module

public import ErrorBound
public import Blocks

@[expose] public section

/- Exact conversion from a log factorial estimate to a tilted term. -/
open Real Finset
noncomputable section
namespace Scale

theorem convert_linear {a q x N m r d h b u : ℝ}
    (ha : 0 < a) (hq : 0 < q) (hp : 0 < N) (hx : x = N*a/q)
    (hq' : q = 1-2*a) (ha' : log a = -(3/2)*log 3)
    (hr : r = N/3+h*u) (hd : d = m/3-2/3+b*u) :
    log 3 + linear x (N/3) (x/3) (x+N/3-x/3) m r d (m+r-d) =
    N*(log q * (1/3)) + log (sqrt (3*q)) + (-u * (b*log a - h*log q)) := by
  let v := x+N/3-x/3
  have hv : v = N/3/q := by
    unfold v
    rw [hx]
    field_simp
    rw [hq']
    ring
  have hv' : 0 < v := by rw [hv]; positivity
  have l₁ : log (x/3) = log v + log a := by
    rw [← log_mul hv'.ne' ha.ne', hv, hx]
    congr 1
    ring
  have l₂ : log x = log v + log a + log 3 := by
    rw [← l₁, ← log_mul (by rw [hx]; positivity) (by norm_num), div_mul_cancel₀ _ (by norm_num)]
  have l₃ : log (N/3) = log v + log q := by
    rw [← log_mul hv'.ne' hq.ne', hv, div_mul_cancel₀ _ hq.ne']
  change log 3 + linear x (N/3) (x/3) v m r d (m+r-d) = _
  unfold linear
  rw [l₁,l₂,l₃,log_sqrt (by positivity), log_mul (by norm_num) hq.ne',hr,hd,ha']
  ring

lemma factorial_ratio {m r d : ℕ} (hd : d ≤ m+r) :
    (Windows.ratio m r d : ℝ) =
    ((m.factorial : ℝ) * r.factorial)/(d.factorial * (((m+r-d).factorial : ℕ) : ℝ)) := by
  unfold Windows.ratio
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    Nat.cast_choose ℝ hd, Nat.cast_choose ℝ (Nat.le_add_right m r),
    Nat.add_sub_cancel_left]
  have hn : (0:ℝ) < (m+r).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp

lemma leave_log {m r d N : ℕ} {a q x h b u E : ℝ}
    (hs : d ≤ m+r) (ha : 0 < a) (hq : 0 < q) (hp : 0 < (N:ℝ))
    (hx : x = (N:ℝ)*a/q) (hq' : q = 1-2*a) (ha' : log a = -(3/2)*log 3)
    (hr : (r:ℝ) = (N:ℝ)/3+h*u) (hd : (d:ℝ) = (m:ℝ)/3-2/3+b*u)
    (he : log ((Windows.ratio m r d : ℚ) : ℝ) ≤
      linear x (N/3) (x/3) (x+N/3-x/3) m r d ((m:ℝ)+r-d) + E) :
    3*(Windows.ratio m r d : ℝ) ≤ (q^(1/(3:ℝ)))^N *
      Real.sqrt (3*q) * exp E * exp (-u*(b*log a-h*log q)) := by
  have hl := convert_linear ha hq hp hx hq' ha' hr hd
  have rp : 0 < (Windows.ratio m r d : ℝ) := by
    rw [factorial_ratio hs]
    positivity
  rw [← exp_log (show 0 < 3*(Windows.ratio m r d : ℝ) by positivity),
    log_mul (by norm_num) rp.ne', Real.rpow_def_of_pos hq, ← exp_natCast_mul,
    ← exp_log (show 0 < √(3*q) by positivity), ← exp_add, ← exp_add, ← exp_add,
    exp_le_exp]
  linarith only [he, hl]

#print axioms Scale.convert_linear
#print axioms Scale.leave_log
end Scale
