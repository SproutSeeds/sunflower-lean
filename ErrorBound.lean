module

public import StirlingPair
public import Tangent

@[expose] public section

/- Explicit logarithmic remainder. The starred coordinates on page 14
   correspond to x,y,z,v and the actual coordinates to m,r,d,w. -/
open Real
noncomputable section
namespace Scale

def cost (n W : ℝ) := (8*W^2+49*W+21)/n

def linear (x y z v m r d w : ℝ) :=
  m*log x + r*log y - d*log z - w*log v +
    (log x + log y - log z - log v)/2

private lemma num {n x u W : ℝ} (hn : 0 < n)
    (hx : n/16 ≤ x) (hu : n/16 ≤ u) (hs : |u-x| ≤ W) :
    u*log u ≤ u*log x + u - x + 8*W^2/n := by
  have h := tangent_upper (by positivity) hx hu
  refine h.trans (add_le_add le_rfl ?_)
  calc
    _ ≤ W^2/(2*(n/16)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa using pow_le_pow_left₀ (abs_nonneg _) hs 2
    _ = _ := by
      field_simp
      ring

private lemma rem {n m : ℝ} (hn : 0 < n) (hm : n/16 ≤ m) :
    1/(12*m) ≤ 4/(3*n) := by
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem log_estimate {n W x y z v : ℝ} {m r d w : ℕ}
    (hn : 0 < n) (hW : 3/2 ≤ W)
    (hx : n/16 ≤ x) (hy : n/16 ≤ y) (hz : n/50 ≤ z) (hv : n/16 ≤ v)
    (hm : n/16 ≤ m) (hr : n/16 ≤ r) (hd : n/50 ≤ d) (hw : n/16 ≤ w)
    (hs : m+r=d+w) (he : x+y=z+v)
    (ma : |(m:ℝ)-x| ≤ 3/2) (ra : |(r:ℝ)-y| ≤ W)
    (da : |(d:ℝ)-z| ≤ W) (wa : |(w:ℝ)-v| ≤ W) :
    log (((m.factorial : ℝ) * r.factorial) / (d.factorial * (w.factorial : ℝ))) ≤
      linear x y z v m r d w + cost n W := by
  have ha : (0:ℝ) < n/16 := by positivity
  have hb : (0:ℝ) < n/50 := by positivity
  have h₁ := log_pair (Nat.cast_pos.mp (ha.trans_le hm)) (Nat.cast_pos.mp (ha.trans_le hr))
    (Nat.cast_pos.mp (hb.trans_le hd)) (Nat.cast_pos.mp (ha.trans_le hw)) hs
  have he' : (m:ℝ)+r=d+(w:ℝ) := by exact_mod_cast hs
  have u := num hn hx hm ma
  have a := num hn hy hr ra
  have b := tangent_lower (hb.trans_le hz) (hb.trans_le hd)
  have c := tangent_lower (ha.trans_le hv) (ha.trans_le hw)
  have e := change_log ha hx hm (ma.trans hW)
  have f := change_log ha hy hr ra
  have g := change_log hb hd hz (by rw [abs_sub_comm]; exact da : |z-(d:ℝ)| ≤ W)
  have i := change_log ha hw hv (by rw [abs_sub_comm]; exact wa : |v-(w:ℝ)| ≤ W)
  have u₁ := rem hn hm
  have u₂ := rem hn hr
  have slack : 0 ≤ 1/(3*n) := by positivity
  have total : 8*(3/2:ℝ)^2/n + 8*W^2/n + (W/(n/16)+W/(n/16)+W/(n/50)+W/(n/16))/2 +
      4/(3*n)+4/(3*n)+1/(3*n) = cost n W := by
    unfold cost
    field_simp
    ring
  unfold linear
  rw [← total]
  linarith only [h₁,he,he',u,a,b,c,e,f,g,i,u₁,u₂,slack]

#print axioms Scale.log_estimate
end Scale
