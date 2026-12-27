module

public import Asymptotic

@[expose] public section

open Sunflower Filter
namespace Growth.Step

variable {d : ℕ}

def scalable (d : ℕ) (r : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k n : ℕ, d*k+1 ≤ n → c*r^k ≤ sp 3 n

theorem eventually_big {b r : ℝ} (hb : 1 < b) (hr : b^d < r) (hdim : 0 < d) (h : scalable d r) :
    ∀ᶠ n : ℕ in atTop, b^n < sp 3 n := by
  obtain ⟨c,hc,h⟩ := h
  have hb₀ := zero_lt_one.trans hb
  have hi : 1 < r/b^d := (one_lt_div (by positivity)).mpr hr
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (((tendsto_pow_atTop_atTop_of_one_lt hi).const_mul_atTop hc).eventually_gt_atTop (b^d))
  filter_upwards [eventually_ge_atTop (d*K+1)] with n hn
  let k := (n-1)/d
  have hk : K ≤ k := (Nat.le_div_iff_mul_le hdim).mpr (by rw [Nat.mul_comm]; omega)
  have hkn : d*k+1 ≤ n := by
    have := Nat.mul_div_le (n-1) d
    unfold k
    omega
  have hh : b^d < c*(r/b^d)^k := hK _ hk
  rw [div_pow,← mul_div_assoc,lt_div_iff₀ (by positivity)] at hh
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hh (h k n hkn))
  rw [← pow_succ',← pow_mul]
  have ht : n-1 < d*(k+1) := Nat.lt_mul_div_succ (n-1) hdim
  exact pow_le_pow_right₀ hb.le (by omega)

theorem capacity_gt {b r : ℝ} (hb : 1 < b) (hr : b^d < r) (hdim : 0 < d) (h : scalable d r) :
    b < capacity := by
  have hb₀ := zero_lt_one.trans hb
  have hr₀ : 0 < r := lt_trans (by positivity) hr
  let s := r ^ ((d:ℝ)⁻¹)
  have hs : s^d = r := by
    simpa [s] using (Real.rpow_inv_natCast_pow (n := d) hr₀.le hdim.ne')
  have hb' : b < s := by
    by_contra! h'
    have hs' : 0 ≤ s := Real.rpow_nonneg hr₀.le _
    linarith only [hs,hr,pow_le_pow_left₀ hs' h' d]
  obtain ⟨v,hbd,hds⟩ := exists_between hb'
  have hd := hb.trans hbd
  have hdr : v^d < r := hs ▸ pow_lt_pow_left₀ hds (zero_lt_one.trans hd).le hdim.ne'
  refine hbd.trans_le (le_limsup_of_frequently_le ?_ capacity_upper)
  apply Eventually.frequently
  filter_upwards [eventually_big hd hdr hdim h,eventually_ge_atTop 1] with n hn hn'
  have hh : (0:ℝ) < n := by exact_mod_cast hn'
  rw [one_div]
  exact ((Real.lt_rpow_inv_iff_of_pos (zero_lt_one.trans hd).le (Nat.cast_nonneg _) hh).2
    (by rwa [Real.rpow_natCast])).le

end Growth.Step
#print axioms Growth.Step.eventually_big
#print axioms Growth.Step.capacity_gt
