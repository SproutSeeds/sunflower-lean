module

public import Sunflower

@[expose] public section

open Sunflower Filter
namespace Growth

noncomputable def capacity : ℝ :=
  limsup (fun n : ℕ => (sp 3 n : ℝ) ^ (1 / (n : ℝ))) atTop

def scalable (r : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k n : ℕ, 15*k+1 ≤ n → c*r^k ≤ sp 3 n

theorem eventually_big {b r : ℝ} (hb : 1 < b) (hr : b^15 < r) (h : scalable r) :
    ∀ᶠ n : ℕ in atTop, b^n < sp 3 n := by
  obtain ⟨c,hc,h⟩ := h
  have hb₀ := zero_lt_one.trans hb
  have hi : 1 < r/b^15 := (one_lt_div (by positivity)).mpr hr
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (((tendsto_pow_atTop_atTop_of_one_lt hi).const_mul_atTop hc).eventually_gt_atTop (b^15))
  filter_upwards [eventually_ge_atTop (15*K+1)] with n hn
  let k := (n-1)/15
  have hk : K ≤ k := by unfold k; omega
  have hh : b^15 < c*(r/b^15)^k := hK _ hk
  rw [div_pow,← mul_div_assoc,lt_div_iff₀ (by positivity)] at hh
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hh (h k n (by unfold k; omega)))
  rw [← pow_succ',← pow_mul]
  exact pow_le_pow_right₀ hb.le (by unfold k; omega)

lemma capacity_upper : IsBoundedUnder (· ≤ ·) atTop
    (fun n : ℕ => (sp 3 n : ℝ) ^ (1 / (n : ℝ))) := by
  refine isBoundedUnder_of_eventually_le (a := (2 : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨F,_,hF⟩ := exists_card_eq_sp (n := n) (by decide : 1 ≤ 3)
  have h : (sp 3 n : ℝ) ≤ 2^n := by
    have hh : sp 3 n ≤ 2^n := by simpa [hF] using Finset.card_le_univ F
    exact_mod_cast hh
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity : (0:ℝ) ≤ 1/n)).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_one_div_cancel hn'.ne', Real.rpow_one]

theorem capacity_gt {b r : ℝ} (hb : 1 < b) (hr : b^15 < r) (h : scalable r) :
    b < capacity := by
  have hb₀ := zero_lt_one.trans hb
  have hr₀ : 0 < r := lt_trans (by positivity) hr
  let s := r ^ ((15:ℝ)⁻¹)
  have hs : s^15 = r := by
    simpa [s] using (Real.rpow_inv_natCast_pow (n := 15) hr₀.le (by decide))
  have hb' : b < s := by
    by_contra! h'
    have hs' : 0 ≤ s := Real.rpow_nonneg hr₀.le _
    linarith only [hs,hr,pow_le_pow_left₀ hs' h' 15]
  obtain ⟨d,hbd,hds⟩ := exists_between hb'
  have hd := hb.trans hbd
  have hdr : d^15 < r := hs ▸ pow_lt_pow_left₀ hds (zero_lt_one.trans hd).le (by decide : 15 ≠ 0)
  refine hbd.trans_le (le_limsup_of_frequently_le ?_ capacity_upper)
  apply Eventually.frequently
  filter_upwards [eventually_big hd hdr h,eventually_ge_atTop 1] with n hn hn'
  have hh : (0:ℝ) < n := by exact_mod_cast hn'
  rw [one_div]
  exact ((Real.lt_rpow_inv_iff_of_pos (zero_lt_one.trans hd).le (Nat.cast_nonneg _) hh).2
    (by rwa [Real.rpow_natCast])).le

end Growth
#print axioms Growth.eventually_big
#print axioms Growth.capacity_gt
