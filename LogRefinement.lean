import Shannon.SunCertificate
import Shannon.RateLimit

/-!
A final log-coordinate comparison for Naslund's 28 December sunflower certificate.
Cody Mitchell, December 2026. The original inputs and all fifteen checked
subtotals are unchanged. The only extra term debits the unrounded logarithm.
-/

namespace Shannon.Flower.Wide.Refinement
open Tensor Target Tangent
open Certificate

set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def W : ℕ := 10^18
def T : ℕ := 2487805448008877690138811505755744
def R : ℕ := 158609437130647404544

def lastBill : Bill :=
  ⟨T, 0, times W ⟨scale * radix^3, 0, scale⟩⟩

theorem exactCheck : (combined.plus lastBill).wins = true := by decide +kernel
theorem ref3 : samples.ref 3 = R := by decide +kernel

/-- Cancellation of the log terms gives the lower bound before exponentiating. -/
theorem logLower (M : Panel samples) :
    -(T : ℝ) / ((W:ℝ) * scale) < M.delta 3 := by
  by_contra! h
  have hp : (0:ℝ) < (W:ℝ) * scale := by norm_num [W,scale]
  have small := (le_div_iff₀ hp).mp h
  have hpulse := meaning_direct (x := M.delta) (i := 3) (by decide +kernel)
  have hlast : lastBill.Sound M.delta := by
    refine ⟨_,hpulse.times W,?_⟩
    change (T:ℝ) + (W:ℝ) * ((scale:ℝ) * M.delta 3) ≤ ((0:ℕ):ℝ)
    push_cast
    linarith only [small]
  exact Bill.Sound.no_win M.bounded ((verified M).plus hlast) exactCheck

/-- Squaring with downward rounding avoids giant rational powers. -/
def squarings (p d : ℕ) : ℕ → ℕ
  | 0 => p
  | k+1 => let a := squarings p d k; a*a/d

theorem squareLower (p d k : ℕ) (hd : 0 < d) :
    (squarings p d k : ℝ) / d ≤ Real.exp ((2:ℝ)^k * ((p:ℝ)/d - 1)) := by
  have h : (0:ℝ) < d := by exact_mod_cast hd
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    change (p:ℝ)/d ≤ _
    simpa using Real.add_one_le_exp ((p:ℝ)/d - 1)
  | succ k ih =>
    let a := squarings p d k
    have e : ((↑(a*a/d) : ℝ) * d) ≤ (a:ℝ)*a := by
      exact_mod_cast Nat.div_mul_le_self (a*a) d
    rw [pow_succ, mul_comm ((2:ℝ)^k), mul_assoc, two_mul, Real.exp_add]
    refine le_trans ?_ (mul_self_le_mul_self (by positivity) ih)
    change (↑(a*a/d):ℝ)/d ≤ (a:ℝ)/d * ((a:ℝ)/d)
    rw [div_mul_div_comm]
    exact (div_le_div_iff₀ h (by positivity)).mpr (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right e h.le)

def D : ℕ := 1844674407370955161600000000000000000000000000000000000000
def N : ℕ := 15860549128551209071805139445
def E : ℕ := 10^28

theorem endpoint : (N:ℝ) / E ≤
    Real.exp (-(T:ℝ) / ((W:ℝ)*scale)) * ((R:ℝ) / scale) := by
  have v := squareLower (D-T) D 64 (by decide +kernel)
  rw [show (2:ℝ)^64 * ((↑(D-T):ℝ)/D - 1) =
    -(T:ℝ) / ((W:ℝ)*scale) by rw [Nat.cast_sub (by decide +kernel : T ≤ D)]; norm_num [D,W,scale,T]] at v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right v (by norm_num [R,scale]))
  rw [div_mul_div_comm,div_le_div_iff₀ (by norm_num [E]) (by norm_num [D,scale])]
  exact_mod_cast (show N * (D*scale) ≤ squarings (D-T) D 64 * R * E by decide +kernel)

/-- A strict capacity bound from the original certificate at the same weights. -/
theorem improved : 1.5860549128551209071805139445 < capacity S2 := by
  by_contra! h
  obtain ⟨V⟩ := global_exists (Binary.sun 1)
  obtain ⟨g⟩ := geometry V
  have eq : S V 1 1 = capacity S2 := by
    rw [congrFun (section_one V) 1,Binary.exact_sunflower]
  have upper : S V 1 1 ≤ 2 := by rw [eq]; exact h.trans (by norm_num)
  let M := Panel.make samples g upper
  have hlog := logLower M
  change -(T:ℝ) / ((W:ℝ)*scale) <
    Real.log (S V 1 1) - Real.log ((samples.ref 3:ℝ) / scale) at hlog
  rw [ref3,lt_sub_iff_add_lt] at hlog
  have hh := Real.exp_lt_exp.mpr hlog
  have pos : 0 < S V 1 1 := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) M.lowerS
  rw [Real.exp_add,Real.exp_log (by norm_num [R,scale] : (0:ℝ)<R/(scale:ℝ)),
    Real.exp_log pos,eq] at hh
  exact (not_lt.mpr h) (lt_of_eq_of_lt (by norm_num [N,E]) (lt_of_le_of_lt endpoint hh))

end Shannon.Flower.Wide.Refinement
