module

public import Sunflower.Definitions
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# The constants of Theorem 2 and the real-analytic estimates

Notation of the paper (§3.3): at the optimal parameter `t = √(1 - 2/k)` one has
`ρ = (1 + t^k - t^{k-2})^{1/k}` and `c_k = 1 + ρ`. In Lean:

* `alpha k = 1 - 2/k = t²`, `zk k = α^{k/2} = t^k`, `zk k ^ alpha k = α^{(k-2)/2} = t^{k-2}`;
* `bk k = 1 + t^k - t^{k-2} = ρ^k` and `ck k = 1 + (bk k)^{1/k} = 1 + ρ`;
* the identities `t^k = α t^{k-2}` and `ρ^k = 1 - (2/k)(1 - 2/k)^{(k-2)/2}` (formula (4));
* the estimates `1/3 ≤ ρ^k < 1` and `c_k < 2`;
* the AM–GM inequality in the form used in (8).

For a free parameter `0 < t < 1` see `Sunflower/ParamT.lean`.
-/

open Real Finset

namespace Sunflower

section

variable {k : ℕ}

lemma three_le_cast (hk : 3 ≤ k) : (3 : ℝ) ≤ k := by exact_mod_cast hk

lemma cast_pos (hk : 3 ≤ k) : (0 : ℝ) < k := by have := three_le_cast hk; linarith

lemma alpha_pos (hk : 3 ≤ k) : 0 < alpha k := by
  have h := three_le_cast hk
  unfold alpha
  rw [sub_pos, div_lt_one (by linarith)]
  linarith

lemma alpha_lt_one (hk : 3 ≤ k) : alpha k < 1 := by
  have h := cast_pos hk
  unfold alpha
  have : 0 < 2 / (k : ℝ) := by positivity
  linarith

lemma z_pos (hk : 3 ≤ k) : 0 < zk k := rpow_pos_of_pos (alpha_pos hk) _

lemma z_lt_one (hk : 3 ≤ k) : zk k < 1 :=
  rpow_lt_one (alpha_pos hk).le (alpha_lt_one hk) (by have := cast_pos hk; positivity)

lemma zA_pos (hk : 3 ≤ k) : 0 < zk k ^ alpha k := rpow_pos_of_pos (z_pos hk) _

lemma zA_le_one (hk : 3 ≤ k) : zk k ^ alpha k ≤ 1 :=
  rpow_le_one (z_pos hk).le (z_lt_one hk).le (alpha_pos hk).le

/-- `(t^k)^α = α^{(k-2)/2} = t^{k-2}`. -/
lemma zA_eq (hk : 3 ≤ k) : zk k ^ alpha k = alpha k ^ (((k : ℝ) - 2) / 2) := by
  have h := cast_pos hk
  unfold zk
  rw [← rpow_mul (alpha_pos hk).le]
  congr 1
  unfold alpha
  field_simp

/-- `t^k = α t^{k-2}`. -/
lemma z_eq (hk : 3 ≤ k) : zk k = alpha k * zk k ^ alpha k := by
  have h := cast_pos hk
  rw [zA_eq hk]
  unfold zk
  have : (k : ℝ) / 2 = 1 + ((k : ℝ) - 2) / 2 := by ring
  rw [this, rpow_add (alpha_pos hk), rpow_one]

lemma alpha_eq (k : ℕ) : alpha k = 1 - 2 / k := rfl

/-- `ρ^k = 1 - (2/k) t^{k-2}`. -/
lemma bk_eq (hk : 3 ≤ k) : bk k = 1 - 2 / k * zk k ^ alpha k := by
  unfold bk
  linear_combination z_eq hk + zk k ^ alpha k * alpha_eq k

/-- The closed form of `ρ^k` in formula (4) of the paper. -/
lemma bk_formula (hk : 3 ≤ k) :
    bk k = 1 - 2 / k * (1 - 2 / k) ^ (((k : ℝ) - 2) / 2) := by
  rw [bk_eq hk, zA_eq hk]
  rfl

lemma bk_pos (hk : 3 ≤ k) : 0 < bk k := by
  have h := three_le_cast hk
  have h1 := zA_le_one hk
  rw [bk_eq hk]
  have : 2 / (k : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
  nlinarith [zA_pos hk]

lemma one_third_le_bk (hk : 3 ≤ k) : 1 / 3 ≤ bk k := by
  have h := three_le_cast hk
  have h1 := zA_le_one hk
  rw [bk_eq hk]
  have : 2 / (k : ℝ) ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h
  have h2 : 0 < 2 / (k : ℝ) := by positivity
  nlinarith [zA_pos hk]

lemma bk_lt_one (hk : 3 ≤ k) : bk k < 1 := by
  rw [bk_eq hk]
  have : 0 < 2 / (k : ℝ) * zk k ^ alpha k := mul_pos (by have := cast_pos hk; positivity)
    (zA_pos hk)
  linarith

/-- In particular the exponential base is strictly smaller than two. -/
theorem ck_lt_two (hk : 3 ≤ k) : ck k < 2 := by
  unfold ck
  have : bk k ^ (1 / (k : ℝ)) < 1 :=
    rpow_lt_one (bk_pos hk).le (bk_lt_one hk) (by have := cast_pos hk; positivity)
  linarith

/-- `ρ^k ≤ ρ^{k-1}`, i.e. `bk ≤ bk^{(k-1)/k}`, since `ρ ≤ 1`. -/
lemma bk_le_rpow (hk : 3 ≤ k) : bk k ≤ bk k ^ (((k : ℝ) - 1) / k) := by
  have h := cast_pos hk
  calc bk k = bk k ^ (1 : ℝ) := (rpow_one _).symm
    _ ≤ bk k ^ (((k : ℝ) - 1) / k) :=
      rpow_le_rpow_of_exponent_ge (bk_pos hk) (bk_lt_one hk).le
        (by rw [div_le_one h]; linarith)

end

/-! ## Elementary inequalities -/

/-- AM–GM: `k (∏ G_i)^{1/k} ≤ ∑ G_i`. -/
lemma amgm_fin {k : ℕ} (hk : 0 < k) (G : Fin k → ℝ) (hG : ∀ i, 0 ≤ G i) :
    (k : ℝ) * (∏ i, G i) ^ (1 / (k : ℝ)) ≤ ∑ i, G i := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := geom_mean_le_arith_mean_weighted univ (fun _ => 1 / (k : ℝ)) G
    (fun _ _ => by positivity) (by simp; field_simp) (fun i _ => hG i)
  rw [finsetProd_rpow univ G (fun i _ => hG i), ← Finset.mul_sum] at h
  calc (k : ℝ) * (∏ i, G i) ^ (1 / (k : ℝ)) ≤ k * (1 / k * ∑ i, G i) := by gcongr
    _ = ∑ i, G i := by field_simp

/-- `(y^{ab})^{1/k} = (y^{a/k})^b`. -/
lemma rpow_pow_mul (y : ℝ) (hy : 0 ≤ y) (a b k : ℕ) :
    (y ^ (a * b)) ^ (1 / (k : ℝ)) = (y ^ ((a : ℝ) / k)) ^ b := by
  rw [← rpow_natCast y (a * b), ← rpow_mul hy, ← rpow_natCast (y ^ ((a : ℝ) / k)) b,
    ← rpow_mul hy]
  congr 1
  push_cast
  ring

end Sunflower
