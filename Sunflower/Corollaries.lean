module

public import Sunflower.CapSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# `s_k(n)`, Theorems 1 and 2 for `s_k(n)`, and the constants

* `sp k n`: the largest size of a `k`-sunflower-free family of subsets of `[n] = Fin n`;
* `s_k(n) ≤ (n+1) c_kⁿ` (Theorem 2 and abstract) and `s₃(n) ≤ (n+1) ((1+μ)/2)ⁿ` (Theorem 1 and
  abstract);
* as an extra corollary not stated in the paper, the asymptotic forms
  `limsup s_k(n)^{1/n} ≤ c_k` and `limsup s₃(n)^{1/n} ≤ (1+μ)/2`;
* `ρ^k = min_{0 < t ≤ 1} (1 + t^k - t^{k-2})`, stated in the variable `z = t^k`
  (`(t^k)^α = t^{k-2}`); see `rhoPow_min` in `ParamT.lean` for the form in `t`;
* the closed forms and decimal values of `c_3`, `c_4`, and the behaviour of `c_k` for large `k`.
-/

open Finset Real Filter Topology

namespace Sunflower

lemma sunflowerFree_empty {α : Type*} [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) :
    SunflowerFree k (∅ : Finset (Finset α)) :=
  fun A hA => absurd (hA ⟨0, hk⟩) (notMem_empty _)

lemma card_le_sp {k n : ℕ} {F : Finset (Finset (Fin n))} (hF : SunflowerFree k F) :
    F.card ≤ sp k n := by
  classical
  unfold sp
  convert le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ F, hF⟩)

lemma exists_card_eq_sp {k n : ℕ} (hk : 1 ≤ k) :
    ∃ F : Finset (Finset (Fin n)), SunflowerFree k F ∧ F.card = sp k n := by
  classical
  have hne : ((univ : Finset (Finset (Finset (Fin n)))).filter fun F => SunflowerFree k F).Nonempty :=
    ⟨∅, mem_filter.2 ⟨mem_univ _, sunflowerFree_empty hk⟩⟩
  obtain ⟨F, hF, hsup⟩ := exists_mem_eq_sup _ hne Finset.card
  refine ⟨F, (mem_filter.1 hF).2, ?_⟩
  unfold sp
  rw [hsup]

/-- **Theorem 2, antichains, for `[n]`.** -/
theorem antichain_bound_fin {k n : ℕ} (hk : 3 ≤ k) {F : Finset (Finset (Fin n))}
    (hF : SunflowerFree k F) (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) :
    (F.card : ℝ) ≤ ck k ^ n := by
  simpa using antichain_bound hk hF hanti

/-- **Theorem 2** (and abstract): `s_k(n) ≤ (n+1) c_kⁿ`. -/
theorem sp_le {k : ℕ} (hk : 3 ≤ k) (n : ℕ) : (sp k n : ℝ) ≤ (n + 1) * ck k ^ n := by
  obtain ⟨F, hF, hcard⟩ := exists_card_eq_sp (n := n) (by omega : 1 ≤ k)
  rw [← hcard]
  simpa using card_le_succ_mul hk hF

/-- **Theorem 1, antichains, for `[n]`.** -/
theorem cap_antichain_bound_fin {μ : ℝ} (hμ : capCapacity ≤ μ) {n : ℕ}
    {F : Finset (Finset (Fin n))} (hF : SunflowerFree 3 F)
    (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n)))) :
    (F.card : ℝ) ≤ ((1 + μ) / 2) ^ n := by
  simpa using cap_antichain_bound hμ hF hanti

/-- **Theorem 1** (and abstract): `s_3(n) ≤ (n+1) ((1 + μ)/2)ⁿ` for every upper bound `μ` on the cap-set
capacity. -/
theorem sp_three_le_cap {μ : ℝ} (hμ : capCapacity ≤ μ) (n : ℕ) :
    (sp 3 n : ℝ) ≤ (n + 1) * ((1 + μ) / 2) ^ n := by
  obtain ⟨F, hF, hcard⟩ := exists_card_eq_sp (n := n) (by norm_num : 1 ≤ 3)
  rw [← hcard]
  simpa using cap_bound hμ hF

/-- An upper bound on the cap-set capacity is at least `1`. -/
lemma one_le_of_capCapacity_le {μ : ℝ} (hμ : capCapacity ≤ μ) : 1 ≤ μ := by
  have h := capNum_le_pow hμ 1
  have h1 : (1 : ℝ) ≤ capNum 1 := by exact_mod_cast one_le_capNum 1
  simp only [pow_one] at h
  linarith

/-! ## Asymptotic forms `s(n) ≤ base^{n + o(n)}` (extra corollary, not stated in the paper) -/

lemma tendsto_succ_rpow_inv :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have h := tendsto_rpow_div_mul_add 1 1 (-1) (by norm_num)
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  refine (h.comp h2).congr fun n => ?_
  show ((n : ℝ) + 1) ^ (1 / (1 * ((n : ℝ) + 1) + -1)) = _
  congr 2
  ring

/-- If `s(n) ≤ (n+1) cⁿ` then `limsup s(n)^{1/n} ≤ c`, i.e. `s(n) ≤ c^{n + o(n)}`. -/
theorem limsup_rpow_le {s : ℕ → ℕ} {c : ℝ} (hc : 0 < c) (h : ∀ n, (s n : ℝ) ≤ (n + 1) * c ^ n) :
    limsup (fun n : ℕ => (s n : ℝ) ^ (1 / (n : ℝ))) atTop ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
  have hev : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1) ^ (1 / (n : ℝ)) < 1 + ε / c :=
    (tendsto_order.1 tendsto_succ_rpow_inv).2 _ (by have : 0 < ε / c := div_pos hε hc; linarith)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  calc (s n : ℝ) ^ (1 / (n : ℝ)) ≤ (((n : ℝ) + 1) * c ^ n) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (h n) (by positivity)
    _ = ((n : ℝ) + 1) ^ (1 / (n : ℝ)) * c := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast c n,
          ← Real.rpow_mul hc.le, mul_one_div_cancel hnR.ne', Real.rpow_one]
    _ ≤ (1 + ε / c) * c := mul_le_mul_of_nonneg_right hn.le hc.le
    _ = c + ε := by field_simp

/-- Asymptotic form of Theorem 2 (not stated in the paper): `limsup s_k(n)^{1/n} ≤ c_k`, i.e.
`s_k(n) ≤ c_k^{n + o(n)}`. -/
theorem limsup_sp_le {k : ℕ} (hk : 3 ≤ k) :
    limsup (fun n : ℕ => (sp k n : ℝ) ^ (1 / (n : ℝ))) atTop ≤ ck k :=
  limsup_rpow_le (by unfold ck; have := bk_pos hk; positivity) (sp_le hk)

/-- Asymptotic form of Theorem 1 (not stated in the paper): `limsup s_3(n)^{1/n} ≤ (1 + μ)/2`,
i.e. `s_3(n) ≤ ((1 + μ)/2)^{n + o(n)}`. -/
theorem limsup_sp_three_le_cap {μ : ℝ} (hμ : capCapacity ≤ μ) :
    limsup (fun n : ℕ => (sp 3 n : ℝ) ^ (1 / (n : ℝ))) atTop ≤ (1 + μ) / 2 := by
  have := one_le_of_capCapacity_le hμ
  exact limsup_rpow_le (by linarith) (sp_three_le_cap hμ)

/-! ## Minimality of `ρ^k = bk k` -/

/-- `ρ^k = bk k` is the minimum of `1 + z - z^α` on `(0, 1]`, attained at `z = α^{k/2}`; with
`z = t^k` this is the minimum of `1 + t^k - t^{k-2}`, attained at `t = √(1 - 2/k)`. -/
theorem bk_le {k : ℕ} (hk : 3 ≤ k) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    bk k ≤ 1 + z - z ^ alpha k := by
  have hρ0 := z_pos hk
  have hα0 := alpha_pos hk
  have hα1 := (alpha_lt_one hk).le
  have hb := rpow_one_add_le_one_add_mul_self (s := z / zk k - 1)
    (by have : 0 < z / zk k := div_pos hz0 hρ0; linarith) (p := alpha k) hα0.le hα1
  rw [show 1 + (z / zk k - 1) = z / zk k by ring, div_rpow hz0.le hρ0.le,
    div_le_iff₀ (rpow_pos_of_pos hρ0 _)] at hb
  have hρeq : alpha k * zk k ^ alpha k = zk k := (z_eq hk).symm
  have key : (1 + alpha k * (z / zk k - 1)) * zk k ^ alpha k = zk k ^ alpha k + z - zk k := by
    calc (1 + alpha k * (z / zk k - 1)) * zk k ^ alpha k
        = zk k ^ alpha k + (alpha k * zk k ^ alpha k) * (z / zk k) -
            alpha k * zk k ^ alpha k := by ring
      _ = zk k ^ alpha k + zk k * (z / zk k) - zk k := by rw [hρeq]
      _ = zk k ^ alpha k + z - zk k := by field_simp
  unfold bk
  linarith

/-- The value of `1 + z - z^α` at `z = α^{k/2}` is `ρ^k = bk k`. -/
theorem bk_eq_at_z (k : ℕ) : 1 + zk k - zk k ^ alpha k = bk k := rfl

/-! ## Closed forms of the constants -/

lemma alpha_three : alpha 3 = 1 / 3 := by unfold alpha; norm_num

lemma z_three_rpow : zk 3 ^ alpha 3 = 1 / Real.sqrt 3 := by
  rw [zA_eq (le_refl 3), alpha_three]
  have h : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
  rw [h, sqrt_eq_rpow, one_div, inv_rpow (by norm_num), ← one_div]

/-- `c_3 = 1 + (1 - 2/(3√3))^{1/3}`. -/
theorem ck_three : ck 3 = 1 + (1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3 : ℝ)) := by
  have hB : bk 3 = 1 - 2 / (3 * Real.sqrt 3) := by
    rw [bk_eq (le_refl 3), z_three_rpow]
    push_cast
    field_simp
  unfold ck
  rw [hB]
  norm_num

/-- `c_4 = 1 + (3/4)^{1/4}`. -/
theorem ck_four : ck 4 = 1 + (3 / 4 : ℝ) ^ (1 / (4 : ℝ)) := by
  have hα : alpha 4 = 1 / 2 := by unfold alpha; norm_num
  have hρα : zk 4 ^ alpha 4 = 1 / 2 := by
    rw [zA_eq (by norm_num), hα]
    norm_num
  unfold ck
  rw [bk_eq (by norm_num), hρα]
  norm_num

/-! ## Numerical values and the large-`k` behaviour -/

/-- `c_3 = 1.850449…`: `1.850449 < c_3 < 1.85045`. -/
theorem ck_three_bounds : (1.850449 : ℝ) < ck 3 ∧ ck 3 < 1.85045 := by
  rw [ck_three]
  have h3 : (1.7320508 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3' : Real.sqrt 3 < 1.7320509 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs0 : 0 < Real.sqrt 3 := by positivity
  have hB1 : (0.850449 : ℝ) ^ 3 < 1 - 2 / (3 * Real.sqrt 3) := by
    have : 2 / (3 * Real.sqrt 3) < 2 / (3 * 1.7320508) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    norm_num at this ⊢; linarith
  have hB2 : 1 - 2 / (3 * Real.sqrt 3) < (0.85045 : ℝ) ^ 3 := by
    have : 2 / (3 * 1.7320509) < 2 / (3 * Real.sqrt 3) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    norm_num at this ⊢; linarith
  have hBpos : 0 < 1 - 2 / (3 * Real.sqrt 3) := lt_trans (by norm_num) hB1
  have hy0 : 0 ≤ (1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3 : ℝ)) := rpow_nonneg hBpos.le _
  have hy3 : ((1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3 : ℝ))) ^ 3 = 1 - 2 / (3 * Real.sqrt 3) := by
    rw [← rpow_natCast, ← rpow_mul hBpos.le]; norm_num
  constructor
  · by_contra h
    push_neg at h
    have h' : (1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3 : ℝ)) ≤ 0.850449 := by linarith
    have := pow_le_pow_left₀ hy0 h' 3
    linarith
  · by_contra h
    push_neg at h
    have h' : (0.85045 : ℝ) ≤ (1 - 2 / (3 * Real.sqrt 3)) ^ (1 / (3 : ℝ)) := by linarith
    have := pow_le_pow_left₀ (by norm_num) h' 3
    linarith

/-- `c_4 = 1.930604…`: `1.930604 < c_4 < 1.930605`. -/
theorem ck_four_bounds : (1.930604 : ℝ) < ck 4 ∧ ck 4 < 1.930605 := by
  rw [ck_four]
  have hy0 : 0 ≤ (3 / 4 : ℝ) ^ (1 / (4 : ℝ)) := rpow_nonneg (by norm_num) _
  have hy4 : ((3 / 4 : ℝ) ^ (1 / (4 : ℝ))) ^ 4 = 3 / 4 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  constructor
  · by_contra h
    push_neg at h
    have h' : (3 / 4 : ℝ) ^ (1 / (4 : ℝ)) ≤ 0.930604 := by linarith
    have := pow_le_pow_left₀ hy0 h' 4
    norm_num at this
    linarith
  · by_contra h
    push_neg at h
    have h' : (0.930605 : ℝ) ≤ (3 / 4 : ℝ) ^ (1 / (4 : ℝ)) := by linarith
    have := pow_le_pow_left₀ (by norm_num) h' 4
    norm_num at this
    linarith

/-- `c_3` improves the Naslund–Sawin base `3 / 2^{2/3} = 1.889881…`. -/
theorem ck_three_lt : ck 3 < 3 / 2 ^ (2 / 3 : ℝ) := by
  obtain ⟨h0, h1⟩ := ck_three_bounds
  have hw0 : (0 : ℝ) < 2 ^ (2 / 3 : ℝ) := by positivity
  have hw3 : ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 4 := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
  have hw : (2 : ℝ) ^ (2 / 3 : ℝ) < 1.5881 := by
    by_contra h
    push_neg at h
    have := pow_le_pow_left₀ (by norm_num) h 3
    rw [hw3] at this
    norm_num at this
  rw [lt_div_iff₀ hw0]
  nlinarith

/-- `c_k ≤ 2 - 2/(e k²)`. -/
theorem ck_le {k : ℕ} (hk : 3 ≤ k) : ck k ≤ 2 - 2 / (exp 1 * (k : ℝ) ^ 2) := by
  have h3 := three_le_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  have hβ : exp (-1) ≤ zk k ^ alpha k := by
    rw [zA_eq hk, rpow_def_of_pos (alpha_pos hk)]
    apply exp_le_exp.2
    have hlog := one_sub_inv_le_log_of_pos (alpha_pos hk)
    have h1 : 1 - (alpha k)⁻¹ = -2 / ((k : ℝ) - 2) := by
      unfold alpha
      have : (k : ℝ) - 2 ≠ 0 := hk2.ne'
      field_simp
      ring
    rw [h1] at hlog
    calc (-1 : ℝ) = (-2 / ((k : ℝ) - 2)) * (((k : ℝ) - 2) / 2) := by field_simp
      _ ≤ log (alpha k) * (((k : ℝ) - 2) / 2) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
  have hβ1 := zA_le_one hk
  have hu0 : 0 ≤ 2 / (k : ℝ) * zk k ^ alpha k := by
    have := zA_pos hk; positivity
  have hu1 : 2 / (k : ℝ) * zk k ^ alpha k ≤ 1 := by
    have : 2 / (k : ℝ) ≤ 1 := by rw [div_le_one hk0]; linarith
    calc 2 / (k : ℝ) * zk k ^ alpha k ≤ 1 * 1 :=
          mul_le_mul this hβ1 (zA_pos hk).le zero_le_one
      _ = 1 := one_mul 1
  have hbern := rpow_one_add_le_one_add_mul_self (s := -(2 / (k : ℝ) * zk k ^ alpha k))
    (by linarith) (p := 1 / (k : ℝ)) (by positivity) (by rw [div_le_one hk0]; linarith)
  have hcmp : 2 / (exp 1 * (k : ℝ) ^ 2) ≤ 1 / (k : ℝ) * (2 / k * zk k ^ alpha k) := by
    have he : 2 / (exp 1 * (k : ℝ) ^ 2) = 1 / (k : ℝ) * (2 / k * exp (-1)) := by
      rw [exp_neg]; field_simp
    rw [he]
    gcongr
  unfold ck
  rw [bk_eq hk]
  have : (1 : ℝ) - 2 / k * zk k ^ alpha k = 1 + -(2 / k * zk k ^ alpha k) := by ring
  rw [this]
  linarith

/-- `(1 - 2/k)^{(k-2)/2} ≥ e^{-1}`. -/
theorem exp_neg_one_le {k : ℕ} (hk : 3 ≤ k) :
    exp (-1) ≤ (1 - 2 / (k : ℝ)) ^ (((k : ℝ) - 2) / 2) := by
  have h3 := three_le_cast hk
  have hk2 : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  rw [← alpha_eq, rpow_def_of_pos (alpha_pos hk)]
  apply exp_le_exp.2
  have hlog := one_sub_inv_le_log_of_pos (alpha_pos hk)
  have h1 : 1 - (alpha k)⁻¹ = -2 / ((k : ℝ) - 2) := by
    unfold alpha
    have : (k : ℝ) - 2 ≠ 0 := hk2.ne'
    field_simp
    ring
  rw [h1] at hlog
  calc (-1 : ℝ) = (-2 / ((k : ℝ) - 2)) * (((k : ℝ) - 2) / 2) := by field_simp
    _ ≤ log (alpha k) * (((k : ℝ) - 2) / 2) := mul_le_mul_of_nonneg_right hlog (by positivity)

/-- `c_k = 2 - 2/(e k²) + O(k⁻³)`, with the explicit bound
`|c_k - (2 - 2/(e k²))| ≤ 16/k³` for every `k ≥ 3`. -/
theorem ck_asymptotic {k : ℕ} (hk : 3 ≤ k) :
    |ck k - (2 - 2 / (exp 1 * (k : ℝ) ^ 2))| ≤ 16 / (k : ℝ) ^ 3 := by
  have h3 := three_le_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hup := ck_le hk
  rw [abs_le]
  refine ⟨?_, by have : (0 : ℝ) ≤ 16 / (k : ℝ) ^ 3 := by positivity
                 linarith⟩
  -- notation
  set β := zk k ^ alpha k with hβdef
  set E := exp (-1) with hE
  have hβ0 : 0 < β := zA_pos hk
  have hβ1 : β ≤ 1 := zA_le_one hk
  have he2 : 2 ≤ exp 1 := by have := add_one_le_exp (1 : ℝ); linarith
  have hE0 : 0 < E := exp_pos _
  have hEhalf : E ≤ 1 / 2 := by
    rw [hE, exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hEe : 2 / (exp 1 * (k : ℝ) ^ 2) = 2 * E / (k : ℝ) ^ 2 := by
    rw [hE, exp_neg]; field_simp
  -- `β ≤ e^{-1} (1 + 4/k)`
  have hβup : β ≤ E * (1 + 4 / k) := by
    have hlogα : log (alpha k) ≤ -2 / k := by
      have := log_le_sub_one_of_pos (alpha_pos hk)
      rw [alpha_eq] at this ⊢
      have h2 : (-2 : ℝ) / k = 1 - 2 / k - 1 := by ring
      rw [h2]
      exact this
    have hexp1 : β ≤ exp (-1 + 2 / k) := by
      rw [hβdef, zA_eq hk, rpow_def_of_pos (alpha_pos hk)]
      apply exp_le_exp.2
      have hk2 : (0 : ℝ) ≤ ((k : ℝ) - 2) / 2 := by
        have : (0 : ℝ) ≤ (k : ℝ) - 2 := by linarith
        positivity
      calc log (alpha k) * (((k : ℝ) - 2) / 2) ≤ (-2 / k) * (((k : ℝ) - 2) / 2) :=
            mul_le_mul_of_nonneg_right hlogα hk2
        _ = -1 + 2 / k := by field_simp; ring
    have hx : |(2 / (k : ℝ))| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one hk0]; linarith
    have hb := Real.exp_bound hx (n := 1) (by norm_num)
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.succ_eq_add_one, zero_add, mul_one] at hb
    have hexp2 : exp (2 / (k : ℝ)) ≤ 1 + 4 / k := by
      have := (abs_le.1 hb).2
      rw [abs_of_pos (by positivity : (0 : ℝ) < 2 / k)] at this
      have h' : 2 / (k : ℝ) * (1 + 1) = 4 / k := by ring
      linarith
    calc β ≤ exp (-1 + 2 / k) := hexp1
      _ = E * exp (2 / k) := by rw [hE, exp_add]
      _ ≤ E * (1 + 4 / k) := mul_le_mul_of_nonneg_left hexp2 hE0.le
  -- `u = (2/k) β`
  set u := 2 / (k : ℝ) * β with hu
  have hu0 : 0 ≤ u := by positivity
  have hu2k : u ≤ 2 / k := by
    calc u ≤ 2 / (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hβ1 (by positivity)
      _ = 2 / k := mul_one _
  have hu23 : u ≤ 2 / 3 := by
    calc u ≤ 2 / k := hu2k
      _ ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
  -- `(1 - u)^{1/k} ≥ 1 - (u + 3u²)/k`
  have h1u : 0 < 1 - u := by linarith
  have hlog : -(u + 3 * u ^ 2) ≤ log (1 - u) := by
    have := one_sub_inv_le_log_of_pos h1u
    have hfrac : u / (1 - u) ≤ u + 3 * u ^ 2 := by
      rw [div_le_iff₀ h1u]
      nlinarith [sq_nonneg u, mul_nonneg (sq_nonneg u) (by linarith : (0 : ℝ) ≤ 2 - 3 * u)]
    have heq : 1 - (1 - u)⁻¹ = -(u / (1 - u)) := by field_simp; ring
    linarith
  have hroot : 1 - (u + 3 * u ^ 2) / k ≤ (1 - u) ^ (1 / (k : ℝ)) := by
    rw [rpow_def_of_pos h1u]
    have := add_one_le_exp (log (1 - u) * (1 / (k : ℝ)))
    have h2 : -(u + 3 * u ^ 2) * (1 / (k : ℝ)) ≤ log (1 - u) * (1 / (k : ℝ)) :=
      mul_le_mul_of_nonneg_right hlog (by positivity)
    have h4 : -(u + 3 * u ^ 2) * (1 / (k : ℝ)) = -((u + 3 * u ^ 2) / k) := by ring
    linarith
  -- estimates for `u/k` and `3u²/k`
  have hA : u / k ≤ 2 * E / (k : ℝ) ^ 2 + 4 / (k : ℝ) ^ 3 := by
    have : u ≤ 2 / (k : ℝ) * (E * (1 + 4 / k)) := mul_le_mul_of_nonneg_left hβup (by positivity)
    have h' : 2 / (k : ℝ) * (E * (1 + 4 / k)) / k = 2 * E / (k : ℝ) ^ 2 + 8 * E / (k : ℝ) ^ 3 := by
      field_simp; ring
    have h'' : 8 * E / (k : ℝ) ^ 3 ≤ 4 / (k : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (by positivity); linarith
    calc u / k ≤ 2 / (k : ℝ) * (E * (1 + 4 / k)) / k := div_le_div_of_nonneg_right this hk0.le
      _ = _ := h'
      _ ≤ _ := by linarith
  have hB : 3 * u ^ 2 / k ≤ 12 / (k : ℝ) ^ 3 := by
    have hsq : u ^ 2 ≤ (2 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ hu0 hu2k 2
    calc 3 * u ^ 2 / k ≤ 3 * (2 / (k : ℝ)) ^ 2 / k := by gcongr
      _ = 12 / (k : ℝ) ^ 3 := by field_simp; ring
  have hck : ck k = 1 + (1 - u) ^ (1 / (k : ℝ)) := by
    unfold ck; rw [bk_eq hk]
  have hsplit : (u + 3 * u ^ 2) / k = u / k + 3 * u ^ 2 / k := by ring
  have h16 : (16 : ℝ) / (k : ℝ) ^ 3 = 4 / (k : ℝ) ^ 3 + 12 / (k : ℝ) ^ 3 := by ring
  rw [hck, hEe]
  linarith

end Sunflower
