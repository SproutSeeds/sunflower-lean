module

public import FivePartition
public import FiveAverage

@[expose] public section

/- The master double count is due to Stefano Della Fiore. The final
   specialization uses his normalization and the parameter calculation
   of the earlier local rank estimate. See UPSTREAM-LICENSE. -/
open Finset Sunflower Transfer
noncomputable section
namespace Five

variable {α : Type*} [Fintype α] [DecidableEq α]

def score (F : Finset (Finset α)) (A S H : Finset α) : ℝ :=
  (z ^ up F A S H + β * z ^ dn F A S H) / (1+β)

lemma upper (F : Finset (Finset α)) {S H : Finset α} (hSH : S ⊆ H) :
    ∑ A ∈ interval F S H, score F A S H ≤ 1 * (1+z)^(H.card - S.card) := by
  have hb := βpos
  have a : ∑ A ∈ interval F S H, z ^ up F A S H ≤ (1+z)^(H \ S).card :=
    Oriented.directional card (interval_mem_bounds F S H) zpos.le zlt.le
  have d : ∑ A ∈ interval F S H, z ^ dn F A S H ≤ (1+z)^(H \ S).card :=
    Oriented.directional (fun X => OrderDual.toDual X.card)
      (interval_mem_bounds F S H) zpos.le zlt.le
  simp only [score, ← sum_div, sum_add_distrib, ← mul_sum]
  rw [← card_sdiff_of_subset hSH, div_le_iff₀ (by positivity)]
  linarith only [a, mul_le_mul_of_nonneg_left d hb.le]

lemma lower {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    {A S : Finset α} (hA : A ∈ F) (hSA : S ⊆ A) :
    4/5 * ((3*ρ^2)^(Fintype.card α - A.card) * t^(A.card-S.card)) ≤
    ∑ H ∈ univ.filter (A ⊆ ·), (2*q)^(Fintype.card α - H.card) * score F A S H := by
  let g := fun H => value (scale A S) (entry F A S H)
  have hg := bridge A (fun H => adjusted (scale A S) (entry F A S H))
    (assignments hF hA hSA) (full_ground hF hA hSA)
  have hv := uncharge hF hA g hg
  have hv' := mul_le_mul_of_nonneg_left hv
    (pow_pos (by norm_num : (0:ℝ) < 3) (Fintype.card α - A.card)).le
  rw [to_slots A (by norm_num) g] at hv'
  have hp := scale_pos A S
  have h := mul_le_mul_of_nonneg_right hv' hp.le
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · unfold scale
    rw [mul_pow]
    ring
  · rw [sum_mul]
    refine sum_congr rfl fun H _ => ?_
    have hb := βpos
    simp only [g, value, entry, score, mul_pow, show (3:ℝ)-1=2 by norm_num]
    field_simp

/-- The weighted bound retains a parameter for the distribution of sizes.
    There are no restrictions on the family besides the forbidden triple. -/
theorem weighted {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    {x : ℝ} (hx : t ≤ x * (3*ρ^2)) :
    ∑ A ∈ F, x^A.card ≤ (5/4) * (x+ρ)^Fintype.card α := by
  let M := 3*ρ^2
  have hr := ρpos
  have hq := qpos
  have hm : 0 < M := by unfold M; positivity
  have h := master F (score F) (x*M-t) (2*q) t M (1+z) 1 (4/5) (sub_nonneg.mpr hx)
    (by positivity) (fun _ hA _ hS => lower hF hA hS) (fun _ _ hS => upper F hS)
  have hsum : x*M-t + 2*q + (1+z) = (x+ρ)*M := by
    unfold M
    linarith only [ρcube, z_eq, show q = 1 - 2*z from rfl]
  rw [sub_add_cancel, hsum, one_mul, mul_pow (x+ρ) M] at h
  have eq : ∑ A ∈ F, (x*M)^A.card * M^(Fintype.card α - A.card) =
      (∑ A ∈ F, x^A.card) * M^Fintype.card α := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun A _ => ?_
    rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' (card_le_univ A)]
  rw [eq] at h
  apply le_of_mul_le_mul_right _ (pow_pos hm (Fintype.card α))
  linear_combination (5/4:ℝ)*h

/-- Three petals, mixed sizes, any ground set, including zero points. -/
theorem family_bound {F : Finset (Finset α)} (hF : SunflowerFree 3 F) :
    (F.card:ℝ) ≤ (5/4) * ck 3 ^ Fintype.card α := by
  have ha : t ≤ 1*(3*ρ^2) := by
    have hl := ck_three_bounds.1
    rw [← base_eq] at hl
    nlinarith only [hl, tlt]
  simpa only [base_eq, one_pow, sum_const, nsmul_eq_mul, mul_one] using weighted hF ha

theorem sp_bound (n : ℕ) : (sp 3 n:ℝ) ≤ (5/4) * ck 3 ^ n := by
  obtain ⟨F,hF,hcard⟩ := exists_card_eq_sp (n := n) (by decide : 1 ≤ 3)
  rw [← hcard]
  simpa only [Fintype.card_fin] using family_bound hF

theorem strict_improvement (n : ℕ) :
    (5/4:ℝ) * ck 3 ^ n < 3 / (4:ℝ) ^ (1/(3:ℝ)) * ck 3 ^ n := by
  have hp : (0:ℝ) < ck 3 := by linarith [ck_three_bounds.1]
  apply mul_lt_mul_of_pos_right _ (pow_pos hp _)
  change (5/4:ℝ) < 3 / Oriented.gain
  have h : Oriented.gain < 2 := by
    by_contra! he
    have h' := pow_le_pow_left₀ (by norm_num) he 3
    linarith [Oriented.gain_cube]
  rw [lt_div_iff₀ Oriented.gain_pos]
  linarith

/-- A corollary with an explicit ground size constraint. -/
theorem bounded_ground {m : ℕ} {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    (hm : ∀ A ∈ F, A.card ≤ m) (hn : Fintype.card α ≤ 3*m) :
    (F.card:ℝ) ≤ 5/4 * ((27/4) * (ck 3 - 1)^2)^m := by
  have hr := ρpos
  have ha : t ≤ (ρ/2)*(3*ρ^2) := by
    have hsmall : t ≤ 2/3 := by nlinarith [tsq]
    linarith only [ρcube, z_eq, hsmall, show q = 1-2*z from rfl]
  have hx : ρ/2 ≤ 1 := by linarith [base_eq, ck_three_bounds.2]
  have hxr : 1 ≤ ρ/2 + ρ := by linarith [base_eq, ck_three_bounds.1]
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < ρ/2 by positivity) m)
  calc
    _ = ∑ _A ∈ F, (ρ/2)^m := by simp
    _ ≤ ∑ A ∈ F, (ρ/2)^A.card := sum_le_sum fun A hA =>
      pow_le_pow_of_le_one (by positivity) hx (hm A hA)
    _ ≤ _ := weighted hF ha
    _ ≤ (5/4) * (ρ/2+ρ)^(3*m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hxr hn) (by norm_num)
    _ = _ := by
      rw [pow_mul, mul_assoc, ← mul_pow, ← base_eq]
      congr 2
      ring

end Five
