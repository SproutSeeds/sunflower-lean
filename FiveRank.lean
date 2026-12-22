module

public import FiveBound

@[expose] public section

/- The antichain estimate below specializes Stefano Della Fiore's
   lower_rho_t and master from the proof of Theorem 2. See UPSTREAM-LICENSE.
   Combining it on the top layer with Five.weighted saves a factor on
   contributions from smaller sets. -/
open Finset Sunflower
noncomputable section
namespace Five

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Keep the size weight free in Della Fiore's antichain argument. -/
lemma weighted_antichain {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α)))
    {x : ℝ} (hx : t ≤ x * (3*ρ^2)) :
    ∑ A ∈ F, x^A.card ≤ (x+ρ)^Fintype.card α := by
  let M := 3*ρ^2
  have hr := ρpos
  have hM : 0 < M := by unfold M; positivity
  have h := master F (fun A S H => z ^ sepDeg (interval F S H) A)
    (x*M-t) (2*ρ^3) t M (1+z) 1 1 (sub_nonneg.mpr hx) (by positivity)
    (fun _ hA _ hS => by
      simpa only [z, Nat.cast_ofNat, Nat.reduceSub, pow_one, show (3:ℝ)-1=2 by norm_num] using
        lower_rho_t (by decide) hF hanti hA hS ρpos tpos tlt.le)
    (fun _ _ hSH => by
      rw [one_mul]
      exact sum_pow_sepDeg_le F hSH zpos.le zlt.le)
  have hsum : x*M-t + 2*ρ^3 + (1+z) = (x+ρ)*M := by
    unfold M
    linarith only [ρcube, z_eq, show q = 1-2*z from rfl]
  rw [sub_add_cancel, hsum, one_mul, one_mul, mul_pow (x+ρ) M] at h
  apply le_of_mul_le_mul_right _ (pow_pos hM (Fintype.card α))
  refine le_trans (le_of_eq ?_) h
  rw [Finset.sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_pow x M, mul_assoc, ← pow_add, Nat.add_sub_cancel' (card_le_univ A)]

omit [Fintype α] [DecidableEq α] in
/-- A set below the top layer has at least one spare power of x. -/
lemma layer_weight {m : ℕ} {F : Finset (Finset α)} (hm : ∀ A ∈ F, A.card ≤ m)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (F.card:ℝ) * x^m ≤ (1-x) * (∑ A ∈ layer F m, x^A.card) + x * (∑ A ∈ F, x^A.card) := by
  rw [layer, Finset.sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ _A ∈ F, x^m := by simp
    _ ≤ _ := by
      refine sum_le_sum fun A hA => ?_
      by_cases h : A.card = m
      · rw [ite_eq_left h, h]
        exact le_of_eq (by ring)
      · rw [ite_eq_right h, mul_zero, zero_add, ← pow_succ']
        exact pow_le_pow_of_le_one hx hx' (lt_of_le_of_ne (hm A hA) h)

/-- For members of size at most m on at most 3m points, apply the
    antichain estimate to the top layer and the mixed estimate to all layers. -/
theorem top_layer {m : ℕ} {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    (hm : ∀ A ∈ F, A.card ≤ m) (hn : Fintype.card α ≤ 3*m) :
    (F.card:ℝ) ≤ (1+(ck 3 - 1)/8) * ((27/4) * (ck 3 - 1)^2)^m := by
  have hr := ρpos
  have ha : t ≤ (ρ/2)*(3*ρ^2) := by
    have hsmall : t ≤ 2/3 := by nlinarith [tsq]
    linarith only [ρcube, z_eq, hsmall, show q = 1-2*z from rfl]
  have hx : ρ/2 ≤ 1 := by linarith [base_eq, ck_three_bounds.2]
  have hxr : 1 ≤ ρ/2 + ρ := by linarith [base_eq, ck_three_bounds.1]
  have htop := weighted_antichain (layer_sunflowerFree hF m) (layer_antichain F m) ha
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < ρ/2 by positivity) m)
  calc
    _ ≤ _ := layer_weight hm (by positivity) hx
    _ ≤ (1-ρ/2) * (ρ/2+ρ)^Fintype.card α + ρ/2 * ((5/4) * (ρ/2+ρ)^Fintype.card α) :=
      add_le_add (mul_le_mul_of_nonneg_left htop (sub_nonneg.mpr hx))
        (mul_le_mul_of_nonneg_left (weighted hF ha) (by positivity))
    _ = (1+ρ/8) * (ρ/2+ρ)^Fintype.card α := by ring
    _ ≤ (1+ρ/8) * (ρ/2+ρ)^(3*m) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hxr hn) (by positivity)
    _ = _ := by
      rw [pow_mul, mul_assoc, ← mul_pow, ← base_eq, add_sub_cancel_left]
      congr 2
      ring

end Five

#print axioms Five.top_layer
