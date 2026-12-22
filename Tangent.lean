module

public import Sunflower

@[expose] public section

/- Taylor bounds without an asymptotic remainder. The interval starts
   at L > 0. The upper bound has the sharp coefficient 1/(2L). -/
open Real Set
noncomputable section
namespace Scale

lemma log_diff {L x y : ℝ} (hl : 0 < L) (hx : L ≤ x) (h : x ≤ y) :
    log y - log x ≤ (y-x)/L := by
  have hp := hl.trans_le hx
  have hq := hp.trans_le h
  rw [← Real.log_div hq.ne' hp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hq hp)).trans ?_
  rw [div_sub_one hp.ne']
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr h) hl hx

lemma change_log {L x y W : ℝ} (hl : 0 < L) (hx : L ≤ x) (hy : L ≤ y)
    (h : |y-x| ≤ W) : log y - log x ≤ W/L := by
  rcases le_total x y with hxy|hyx
  · exact (log_diff hl hx hxy).trans (div_le_div_of_nonneg_right (abs_le.mp h).2 hl.le)
  · exact (sub_nonpos.mpr (log_le_log (hl.trans_le hy) hyx)).trans
      (div_nonneg ((abs_nonneg _).trans h) hl.le)

lemma tangent_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y*log x + y - x ≤ y*log y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne', div_sub_one hy.ne'] at h
  linarith only [(le_div_iff₀ hy).mp h]

theorem tangent_upper {L x y : ℝ} (hl : 0 < L) (hx : L ≤ x) (hy : L ≤ y) :
    y*log y ≤ y*log x + y - x + (y-x)^2/(2*L) := by
  let f := fun u : ℝ => u*log u - (u-x)^2/(2*L)
  have der : ∀ u : ℝ, L ≤ u → HasDerivAt f (log u + 1 - (u-x)/L) u := by
    intro u hu
    have he := (hl.trans_le hu).ne'
    have h₁ := (hasDerivAt_id' u).mul (Real.hasDerivAt_log he)
    have h₂ := (((hasDerivAt_id' u).sub_const x).pow 2).div_const (2*L)
    convert h₁.sub h₂ using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
  have slope : ∀ a b, L ≤ a → a < b →
      ∃ z ∈ Ioo a b, log z + 1 - (z-x)/L = (f b - f a)/(b-a) := by
    intro a b ha hab
    have hd : DifferentiableOn ℝ f (Icc a b) :=
      fun u hu => (der u (ha.trans hu.1)).differentiableAt.differentiableWithinAt
    obtain ⟨z,hz,h⟩ := exists_deriv_eq_slope f hab hd.continuousOn
      (hd.mono Ioo_subset_Icc_self)
    exact ⟨z,hz,(der z (ha.trans hz.1.le)).deriv.symm.trans h⟩
  have sub : f y - f x ≤ (log x + 1)*(y-x) := by
    rcases lt_trichotomy x y with h|h|h
    · obtain ⟨z,hz,he⟩ := slope _ _ hx h
      apply (div_le_iff₀ (sub_pos.mpr h)).mp
      rw [← he]
      linarith only [log_diff hl hx hz.1.le]
    · simp [h]
    · obtain ⟨z,hz,he⟩ := slope _ _ hy h
      have h' : log x + 1 ≤ (f x - f y)/(x-y) := by
        rw [← he]
        linarith only [log_diff hl (hy.trans hz.1.le) hz.2.le,
          show (x-z)/L = -((z-x)/L) by ring]
      linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp h']
  simp only [f, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] at sub
  linarith only [sub]

#print axioms Scale.tangent_upper
end Scale
