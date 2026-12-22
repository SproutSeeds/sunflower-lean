module

public import FiveNumbers

@[expose] public section

open Finset Sunflower
noncomputable section
namespace Five

/- A change of one label changes a separator degree by an integer.
   Consecutive powers of z leave an open interval of forbidden ratios. -/
private lemma latticeStep {v w : ℝ} {a b : ℕ} (hw : 0 < w)
    (h : v * z^a = w * z^b) : v ≤ z*w ∨ w ≤ v := by
  rcases lt_or_ge a b with hab | hab
  · left
    apply le_of_mul_le_mul_right _ (pow_pos zpos a)
    rw [h, mul_comm z w, mul_assoc, ← pow_succ']
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one zpos.le zlt.le (show a+1 ≤ b from hab)) hw.le
  · right
    apply le_of_mul_le_mul_right _ (pow_pos zpos a)
    rw [h]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one zpos.le zlt.le hab) hw.le

private lemma latticeQBounds : 0.615098 ≤ q ∧ q ≤ 0.6151 := by
  unfold q
  constructor <;> linarith only [zlo, zhi]

private lemma latticeTBounds : 0.5057 ≤ T ∧ T ≤ 0.505724 := by
  unfold T β
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith only [zlo]
  · rw [div_le_iff₀ (by norm_num)]
    linarith only [zhi]

private lemma latticeUBounds : 0.6867 ≤ U ∧ U ≤ 1 := by
  unfold U β
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith only [zlo]
  · rw [div_le_iff₀ (by norm_num)]
    linarith only [zhi]

private lemma latticeGap {x y d : ℝ} {a b : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hd : 0.4 ≤ d) (hd' : d ≤ 0.6151) (h : d*y*z^a = x*z^b) :
    y ≤ 0.5*x ∨ 1.6257*x ≤ y := by
  rcases latticeStep hx h with hsmall | hlarge
  · left
    linarith only [hx, hsmall, mul_le_mul_of_nonneg_right zhi hx.le,
      mul_le_mul_of_nonneg_right hd hy.le]
  · right
    linarith only [hx, hlarge, mul_le_mul_of_nonneg_right hd' hy.le]

private lemma latticeGapA {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : ∃ a b : ℕ, q*y*z^a = x*z^b ∨ q*y*z^a = T*x*z^b) :
    y ≤ 0.8222*x ∨ 1.6*x ≤ y := by
  obtain ⟨ql, qu⟩ := latticeQBounds
  obtain ⟨tl, tu⟩ := latticeTBounds
  obtain ⟨a, b, h | h⟩ := h
  · rcases latticeGap hx hy (by linarith only [ql]) qu h with h' | h'
    · left; linarith only [hx, h']
    · right; linarith only [hx, h']
  · rcases latticeStep (mul_pos qpos hy) h.symm with h' | h'
    · right
      have hzq := mul_le_mul zhi (mul_le_mul_of_nonneg_right qu hy.le)
        (mul_pos qpos hy).le (by norm_num)
      linarith only [hx, h', hzq, mul_le_mul_of_nonneg_right tl hx.le]
    · left
      linarith only [hx, h', mul_le_mul_of_nonneg_right ql hy.le,
        mul_le_mul_of_nonneg_right tu hx.le]

private lemma latticeGapB {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : ∃ a b : ℕ, q*y*z^a = x*z^b ∨ U*q*y*z^a = x*z^b) :
    y ≤ 0.5*x ∨ 1.6257*x ≤ y := by
  obtain ⟨ql, qu⟩ := latticeQBounds
  obtain ⟨ul, uu⟩ := latticeUBounds
  obtain ⟨a, b, h | h⟩ := h
  · exact latticeGap hx hy (by linarith only [ql]) qu h
  · have hl : 0.4 ≤ U*q :=
      le_trans (by norm_num) (mul_le_mul ul ql (by norm_num) Upos.le)
    have hu : U*q ≤ 0.6151 := (mul_le_of_le_one_left qpos.le uu).trans qu
    exact latticeGap hx hy hl hu h

/- The tangent to c (2+r)^3 - (12/5)^3 r at r=k lies above zero
   on the indicated side of the endpoint. Keep the identity homogeneous
   to avoid dividing by the smaller of the two scores. -/
private lemma latticeTangent {x y c C : ℝ} (k : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 ≤ c) (hC : c ≤ C) (hk : 0 ≤ k)
    (hval : (3*(4/5:ℝ))^3*k ≤ c*(2+k)^3)
    (hslope : 0 ≤ (3*c*(2+k)^2 - (3*(4/5:ℝ))^3)*(y-k*x)) :
    (3*(4/5:ℝ))^3 * (x^2*y) ≤ C * (2*x+y)^3 := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hC (show 0 ≤ (2*x+y)^3 by positivity))
  apply sub_nonneg.mp
  have hid :
      c*(2*x+y)^3 - (3*(4/5:ℝ))^3 * (x^2*y) =
        (c*(2+k)^3 - (3*(4/5:ℝ))^3*k)*x^3 +
        (3*c*(2+k)^2 - (3*(4/5:ℝ))^3)*(y-k*x)*x^2 +
        c*(y-k*x)^2*((6+2*k)*x+y) := by ring
  rw [hid]
  exact add_nonneg (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hval) (by positivity))
    (mul_nonneg hslope (sq_nonneg x))) (by positivity)

/-- Three completions, one score with coefficient T. -/
lemma latticeA {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : ∃ a b : ℕ, q*y*z^a = x*z^b ∨ q*y*z^a = T*x*z^b) :
    (3*(4/5:ℝ))^3 * (x^2*y) ≤ T * (2*x+y)^3 := by
  rcases latticeGapA hx hy h with hs | hl
  · apply latticeTangent 0.8222 hx hy (by norm_num) latticeTBounds.1 (by norm_num)
      (by norm_num)
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (sub_nonpos.mpr hs)
  · apply latticeTangent 1.6 hx hy (by norm_num) latticeTBounds.1 (by norm_num)
      (by norm_num)
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hl)

/-- Three completions, two scores with coefficient U. -/
lemma latticeB {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : ∃ a b : ℕ, q*y*z^a = x*z^b ∨ U*q*y*z^a = x*z^b) :
    (3*(4/5:ℝ))^3 * (x^2*y) ≤ U^2 * (2*x+y)^3 := by
  have hC : (0.6867:ℝ)^2 ≤ U^2 := pow_le_pow_left₀ (by norm_num) latticeUBounds.1 2
  rcases latticeGapB hx hy h with hs | hl
  · apply latticeTangent 0.5 hx hy (by norm_num) hC (by norm_num) (by norm_num)
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (sub_nonpos.mpr hs)
  · apply latticeTangent 1.6257 hx hy (by norm_num) hC (by norm_num) (by norm_num)
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hl)

/-- Two ordinary completions when the third is exceptional. -/
lemma latticePair {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : ∃ a b : ℕ, q*y*z^a = x*z^b ∨ U*q*y*z^a = x*z^b) :
    (2 * (1.027:ℝ))^2 * (x*y) ≤ (x+y)^2 := by
  have hgap : 0 ≤ (y - 5/8*x)*(y - 8/5*x) := by
    rcases latticeGapB hx hy h with hs | hl
    · apply mul_nonneg_of_nonpos_of_nonpos <;> linarith only [hx, hs]
    · apply mul_nonneg <;> linarith only [hx, hl]
  linarith only [hgap, mul_pos hx hy]

end Five

#print axioms Five.latticeA
#print axioms Five.latticeB
#print axioms Five.latticePair
