module

public import BinaryEmit
public import StepRate
public import CapBridge

@[expose] public section

open Finset Sunflower Filter
namespace Growth.Binary
open Four

def v (a : Bool) := if a then 153600485786823297 else 100000000000000000

theorem passed : ∀ a, Walk.pass book 6 worth v (scale^2) 15739519785946 scale 24 a := by
  decide +kernel

theorem nested_bound :
    1.5739519785946 < capacity ∧
    (∀ᶠ n : ℕ in atTop, (1.5739519785946:ℝ)^n < sp 3 n) := by
  have hm : 0 < v true := by decide
  have hv : ∀ a, v a ≤ v true := by decide +kernel
  have hb : book.Nodup := by decide +kernel
  obtain ⟨r,hr,hs⟩ := Walk.cert (by decide) (by decide) hm hv hb passed
  obtain ⟨c,hc,hc'⟩ := build
  have h : Step.scalable 24 r := by
    refine ⟨c*((v false:ℝ)/v true), mul_pos hc (by norm_num [v]),fun k n hk => ?_⟩
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hs k false) hc.le).trans (hc' k n hk)
  have hr' : (1.5739519785946:ℝ)^24 < r := by
    rw [show (1.5739519785946:ℝ) = ((15739519785946:ℕ):ℝ) / scale by norm_num [scale]]
    exact hr
  exact ⟨Step.capacity_gt (by norm_num) hr' (by decide) h,
    Step.eventually_big (by norm_num) hr' (by decide) h⟩

end Growth.Binary
#print axioms Growth.Binary.passed
#print axioms Growth.Binary.nested_bound
