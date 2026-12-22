module

public import Sunflower

@[expose] public section
/- Constants for the two order count. Decimal literals in the inequalities
   below are exact rationals in the real field. -/
noncomputable section
namespace Five

def t : ℝ := Real.sqrt (1 - 2 / 3)
def z : ℝ := t ^ 3
def q : ℝ := 1 - 2*z
def β : ℝ := 3169 / 5000
def T : ℝ := (z+β)/(1+β)
def U : ℝ := (1+β*z)/(1+β)

lemma tpos : 0 < t := Real.sqrt_pos.2 (by norm_num)
lemma tsq : t^2 = 1/3 := by
  unfold t
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

lemma z_eq : z = t/3 := by rw [z, pow_succ, tsq]; ring
lemma zlo : (0.192450:ℝ) ≤ z := by
  rw [z_eq]
  nlinarith [tsq, tpos]
lemma zhi : z ≤ (0.192451:ℝ) := by
  rw [z_eq]
  nlinarith [tsq, tpos]
lemma zpos : 0 < z := by linarith [zlo]
lemma zlt : z < 1 := by linarith [zhi]
lemma qpos : 0 < q := by unfold q; linarith [zhi]
lemma βpos : 0 < β := by norm_num [β]
lemma Tpos : 0 < T := by
  have := βpos
  have := zpos
  unfold T
  positivity
lemma Upos : 0 < U := by
  have := βpos
  have := zpos
  unfold U
  positivity
end Five
