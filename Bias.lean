module

public import Sunflower

@[expose] public section

/- Two biases, no measure theory. The reciprocal parameter r means that
   each element is kept with probability 1/r. -/
open Finset
noncomputable section
namespace Transfer
variable {α : Type*} [DecidableEq α]

def av (D : Finset α) (r : ℝ) (f : Finset α → ℝ) :=
  (∑ R ∈ D.powerset, (r-1) ^ (D.card - R.card) * f R) / r ^ D.card

omit [DecidableEq α] in
lemma av_empty (r : ℝ) (f : Finset α → ℝ) : av ∅ r f = f ∅ := by simp [av]

lemma av_insert {i : α} {D : Finset α} (hi : i ∉ D) (r : ℝ) (hr : 1 ≤ r)
    (f : Finset α → ℝ) :
    av (insert i D) r f = ((r-1) * av D r f + av D r (fun R => f (insert i R))) / r := by
  unfold av
  rw [sum_powerset_insert hi, card_insert_of_notMem hi]
  have hfirst : (∑ R ∈ D.powerset, (r-1) ^ (D.card+1-R.card) * f R) =
      (r-1) * ∑ R ∈ D.powerset, (r-1) ^ (D.card-R.card) * f R := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro R hR
    have := card_le_card (mem_powerset.1 hR)
    rw [show D.card+1-R.card = D.card-R.card+1 by omega, pow_succ]
    ring
  have hsecond : (∑ R ∈ D.powerset, (r-1) ^ (D.card+1-(insert i R).card) * f (insert i R)) =
      ∑ R ∈ D.powerset, (r-1) ^ (D.card-R.card) * f (insert i R) := by
    apply sum_congr rfl
    intro R hR
    have h : i ∉ R := fun h => hi (mem_powerset.1 hR h)
    rw [card_insert_of_notMem h, Nat.add_sub_add_right]
  rw [hfirst, hsecond, pow_succ]
  have hpos : 0 < r := by linarith
  field_simp

lemma av_const (D : Finset α) {r : ℝ} (hr : 1 ≤ r) (b : ℝ) :
    av D r (fun _ => b) = b := by
  induction D using Finset.induction_on with
  | empty => exact av_empty _ _
  | insert i D hi ih =>
    rw [av_insert hi r hr, ih]
    have : 0 < r := by linarith
    field_simp
    ring

omit [DecidableEq α] in
lemma av_mono (D : Finset α) {r : ℝ} (hr : 1 ≤ r) {f g : Finset α → ℝ}
    (hle : ∀ R, f R ≤ g R) : av D r f ≤ av D r g := by
  have : 0 ≤ r := by linarith
  unfold av
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun R _ =>
    mul_le_mul_of_nonneg_left (hle R) (pow_nonneg (sub_nonneg.mpr hr) _)

omit [DecidableEq α] in
lemma av_add (D : Finset α) (r : ℝ) (f g : Finset α → ℝ) :
    av D r (fun R => f R + g R) = av D r f + av D r g := by
  simp only [av, mul_add, sum_add_distrib, add_div]

/-- Induction step. The gap after clearing denominators is proportional to
    (b-a) * (a + C*(1-(b-a))). -/
lemma step {C a b x y : ℝ} (hC : 0 < C) (ha : 0 ≤ a) (hab : a ≤ b) (hba : b ≤ a+1)
    (hx : (C+a)*x ≤ C) (hy : (C+b)*y ≤ C) :
    (C + ((C+1)*a+b)/(C+2)) * ((C*x+y)/(C+1)) ≤ C := by
  have hb := ha.trans hab
  have ux := (le_div_iff₀' (by positivity : 0 < C+a)).2 hx
  have uy := (le_div_iff₀' (by positivity : 0 < C+b)).2 hy
  calc
    _ ≤ (C + ((C+1)*a+b)/(C+2)) * ((C*(C/(C+a))+C/(C+b))/(C+1)) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left ux hC.le) uy) (by positivity)) (by positivity)
    _ ≤ C := by
      have hd : 0 ≤ C * (b-a) * (a + C * (1-(b-a))) :=
        mul_nonneg (mul_nonneg hC.le (by linarith)) (add_nonneg ha (mul_nonneg hC.le (by linarith)))
      field_simp
      nlinarith [hd]

def smooth (f : Finset α → ℝ) := ∀ R i, f R ≤ f (insert i R) ∧ f (insert i R) ≤ f R + 1

/-- A dimension independent expectation bound for a monotone function with
    increments at most one, in terms of its probability of vanishing at
    the larger inclusion probability. -/
theorem two_bias (D : Finset α) {C : ℝ} (hC : 0 < C) {f : Finset α → ℝ}
    (hn : ∀ R, 0 ≤ f R) (hs : smooth f) :
    (C + av D (C+2) f) * av D (C+1) (fun R => if f R = 0 then 1 else 0) ≤ C := by
  have hp : 1 ≤ C+2 := by linarith
  have hq : 1 ≤ C+1 := by linarith
  induction D using Finset.induction_on generalizing f with
  | empty =>
    rw [av_empty, av_empty]
    split
    · rename_i h
      simp [h]
    · simpa using hC.le
  | insert i D hi ih =>
    let g := fun R => f (insert i R)
    have sg : smooth g := by
      intro R j
      unfold g
      rw [Finset.insert_comm]
      exact hs _ _
    have ha : 0 ≤ av D (C+2) f :=
      (av_const D hp 0).symm.le.trans (av_mono D hp hn)
    have hab : av D (C+2) f ≤ av D (C+2) g := av_mono D hp fun R => (hs R i).1
    have hba : av D (C+2) g ≤ av D (C+2) f + 1 := by
      have h := av_mono D hp (f := g) (g := fun R => f R + 1) (fun R => (hs R i).2)
      rwa [av_add D _ f (fun _ => 1), av_const D hp] at h
    rw [av_insert hi _ hp, av_insert hi _ hq, show C+2-1=C+1 by ring, add_sub_cancel_right]
    exact step hC ha hab hba (ih hn hs) (ih (f := g) (fun R => hn _) sg)

end Transfer
