module

public import Covers

@[expose] public section

/- A weighted tail bound on the hitting numbers of strict extensions.
   Every expectation below uses independent inclusion with probability 1/3.
   Evaluating at the complement implements the other bias, 2/3. -/
open Finset Sunflower Transfer
noncomputable section
namespace Five

def cost (n : ℕ) : ℝ := if n = 0 then 0 else if n = 1 then 1 else 3

/-- Enlarging an interval can only increase its required number of blockers. -/
lemma cost_le {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {A H K : Finset α}
    (h : H ⊆ K) : tau F A H ≤ tau F A K := by
  obtain ⟨T, hT, he⟩ := optimal F A K
  have h' : Blocks F A H T :=
    ⟨hT.1, fun B hB hAB hBH => hT.2 B hB hAB (hBH.trans h)⟩
  exact (cover_bound h').trans_eq he

section
variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
private lemma av_eq_on (D : Finset α) {f g : Finset α → ℝ}
    (h : ∀ R ⊆ D, f R = g R) : av D 3 f = av D 3 g := by
  unfold av
  congr 1
  exact sum_congr rfl fun R hR => congrArg (_ * ·) (h R (mem_powerset.mp hR))

omit [DecidableEq α] in
private lemma av_scale (D : Finset α) (a : ℝ) (f : Finset α → ℝ) :
    av D 3 (fun R => a * f R) = a * av D 3 f := by
  unfold av
  rw [← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun R _ => mul_left_comm _ _ _

/-- Splitting a coordinate swaps the coefficients for a complemented argument. -/
private lemma av_flip_insert {D : Finset α} {i : α} (hi : i ∉ D) (g : Finset α → ℝ) :
    av (insert i D) 3 (fun R => g (insert i D \ R)) =
      (2 * av D 3 (fun R => g (insert i (D \ R))) + av D 3 (fun R => g (D \ R))) / 3 := by
  rw [av_insert hi _ (by norm_num), show (3 : ℝ) - 1 = 2 by norm_num]
  have h : av D 3 (fun R => g (insert i D \ R)) = av D 3 (fun R => g (insert i (D \ R))) := by
    apply av_eq_on
    intro R hR
    rw [insert_sdiff_of_notMem D (fun hx => hi (hR hx))]
  simp only [h, insert_sdiff_insert, sdiff_insert_of_notMem hi]

/-- If an insertion grows the weight by a factor at most four, the weighted
    mean of any increasing function is controlled by its complementary mean.
    Neither normalization of the weight nor positivity of the test is needed. -/
private lemma tilt (D : Finset α) {f g : Finset α → ℝ}
    (hf : ∀ R i, f (insert i R) ≤ 4 * f R) (hg : ∀ R i, g R ≤ g (insert i R)) :
    av D 3 (fun R => f R * g R) ≤ av D 3 f * av D 3 (fun R => g (D \ R)) := by
  induction D using Finset.induction_on generalizing f g with
  | empty => simp only [av_empty, empty_sdiff, le_refl]
  | insert i D hi ih =>
    let f' := fun R => f (insert i R)
    let g' := fun R => g (insert i R)
    have hf' : ∀ R j, f' (insert j R) ≤ 4 * f' R := by
      intro R j
      unfold f'
      rw [insert_comm]
      exact hf _ _
    have hg' : ∀ R j, g' R ≤ g' (insert j R) := by
      intro R j
      unfold g'
      rw [insert_comm]
      exact hg _ _
    have h₁ : av D 3 f' ≤ 4 * av D 3 f := by
      rw [← av_scale]
      exact av_mono _ (by norm_num) fun R => hf R i
    have h₂ : av D 3 (fun R => g (D \ R)) ≤ av D 3 (fun R => g' (D \ R)) :=
      av_mono _ (by norm_num) fun R => hg _ i
    rw [av_flip_insert hi, av_insert hi _ (by norm_num), av_insert hi _ (by norm_num)]
    -- For conditional means a,b of f and u,v of the complemented g,
    -- the extra slack after both induction hypotheses is (4a-b)(v-u)/9.
    have gap := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)
    have h₃ := ih hf hg
    have h₄ := ih hf' hg'
    dsimp only [f', g'] at gap h₄
    linarith only [gap, h₃, h₄]

private def tiltWeight (n : ℕ) : ℝ := if n = 0 then 1 else if n = 1 then 2 else 8

private def hit (n : ℕ) : ℝ := if n = 0 then 0 else 1

private lemma tiltWeight_pos (n : ℕ) : 0 < tiltWeight n := by
  unfold tiltWeight
  split_ifs <;> norm_num

private lemma tiltWeight_step {a b : ℕ} (h : a ≤ b ∧ b ≤ a+1) :
    tiltWeight a ≤ tiltWeight b ∧ tiltWeight b ≤ 4 * tiltWeight a := by
  unfold tiltWeight
  split_ifs <;> first | omega | norm_num

/-- Crossing directly from a hit on the complement to a hit on the set
    forces both nonzero hitting numbers to equal one. -/
private lemma ratio_step {a b c d : ℕ} (ha : a ≤ b ∧ b ≤ a+1) (hc : d ≤ c ∧ c ≤ d+1)
    (h₀ : a = 0 ∨ c = 0) (h₁ : b = 0 ∨ d = 0) :
    tiltWeight a / tiltWeight c ≤ tiltWeight b / tiltWeight d ∧
      tiltWeight b / tiltWeight d ≤ 4 * (tiltWeight a / tiltWeight c) := by
  have hab := tiltWeight_step ha
  have hdc := tiltWeight_step hc
  refine ⟨div_le_div₀ (tiltWeight_pos b).le hab.1 (tiltWeight_pos d) hdc.1, ?_⟩
  rcases h₀ with rfl | rfl
  · rcases h₁ with rfl | rfl
    · rw [← mul_div_assoc, div_le_div_iff₀ (tiltWeight_pos d) (tiltWeight_pos c)]
      rw [show tiltWeight 0 = 1 by rfl, one_mul, mul_one]
      exact hdc.2
    · have hb : b = 0 ∨ b = 1 := by omega
      have hcc : c = 0 ∨ c = 1 := by omega
      rcases hb with rfl | rfl <;> rcases hcc with rfl | rfl <;> norm_num [tiltWeight]
  · have hd : d = 0 := by omega
    rw [hd, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hab.2 (tiltWeight_pos 0).le

private lemma cost_identity {a b : ℕ} (h : a = 0 ∨ b = 0) :
    3 * cost a = tiltWeight a / tiltWeight b * hit a + hit a := by
  rcases h with rfl | rfl
  · simp [cost, hit]
  · rw [show tiltWeight 0 = 1 by rfl]
    unfold cost tiltWeight hit
    split_ifs <;> norm_num

/-- The tilted mass is at most one. Use the increasing test -1/f and the
    fact that f takes reciprocal values on complementary sets. -/
private lemma mass (D : Finset α) {f : Finset α → ℝ} (hp : ∀ R, 0 < f R)
    (hs : ∀ R i, f R ≤ f (insert i R) ∧ f (insert i R) ≤ 4 * f R)
    (hc : ∀ R ⊆ D, (f (D \ R))⁻¹ = f R) : av D 3 f ≤ 1 := by
  have t := tilt D (f := f) (g := fun R => -(f R)⁻¹)
    (fun R i => (hs R i).2)
    (fun R i => neg_le_neg (inv_anti₀ (hp R) (hs R i).1))
  have lhs : av D 3 (fun R => f R * -(f R)⁻¹) = -1 := by
    calc
      _ = av D 3 (fun _ => -1) := by
        apply av_eq_on
        intro R _
        rw [mul_neg, mul_inv_cancel₀ (hp R).ne']
      _ = -1 := av_const D (by norm_num) _
  have rhs : av D 3 (fun R => -(f (D \ R))⁻¹) = -av D 3 f := by
    calc
      _ = av D 3 (fun R => -f R) := av_eq_on D fun R hR => congrArg Neg.neg (hc R hR)
      _ = -av D 3 f := by simp only [av, mul_neg, sum_neg_distrib, neg_div]
  rw [lhs, rhs] at t
  nlinarith only [t]

/-- The only hypotheses on the statistic are that each insertion increases
    it by zero or one, and that complementary sets cannot both have a hit. -/
private lemma tail_of_statistic (D : Finset α) (s : Finset α → ℕ)
    (hs : ∀ R i, s R ≤ s (insert i R) ∧ s (insert i R) ≤ s R + 1)
    (hc : ∀ R, s R = 0 ∨ s (D \ R) = 0) :
    av D 3 (fun R => cost (s R)) ≤ 1/3 := by
  let f := fun R => tiltWeight (s R) / tiltWeight (s (D \ R))
  let g := fun R => hit (s R)
  have hp : ∀ R, 0 < f R := fun R => div_pos (tiltWeight_pos _) (tiltWeight_pos _)
  have hf : ∀ R i, f R ≤ f (insert i R) ∧ f (insert i R) ≤ 4 * f R := by
    intro R i
    apply ratio_step (hs R i) _ (hc R) (hc (insert i R))
    rw [sdiff_insert]
    by_cases hi : i ∈ D \ R
    · simpa only [insert_erase hi] using hs ((D \ R).erase i) i
    · rw [erase_eq_of_notMem hi]
      omega
  have m : av D 3 f ≤ 1 := by
    apply mass D hp hf
    intro R hR
    unfold f
    rw [Finset.sdiff_sdiff_eq_self hR, inv_div]
  have hg : ∀ R i, g R ≤ g (insert i R) := by
    intro R i
    have := (hs R i).1
    unfold g hit
    split_ifs <;> first | omega | norm_num
  have t := tilt D (f := f) (g := g) (fun R i => (hf R i).2) hg
  have hn : 0 ≤ av D 3 (fun R => g (D \ R)) := by
    refine (av_const D (by norm_num : (1:ℝ) ≤ 3) 0).symm.le.trans (av_mono D (by norm_num) ?_)
    intro R
    unfold g hit
    split <;> norm_num
  have hsum : av D 3 g + av D 3 (fun R => g (D \ R)) ≤ 1 := by
    rw [← av_add]
    refine le_trans (av_mono D (by norm_num) ?_) (av_const D (by norm_num) 1).le
    intro R
    rcases hc R with h | h <;> unfold g hit <;> rw [h, ite_eq_left rfl] <;> split_ifs <;> norm_num
  have e : 3 * av D 3 (fun R => cost (s R)) = av D 3 (fun R => f R * g R) + av D 3 g := by
    rw [← av_scale, ← av_add]
    exact av_eq_on D fun R _ => cost_identity (hc R)
  linarith only [t.trans (mul_le_of_le_one_left hn m), hsum, e]

end

/-- For one of three uniform slots, the probability of a strict extension
    plus twice the probability of needing at least two blockers is at most 1/3. -/
theorem tail {α : Type*} [Fintype α] [DecidableEq α] {F : Finset (Finset α)}
    (hF : SunflowerFree 3 F) {A : Finset α} (hA : A ∈ F) :
    av (univ \ A) 3 (fun R => cost (tau F A (A ∪ R))) ≤ 1/3 := by
  apply tail_of_statistic (univ \ A) (fun R => tau F A (A ∪ R))
  · intro R i
    have h := regular F A R i
    dsimp only at h
    exact_mod_cast h
  · intro R
    let σ : α → Fin 2 := fun x => if x ∈ R then 0 else 1
    obtain ⟨i, hi⟩ := uncovered (d := 2) hF hA σ
    fin_cases i
    · left
      have e : A ∪ part A σ 0 = A ∪ R := by
        ext x
        by_cases hx : x ∈ A <;> by_cases hr : x ∈ R <;> simp [part, σ, hx, hr]
      rw [← e]
      exact hi
    · right
      have e : part A σ 1 = (univ \ A) \ R := by
        ext x
        by_cases hr : x ∈ R <;> simp [part, σ, hr]
      rw [← e]
      exact hi

end Five
