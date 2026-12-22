module

public import OnSlice

@[expose] public section

/- Double counting triples (A,S,H) on a uniform layer. All counts are
   natural numbers before probability normalization. -/
open Finset Sunflower
noncomputable section
namespace Windows
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Sample A, then S inside A and R outside A, putting H = A ∪ R. -/
def count (F : Finset (Finset α)) (l r : ℕ) (f : Finset α → Finset α → Finset α → ℕ) :=
  ∑ A ∈ F, ∑ S ∈ powersetCard l A, ∑ R ∈ powersetCard r (univ \ A), f A S (A ∪ R)

def total (F : Finset (Finset α)) (j m r : ℕ) :=
  F.card * j.choose m * (Fintype.card α - j).choose r

def low (F : Finset (Finset α)) (j m r d : ℕ) :=
  count F (j-m) r fun A S H => if sepDeg (interval F S H) A ≤ d then 1 else 0

def high (F : Finset (Finset α)) (j m r k : ℕ) :=
  count F (j-m) r fun A S H => if k ≤ sepDeg (interval F S H) A then 1 else 0

theorem total_count {F : Finset (Finset α)} {j m : ℕ} (r : ℕ)
    (hu : ∀ A ∈ F, A.card = j) (hm : m ≤ j) :
    count F (j-m) r (fun _ _ _ => 1) = total F j m r := by
  unfold count total
  calc
    _ = ∑ _A ∈ F, j.choose m * (Fintype.card α - j).choose r := by
      refine sum_congr rfl fun A hA => ?_
      simp [card_powersetCard, card_sdiff_of_subset (subset_univ A), hu A hA, Nat.choose_symm hm]
    _ = _ := by simp [mul_assoc]

private lemma swapLower (F : Finset (Finset α)) (H : Finset α) (l : ℕ)
    (f : Finset α → Finset α → ℕ) :
    ∑ A ∈ F with A ⊆ H, ∑ S ∈ powersetCard l A, f A S =
    ∑ S ∈ powersetCard l H, ∑ A ∈ interval F S H, f A S := by
  calc
    _ = ∑ A ∈ F with A ⊆ H, ∑ S ∈ powersetCard l H with S ⊆ A, f A S := by
      refine sum_congr rfl fun A hA => ?_
      have hh : (powersetCard l H).filter (· ⊆ A) = powersetCard l A := by
        ext S
        simp only [mem_filter, mem_powersetCard]
        exact ⟨fun ⟨⟨_, hc⟩, h⟩ => ⟨h, hc⟩, fun ⟨h, hc⟩ =>
          ⟨⟨h.trans (mem_filter.mp hA).2, hc⟩, h⟩⟩
      rw [hh]
    _ = ∑ A ∈ F with A ⊆ H, ∑ S ∈ powersetCard l H, if S ⊆ A then f A S else 0 := by
      refine sum_congr rfl fun A _ => sum_filter _ _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun S _ => ?_
      rw [← sum_filter, filter_filter]
      have h : (F.filter fun A => A ⊆ H ∧ S ⊆ A) = interval F S H := by
        ext A
        simp only [mem_filter, mem_interval, and_comm]
      rw [h]

theorem interchange {F : Finset (Finset α)} {j : ℕ} (l r : ℕ)
    (hu : ∀ A ∈ F, A.card = j) (f : Finset α → Finset α → Finset α → ℕ) :
    count F l r f =
      ∑ H ∈ powersetCard (j+r) univ, ∑ S ∈ powersetCard l H,
        ∑ A ∈ interval F S H, f A S H := by
  unfold count
  calc
    _ = ∑ A ∈ F, ∑ H ∈ powersetCard (j+r) univ with A ⊆ H,
        ∑ S ∈ powersetCard l A, f A S H := by
      refine sum_congr rfl fun A hA => ?_
      rw [above (subset_univ A) (by have := hu A hA; omega), hu A hA, Nat.add_sub_cancel_left]
      exact sum_comm
    _ = _ := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun H _ => ?_
      rw [← sum_filter]
      exact swapLower F H l (fun A S => f A S H)

lemma incidence_identity (n j m r : ℕ) (hm : m ≤ j) :
    n.choose (j+r) * (j+r).choose (j-m) * (m+r).choose m =
    n.choose j * j.choose m * (n-j).choose r := by
  have h₁ := Nat.choose_mul (n := j+r) (k := j) (s := j-m) (by omega)
  rw [show j+r-(j-m) = m+r by omega, show j-(j-m) = m by omega,
    Nat.choose_symm hm] at h₁
  rw [mul_assoc, ← h₁, ← mul_assoc, Nat.choose_mul (by omega : j ≤ j+r),
    Nat.add_sub_cancel_left]
  ac_rfl

theorem incidence {F : Finset (Finset α)} {j m d : ℕ} (r : ℕ)
    (hu : ∀ A ∈ F, A.card = j) (hm : m ≤ j) (hd : d ≤ m) :
    low F j m r d ≤ (Fintype.card α).choose (j+r) * (j+r).choose (j-m) *
      (m+r).choose d := by
  unfold low
  rw [interchange _ _ hu]
  calc
    _ ≤ ∑ _H ∈ powersetCard (j+r) (univ : Finset α),
        (j+r).choose (j-m) * (m+r).choose d := by
      refine sum_le_sum fun H hH => ?_
      have hh := (mem_powersetCard.mp hH).2
      calc
        _ ≤ ∑ _S ∈ powersetCard (j-m) H, (m+r).choose d := by
          refine sum_le_sum fun S hS => ?_
          obtain ⟨hs, hsc⟩ := mem_powersetCard.mp hS
          have hc : ∀ X ∈ interval F S H, (X \ S).card = m := by
            intro X hX
            obtain ⟨ha, hsub, _⟩ := mem_interval.mp hX
            rw [card_sdiff_of_subset hsub, hu X ha, hsc]
            omega
          have hb := slice_bound (interval_mem_bounds F S H) hc hd
          rw [card_sdiff_of_subset hs, show H.card - S.card = m+r by omega] at hb
          rw [← card_filter]
          exact hb
        _ = _ := by simp [card_powersetCard, hh]
    _ = _ := by simp [card_powersetCard, mul_assoc]

theorem low_count {F : Finset (Finset α)} {j m d : ℕ} (r : ℕ)
    (hu : ∀ A ∈ F, A.card = j) (hm : m ≤ j) (hd : d ≤ m) :
    low F j m r d * (m+r).choose m ≤
      (Fintype.card α).choose j * j.choose m * (Fintype.card α - j).choose r *
        (m+r).choose d := by
  refine (Nat.mul_le_mul_right _ (incidence r hu hm hd)).trans ?_
  rw [mul_assoc _ ((m+r).choose d), mul_comm ((m+r).choose d), ← mul_assoc,
    incidence_identity _ _ _ _ hm]

#print axioms Windows.low_count
end Windows
