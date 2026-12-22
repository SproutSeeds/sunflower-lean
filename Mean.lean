module

public import Incidence

@[expose] public section

/- A necessary condition on the mean degree for many anchors.
   q is the reciprocal of the fraction of low degrees required. -/
open Finset Sunflower
noncomputable section
namespace Windows

private lemma cutoff {ι : Type*} (P : Finset ι) (e : ι → ℕ) (d q : ℕ)
    (h : q * (∑ i ∈ P, e i) + P.card * (d+1) ≤ q * P.card * (d+1)) :
    P.card ≤ q * ∑ i ∈ P, if e i ≤ d then 1 else 0 := by
  have h₁ : P.card * (d+1) ≤
      (∑ i ∈ P, e i) + (∑ i ∈ P, if e i ≤ d then 1 else 0) * (d+1) := by
    rw [sum_mul, ← sum_add_distrib]
    calc
      _ = ∑ _i ∈ P, (d+1) := by simp
      _ ≤ _ := sum_le_sum fun i _ => by split <;> simp only [one_mul, zero_mul] <;> omega
  have h₂ := Nat.mul_le_mul_left q h₁
  rw [← mul_assoc, Nat.mul_add q (∑ i ∈ P, e i), ← mul_assoc] at h₂
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_left (h.trans h₂)) (Nat.succ_pos d)

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Count pairs A,S for which the average over r outsiders is at most
    (1−1/q)(d+1), written without division. -/
def anchors (F : Finset (Finset α)) (j m r d q : ℕ) :=
  ∑ A ∈ F, ∑ S ∈ powersetCard (j-m) A,
    let P := powersetCard r (univ \ A)
    if q * (∑ R ∈ P, sepDeg (interval F S (A ∪ R)) A) + P.card * (d+1)
        ≤ q * P.card * (d+1) then 1 else 0

theorem low_mean {F : Finset (Finset α)} {j m r d : ℕ} (q : ℕ)
    (hu : ∀ A ∈ F, A.card = j) (hm : m ≤ j) (hr : r ≤ Fintype.card α-j) (hd : d ≤ m) :
    anchors F j m r d q * (m+r).choose m ≤
      q * (Fintype.card α).choose j * j.choose m * (m+r).choose d := by
  have h : anchors F j m r d q * (Fintype.card α-j).choose r ≤ q * low F j m r d := by
    unfold anchors low count
    simp only [sum_mul, mul_sum]
    refine sum_le_sum fun A hA => sum_le_sum fun S _ => ?_
    simp only [← mul_sum]
    split
    · rename_i h
      rw [one_mul]
      have hcard : (powersetCard r (univ \ A)).card = (Fintype.card α-j).choose r := by
        rw [card_powersetCard, card_sdiff_of_subset (subset_univ A), card_univ, hu A hA]
      rw [← hcard]
      exact cutoff _ (fun R => sepDeg (interval F S (A ∪ R)) A) d q h
    · rw [zero_mul]
      exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos hr)
  rw [mul_assoc, mul_comm ((m+r).choose m), ← mul_assoc]
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left q (low_count r hu hm hd)).trans (le_of_eq (by ac_rfl))

#print axioms Windows.low_mean
end Windows
