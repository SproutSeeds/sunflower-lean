module

public import Blocker

@[expose] public section

/- Three simultaneous degree bounds from the same partition.
   Reversing one cutoff removes exactly that slot's blocker cost. -/
open Finset Sunflower Transfer
noncomputable section
namespace Five

structure Budget (m : ℕ) (u d c : Fin 3 → ℕ) : Prop where
  unique : ∀ i j, i ≠ j → c i ≠ 0 → c j = 0
  total : ∑ i, u i ≤ m + ∑ i, c i
  mixed : ∀ i, (∑ j, u j) + d i + c i ≤ m + (∑ j, c j) + u i

variable {α : Type*} [Fintype α] [DecidableEq α]

def up (F : Finset (Finset α)) (A S H : Finset α) :=
  sepDeg (asc F A S H) A

def dn (F : Finset (Finset α)) (A S H : Finset α) :=
  sepDeg (Oriented.tailOf (fun X => OrderDual.toDual X.card) (interval F S H) A) A

private lemma extends_of_tau {F : Finset (Finset α)} {A H : Finset α}
    (h : tau F A H ≠ 0) : Oriented.HasLarger (interval F A H) A := by
  by_contra hn
  have hb : Blocks F A H ∅ := by
    refine ⟨by simp, fun B hB hAB hBH => ?_⟩
    exact (hn ⟨B, mem_interval.2 ⟨hB, hAB.subset, hBH⟩, hAB⟩).elim
  exact h (Nat.eq_zero_of_le_zero (cover_bound hb))

private lemma change_one {f g : Fin 3 → ℕ} (k : Fin 3)
    (h : ∀ i, i ≠ k → f i = g i) :
    (∑ i, f i) + g k = (∑ i, g i) + f k := by
  have hs : ∑ i ∈ univ.erase k, f i = ∑ i ∈ univ.erase k, g i :=
    sum_congr rfl fun i hi => h i (mem_erase.1 hi).1
  rw [← sum_erase_add _ f (mem_univ k), ← sum_erase_add _ g (mem_univ k), hs]
  omega

/-- Use one descending cutoff at k and disallow proper extensions in the
    other two slots by the optimal blockers. -/
private lemma mixed_degree {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    {A S : Finset α} (hA : A ∈ F) (hSA : S ⊆ A) (σ : α → Fin 3) (k : Fin 3) :
    (∑ i, up F A S (A ∪ part A σ i)) + dn F A S (A ∪ part A σ k) +
      tau F A (A ∪ part A σ k) ≤
    A.card - S.card + (∑ i, tau F A (A ∪ part A σ i)) + up F A S (A ∪ part A σ k) := by
  let H := fun i => A ∪ part A σ i
  let V := fun i => if i = k then
      Oriented.tailOf (fun X => OrderDual.toDual X.card) (interval F S (H i)) A
    else asc F A S (H i)
  choose T ht he using fun i => optimal F A (H i)
  let B := fun i => if i = k then (∅ : Finset α) else T i
  have hmem (i : Fin 3) : A ∈ V i := by
    have hi : A ∈ interval F S (H i) := mem_interval.2 ⟨hA, hSA, subset_union_left⟩
    unfold V
    split <;> exact mem_filter.2 ⟨hi, le_rfl⟩
  have hdeg : ∑ i, sepDeg (V i) A ≤ (3 - 2) * (A \ S).card + ∑ i, (B i).card := by
    refine sum_sepDeg_le V (fun _ => A) hmem (testPoly 3 (A \ S) * shield B)
      (mul_mem_polyLE (testPoly_mem _ _) (shield_mem _)) ?_ ?_
    · rw [Pi.mul_apply]
      refine mul_ne_zero ?_ ((shield_iff _ _).2 ?_)
      · rw [testPoly_ne_zero_iff]
        intro x hx
        right
        simp [cnt, (mem_sdiff.1 hx).1]
      · intro i x hx
        by_cases h : i = k
        · simp [B, h] at hx
        exact disjoint_left.1 (ht i).1 (by simpa [B, h] using hx)
    · intro X hX hne
      rw [Pi.mul_apply]
      by_contra hn
      have hP := left_ne_zero_of_mul hn
      have hT := (shield_iff B X).1 (right_ne_zero_of_mul hn)
      have hm (i : Fin 3) : X i ∈ interval F S (H i) ∧
          (i ≠ k → A.card ≤ (X i).card) ∧ (i = k → (X i).card ≤ A.card) := by
        by_cases h : i = k <;> simpa [V, asc, Oriented.tailOf, h] using hX i
      have hI := fun i => mem_interval.1 (hm i).1
      have hh := inter_eq_of_testPoly (part_disjoint_left A σ) (part_disjoint A σ)
        (fun i => (hI i).2.1) (fun i => (hI i).2.2) hP
      obtain ⟨i, j, hij, e⟩ := exists_ne_of_not_injective fun hi =>
        hF X (fun i => (hI i).1) ⟨hi, _, hh⟩
      have sub := subset_of_two_slots (part_disjoint A σ) hij (hI i).2.2
        (e.symm ▸ (hI j).2.2)
      -- At least one copy of the repeated set lies in an ascending slot.
      have ei : X i = A := by
        apply eq_of_subset_of_card_le sub
        by_cases ik : i = k
        · rw [e]
          exact (hm j).2.1 (fun jk => hij (ik.trans jk.symm))
        exact (hm i).2.1 ik
      apply hne
      funext l
      have has : A ⊆ X l := by
        intro x hx
        have hmem' : x ∈ X i ∩ X j :=
          mem_inter.2 ⟨ei.symm ▸ hx, (e.symm.trans ei).symm ▸ hx⟩
        rw [hh i j hij] at hmem'
        exact (mem_filter.1 hmem').2 l
      by_cases lk : l = k
      · exact (eq_of_subset_of_card_le has ((hm l).2.2 lk)).symm
      by_contra hl
      obtain ⟨x, hx, hxl⟩ := (ht l).2 _ (hI l).1
        (ssubset_of_subset_of_ne has (Ne.symm hl)) (hI l).2.2
      exact hT l x (by simpa [B, lk] using hx) hxl
  have hd := change_one (f := fun i => sepDeg (V i) A) (g := fun i => up F A S (H i))
    k (fun i hi => by simp [V, hi, up])
  have hc := change_one (f := fun i => (B i).card) (g := fun i => tau F A (H i))
    k (fun i hi => by simpa [B, hi] using he i)
  rw [show sepDeg (V k) A = dn F A S (H k) by simp [V, dn]] at hd
  rw [show (B k).card = 0 by simp [B]] at hc
  rw [card_sdiff_of_subset hSA, show 3 - 2 = (1 : ℕ) by decide, one_mul] at hdeg
  change (∑ i, up F A S (H i)) + dn F A S (H k) + tau F A (H k) ≤
    A.card - S.card + (∑ i, tau F A (H i)) + up F A S (H k)
  omega

lemma budget {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    {A S : Finset α} (hA : A ∈ F) (hSA : S ⊆ A) (σ : α → Fin 3) :
    Budget (A.card - S.card) (fun i => up F A S (A ∪ part A σ i))
      (fun i => dn F A S (A ∪ part A σ i)) (fun i => tau F A (A ∪ part A σ i)) := by
  refine ⟨?_, ?_, mixed_degree hF hA hSA σ⟩
  · intro i j hij hi
    by_contra hj
    exact Oriented.unique_direction hF hA (part_disjoint A σ) hij
      (extends_of_tau hi) (extends_of_tau hj)
  · simpa [up] using slot_degree hF hA hSA σ

end Five
