module

public import Covers
public import Oriented

@[expose] public section
/- A triangular separator for arbitrary fixed numbers of petals.
   Only strict supersets of the distinguished member require blockers. -/
open Finset Sunflower
noncomputable section
namespace Transfer
variable {α : Type*} [Fintype α] [DecidableEq α]

def shield {k : ℕ} (T : Fin k → Finset α) : (Fin k → Finset α) → ℚ :=
  ∏ i, ∏ x ∈ T i, ((fun _ => (1:ℚ)) - fun X => mono {x} (X i))

lemma shield_mem {k : ℕ} (T : Fin k → Finset α) :
    shield T ∈ polyLE k (∑ i, (T i).card) := by
  unfold shield
  refine prod_mem_polyLE _ _ _ fun i _ => ?_
  have h := prod_mem_polyLE (p := k) (T i)
    (fun x => (fun _ => (1:ℚ)) - fun X => mono {x} (X i)) (fun _ => 1)
    (fun x _ => Submodule.sub_mem _ (const_mem_polyLE k 1 1) (var_mem_polyLE k i x))
  simpa only [sum_const,smul_eq_mul,mul_one] using h

omit [Fintype α] in
lemma shield_iff {k : ℕ} (T : Fin k → Finset α) (X : Fin k → Finset α) :
    shield T X ≠ 0 ↔ ∀ i, ∀ x ∈ T i, x ∉ X i := by
  simp [shield,Finset.prod_apply,prod_ne_zero_iff,mono]
  refine forall_congr' fun i => forall_congr' fun x => forall_congr' fun _ => ?_
  by_cases h : x ∈ X i <;> simp [h]

def asc (F : Finset (Finset α)) (A S H : Finset α) :=
  Oriented.tailOf card (interval F S H) A

lemma slot_degree {k : ℕ} {F : Finset (Finset α)} (hF : SunflowerFree k F)
    {A S : Finset α} (hA : A ∈ F) (hSA : S ⊆ A) (σ : α → Fin k) :
    ∑ i, sepDeg (asc F A S (A ∪ part A σ i)) A ≤
      (k-2)*(A.card-S.card) + ∑ i, tau F A (A ∪ part A σ i) := by
  choose T ht he using fun i => optimal F A (A ∪ part A σ i)
  rw [← card_sdiff_of_subset hSA, ← sum_congr (s₁ := univ) rfl (fun i _ => he i)]
  refine sum_sepDeg_le (fun i => asc F A S (A ∪ part A σ i)) (fun _ => A)
    (fun i => mem_filter.2 ⟨mem_interval.2 ⟨hA,hSA,subset_union_left⟩,le_rfl⟩)
    (testPoly k (A \ S) * shield T) (mul_mem_polyLE (testPoly_mem _ _) (shield_mem _)) ?_ ?_
  · rw [Pi.mul_apply]
    apply mul_ne_zero
    · rw [testPoly_ne_zero_iff]
      intro j hj
      right
      simp [cnt, (mem_sdiff.1 hj).1]
    exact (shield_iff _ _).2 fun i _ hx => disjoint_left.1 (ht i).1 hx
  · intro X hX hne
    rw [Pi.mul_apply]
    by_contra h
    have hP := left_ne_zero_of_mul h
    have hT := (shield_iff T X).1 (right_ne_zero_of_mul h)
    have hI := fun i => mem_interval.1 (mem_filter.1 (hX i)).1
    have hh := inter_eq_of_testPoly (part_disjoint_left A σ) (part_disjoint A σ)
      (fun i => (hI i).2.1) (fun i => (hI i).2.2) hP
    obtain ⟨i,j,hij,e⟩ := exists_ne_of_not_injective fun hi =>
      hF X (fun i => (hI i).1) ⟨hi,_,hh⟩
    have sub := subset_of_two_slots (part_disjoint A σ) hij (hI i).2.2 (e.symm ▸ (hI j).2.2)
    have ei := eq_of_subset_of_card_le sub (mem_filter.1 (hX i)).2
    apply hne
    funext l
    have has : A ⊆ X l := by
      intro x hx
      have hmem : x ∈ X i ∩ X j :=
        mem_inter.2 ⟨ei.symm ▸ hx, (e.symm.trans ei).symm ▸ hx⟩
      rw [hh i j hij] at hmem
      exact (mem_filter.1 hmem).2 l
    by_contra hne'
    obtain ⟨x,hx,hxl⟩ := (ht l).2 _ (hI l).1
      (ssubset_of_subset_of_ne has (Ne.symm hne')) (hI l).2.2
    exact hT l x hx hxl

end Transfer
