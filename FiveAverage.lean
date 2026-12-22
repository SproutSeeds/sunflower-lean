module

public import FiveTail
public import FiveCore

@[expose] public section

open Finset Sunflower Transfer
noncomputable section
namespace Five
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Exchange the old label of one point with a fresh label. The exchange
    is its own inverse, even when the two labels agree. -/
private lemma relabel_sum (x : α) (f : (α → Fin 3) → ℝ) :
    (∑ σ : α → Fin 3, ∑ j : Fin 3, f (Function.update σ x j)) =
      3 * ∑ σ : α → Fin 3, f σ := by
  let swap := fun p : (α → Fin 3) × Fin 3 => (Function.update p.1 x p.2, p.1 x)
  have hs : Function.Involutive swap := by
    rintro ⟨σ, j⟩
    simp [swap, Function.update_idem]
  let e : Equiv.Perm ((α → Fin 3) × Fin 3) := ⟨swap, swap, hs, hs⟩
  have h := Equiv.sum_comp e (fun p => f p.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  change (∑ σ : α → Fin 3, ∑ j : Fin 3, f (Function.update σ x j)) =
    ∑ σ : α → Fin 3, ∑ _j : Fin 3, f σ at h
  simpa [mul_sum] using h

/-- The fiber count from Della Fiore's averaging argument, expressed
    directly as the mean for one slot. -/
private lemma slot_sum (A : Finset α) (g : Finset α → ℝ) (i : Fin 3) :
    (∑ σ : α → Fin 3, g (A ∪ part A σ i)) =
      (3 : ℝ) ^ Fintype.card α * av (univ \ A) 3 (fun R => g (A ∪ R)) := by
  have hp : (3 : ℝ) ^ Fintype.card α =
      (3 : ℝ) ^ A.card * 3 ^ (Fintype.card α - A.card) := by
    rw [← pow_add, Nat.add_sub_cancel' (card_le_univ A)]
  rw [hp, mul_assoc, to_slots A (by norm_num) g, mul_sum]
  rw [← sum_fiberwise_of_maps_to (g := fun σ : α → Fin 3 => A ∪ part A σ i)
    (t := univ.filter (A ⊆ ·)) (fun σ _ => by simp)]
  refine sum_congr rfl fun H hH => ?_
  have hc : (∑ σ ∈ univ.filter (fun σ : α → Fin 3 => A ∪ part A σ i = H),
      g (A ∪ part A σ i)) = ∑ σ ∈ univ.filter (fun σ : α → Fin 3 => A ∪ part A σ i = H), g H :=
    sum_congr rfl fun σ hσ => by rw [(mem_filter.mp hσ).2]
  rw [hc, sum_const, nsmul_eq_mul, card_fiber A H (mem_filter.mp hH).2 i]
  norm_num
  ring

/-- A lower bound summed over the three relabelings and the three slots
    gives a lower bound on the mean of a single slot. -/
lemma bridge (A : Finset α) (g : Finset α → ℝ)
    (h : ∀ σ : α → Fin 3, ∀ x : α, x ∉ A →
      9 * (4/5 : ℝ) ≤ ∑ j : Fin 3, ∑ i : Fin 3, g (A ∪ part A (Function.update σ x j) i))
    (h0 : A = univ → (4/5 : ℝ) ≤ g A) :
    (4/5 : ℝ) ≤ av (univ \ A) 3 (fun R => g (A ∪ R)) := by
  by_cases hu : A = univ
  · simpa [hu, av_empty] using h0 hu
  obtain ⟨x, _, hx⟩ := not_subset.mp
    (show ¬(univ : Finset α) ⊆ A from fun h' => hu (Subset.antisymm (subset_univ A) h'))
  let f := fun σ : α → Fin 3 => ∑ i : Fin 3, g (A ∪ part A σ i)
  have low : (∑ _σ : α → Fin 3, 9 * (4/5 : ℝ)) ≤
      ∑ σ : α → Fin 3, ∑ j : Fin 3, f (Function.update σ x j) :=
    sum_le_sum fun σ _ => h σ x hx
  rw [relabel_sum x f] at low
  unfold f at low
  rw [sum_comm, sum_congr rfl (fun i _ => slot_sum A g i), sum_const, sum_const,
    card_univ, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at low
  push_cast at low
  apply le_of_mul_le_mul_left _ (pow_pos (by norm_num : (0 : ℝ) < 3) (Fintype.card α))
  linarith only [low]

omit [Fintype α] in
private lemma av_affine (D : Finset α) (f : Finset α → ℝ) (a b : ℝ) :
    av D 3 (fun R => a * f R + b) = a * av D 3 f + b := by
  rw [av_add D 3 (fun R => a * f R) (fun _ => b), av_const D (by norm_num)]
  congr 1
  unfold av
  rw [← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun R _ => mul_left_comm _ _ _

/-- The correction used in the grouped estimates has nonpositive mean
    by the hitting number tail bound. -/
lemma uncharge {F : Finset (Finset α)} (hF : SunflowerFree 3 F) {A : Finset α}
    (hA : A ∈ F) (g : Finset α → ℝ)
    (h : (4/5 : ℝ) ≤ av (univ \ A) 3 (fun R =>
      g (A ∪ R) + 0.159 * (3 * charge (tau F A (A ∪ R)) - 1))) :
    (4/5 : ℝ) ≤ av (univ \ A) 3 (fun R => g (A ∪ R)) := by
  have ht : av (univ \ A) 3 (fun R => charge (tau F A (A ∪ R))) ≤ 1/3 := tail hF hA
  rw [av_add] at h
  refine h.trans (add_le_of_nonpos_right ?_)
  simp only [sub_eq_add_neg, mul_add, ← mul_assoc, mul_neg, mul_one]
  rw [av_affine]
  linarith only [ht]

end Five
