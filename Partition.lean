module

public import Incidence

@[expose] public section

/- A coupling of the three fixed size marginals by ordered partitions.
   No independence is assumed. -/
open Finset Sunflower
noncomputable section
namespace Windows
variable {α : Type*} [DecidableEq α]

private lemma trim (V R : Finset α) (s : ℕ) :
    powersetCard s (V \ R) = (powersetCard s V).filter (fun T => Disjoint T R) := by
  ext T
  simp only [mem_filter, mem_powersetCard, subset_sdiff]
  tauto

lemma second (V : Finset α) (r s : ℕ) (g : Finset α → ℕ) :
    (∑ R ∈ powersetCard r V, ∑ T ∈ powersetCard s (V \ R), g T) =
    (∑ T ∈ powersetCard s V, g T) * (V.card-s).choose r := by
  calc
    _ = ∑ T ∈ powersetCard s V, ∑ R ∈ powersetCard r (V \ T), g T := by
      simp_rw [trim, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun T _ => sum_congr rfl fun R _ => ?_
      simp only [disjoint_comm]
    _ = _ := by
      rw [sum_mul]
      refine sum_congr rfl fun T hT => ?_
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hT
      simp [card_powersetCard, card_sdiff_of_subset hsub, hc, mul_comm]

lemma complement (V : Finset α) {s t : ℕ} (hst : s+t = V.card)
    (g : Finset α → ℕ) :
    (∑ T ∈ powersetCard s V, g (V \ T)) = ∑ U ∈ powersetCard t V, g U := by
  refine sum_nbij' (V \ ·) (V \ ·) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro T hT
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hT
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hs]; omega⟩
  · intro U hU
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hU
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hs]; omega⟩
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1
  · exact fun _ h => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp h).1

/-- The third part is the relative complement in the remaining ground set. -/
lemma coupling (V : Finset α) {r s t : ℕ} (h : r+s+t = V.card)
    (f g w : Finset α → ℕ)
    (hp : ∀ R ⊆ V, ∀ T ⊆ V \ R, f R ≤ g T + w ((V \ R) \ T)) :
    (∑ R ∈ powersetCard r V, f R) * (V.card-r).choose s ≤
    (∑ T ∈ powersetCard s V, g T) * (V.card-s).choose r +
    (∑ U ∈ powersetCard t V, w U) * (V.card-t).choose r := by
  rw [← second V r s g, ← second V r t w, ← sum_add_distrib, sum_mul]
  refine sum_le_sum fun R hR => ?_
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hR
  have h' : s+t = (V \ R).card := by rw [card_sdiff_of_subset hs]; omega
  rw [← complement _ h', ← sum_add_distrib]
  calc
    _ = ∑ _T ∈ powersetCard s (V \ R), f R := by
      simp [card_powersetCard, card_sdiff_of_subset hs, hc, mul_comm]
    _ ≤ _ := sum_le_sum fun T hT => hp R hs T (mem_powersetCard.mp hT).1

variable [Fintype α]

lemma budget {F : Finset (Finset α)} {j : ℕ} (hu : ∀ A ∈ F, A.card = j)
    (hf : SunflowerFree 3 F) {A S R T U : Finset α}
    (ha : A ∈ F) (hs : S ⊆ A) (hr : R ⊆ univ \ A)
    (ht : T ⊆ (univ \ A) \ R) (hw : U ⊆ ((univ \ A) \ R) \ T) :
    sepDeg (interval F S (A ∪ R)) A + sepDeg (interval F S (A ∪ T)) A +
      sepDeg (interval F S (A ∪ U)) A ≤ A.card - S.card := by
  have ant : IsAntichain (· ⊆ ·) (F : Set (Finset α)) := by
    intro B hB C hC hne hbc
    exact hne (eq_of_subset_of_card_le hbc (le_of_eq ((hu C hC).trans (hu B hB).symm)))
  let P : Fin 3 → Finset α := ![R,T,U]
  have tra := subset_sdiff.mp ht
  have ura := subset_sdiff.mp hw
  have ur := subset_sdiff.mp ura.1
  have hA : ∀ i, Disjoint (P i) A := by
    intro i
    fin_cases i
    · exact (subset_sdiff.mp hr).2
    · exact (subset_sdiff.mp tra.1).2
    · exact (subset_sdiff.mp ur.1).2
  have hP : ∀ i k, i ≠ k → Disjoint (P i) (P k) := by
    intro i k hne
    fin_cases i <;> fin_cases k <;> first
      | exact (hne rfl).elim
      | exact tra.2
      | exact tra.2.symm
      | exact ura.2
      | exact ura.2.symm
      | exact ur.2
      | exact ur.2.symm
  have hb := sum_sepDeg_interval_le hf ant ha hs hA hP
  simpa [P, Fin.sum_univ_succ, card_sdiff_of_subset hs, add_assoc] using hb

/-- Integer upper tail statement with arbitrary two cutoffs u and v. -/
theorem high_count {F : Finset (Finset α)} {j m r s t k u v : ℕ}
    (hu : ∀ A ∈ F, A.card = j) (hf : SunflowerFree 3 F)
    (hp : r+s+t = Fintype.card α - j) (hcut : m < k+(u+1)+(v+1)) :
    high F j m r k * (Fintype.card α - j - r).choose s ≤
      low F j m s u * (Fintype.card α - j - s).choose r +
      low F j m t v * (Fintype.card α - j - t).choose r := by
  unfold high low count
  simp only [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun A ha => sum_le_sum fun S hs => ?_
  simp only [← sum_mul]
  have hc : (univ \ A).card = Fintype.card α - j := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, hu A ha]
  rw [← hc]
  apply coupling (univ \ A) (r := r) (s := s) (t := t) (hp.trans hc.symm)
  intro R hr T ht
  obtain ⟨hsa, hsc⟩ := mem_powersetCard.mp hs
  have hb := budget hu hf ha hsa hr ht (Subset.rfl)
  rw [hu A ha, hsc] at hb
  split_ifs <;> omega

#print axioms Windows.high_count
end Windows
