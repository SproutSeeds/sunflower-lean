module

public import Assign
public import Packed
public import Permute

@[expose] public section

/- The block estimate for an actual sunflower free layer.
   Both the partition and the permutation average are discharged here. -/
open Finset Sunflower
noncomputable section
namespace Windows
variable {α : Type*} [Fintype α] [DecidableEq α]

def rate (F : Finset (Finset α)) (A S : Finset α) (r d : ℕ) : ℚ :=
  ((∑ R ∈ powersetCard r (univ \ A), test F A S d R : ℕ) : ℚ) /
    (Fintype.card α-A.card).choose r

private lemma per_anchor {F : Finset (Finset α)} {j m t k h u c : ℕ}
    (hu : ∀ A ∈ F, A.card = j) (hf : SunflowerFree 3 F)
    {A S : Finset α} (ha : A ∈ F) (hs : S ∈ powersetCard (j-m) A)
    (hsplit : 3*k+t*h = Fintype.card α-j) (hcut : m ≤ 3*u+t*c+2) :
    ((t+1:ℕ) : ℚ) ≤ 3 * ∑ l ∈ range (t+1), rate F A S (k+l*h) (u+l*c) := by
  rw [← hu A ha] at hsplit
  obtain ⟨e, he⟩ := board_equiv A hsplit
  let f := fun (σ : Equiv.Perm (Board k t h)) (i : Fin 3) (J : Finset (Fin t)) =>
    test F A S (u+J.card*c) (((cells k h i J).map σ.toEmbedding).map e)
  refine packed f (fun l => rate F A S (k+l*h) (u+l*c))
    (assignment hu hf ha hs hcut e he) ?_
  intro i J
  unfold f rate
  rw [perm_average e (cells k h i J) (test F A S (u+J.card*c)), he, cells_card,
      ← mul_div_assoc]
  simp only [Board, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hsplit]

lemma sum_rates {F : Finset (Finset α)} {j m r d : ℕ}
    (hu : ∀ A ∈ F, A.card = j) (hm : m ≤ j)
    (hr : r ≤ Fintype.card α-j) (hd : d ≤ m) :
    (∑ A ∈ F, ∑ S ∈ powersetCard (j-m) A, rate F A S r d) ≤
    (Fintype.card α).choose j * (j.choose m : ℚ) * ratio m r d := by
  have he : (∑ A ∈ F, ∑ S ∈ powersetCard (j-m) A, rate F A S r d) =
      (low F j m r d : ℚ) / (Fintype.card α-j).choose r := by
    unfold low count
    simp only [Nat.cast_sum, sum_div]
    refine sum_congr rfl fun A hA => sum_congr rfl fun S _ => ?_
    unfold rate test
    rw [hu A hA, Nat.cast_sum, sum_div]
  have hr' : (0 : ℚ) < (Fintype.card α-j).choose r := by exact_mod_cast Nat.choose_pos hr
  have hm' : (0 : ℚ) < (m+r).choose m := by exact_mod_cast Nat.choose_pos (Nat.le_add_right m r)
  rw [he, ratio, ← mul_div_assoc, div_le_div_iff₀ hr' hm', mul_right_comm _ _ (_ : ℚ)]
  exact_mod_cast low_count r hu hm hd

/-- For any split into three private parts and t equal blocks. -/
theorem block_layer {F : Finset (Finset α)} {j m t k h u c : ℕ}
    (hu : ∀ A ∈ F, A.card = j) (hf : SunflowerFree 3 F)
    (hsplit : 3*k+t*h = Fintype.card α-j) (hm : m ≤ j)
    (hdeg : u+t*c ≤ m) (hcut : m ≤ 3*u+t*c+2) :
    (F.card : ℚ) ≤ 3 / ((t+1:ℕ) : ℚ) * (Fintype.card α).choose j *
      ∑ l ∈ range (t+1), ratio m (k+l*h) (u+l*c) := by
  let L := range (t+1)
  let B := fun (A S : Finset α) l => rate F A S (k+l*h) (u+l*c)
  have hl : ∀ A ∈ F, ∑ S ∈ powersetCard (j-m) A, ((t+1:ℕ) : ℚ) =
      j.choose m * ((t+1:ℕ) : ℚ) := by
    intro A ha
    simp [card_powersetCard, hu A ha, Nat.choose_symm hm, mul_add]
  have hb : (F.card : ℚ) * (j.choose m * ((t+1:ℕ) : ℚ)) ≤
      3 * ∑ l ∈ L, ((Fintype.card α).choose j * (j.choose m : ℚ) *
        ratio m (k+l*h) (u+l*c)) := by
    calc
      _ = ∑ A ∈ F, ∑ _S ∈ powersetCard (j-m) A, ((t+1:ℕ) : ℚ) := by
        rw [sum_congr rfl hl, sum_const, nsmul_eq_mul]
      _ ≤ ∑ A ∈ F, ∑ S ∈ powersetCard (j-m) A, 3 * ∑ l ∈ L, B A S l :=
        sum_le_sum fun _ ha => sum_le_sum fun _ hs => per_anchor hu hf ha hs hsplit hcut
      _ = 3 * ∑ l ∈ L, ∑ A ∈ F, ∑ S ∈ powersetCard (j-m) A, B A S l := by
        simp_rw [← mul_sum]
        congr 1
        rw [sum_comm (s := L)]
        exact sum_congr rfl fun A _ => sum_comm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine sum_le_sum fun l hL => sum_rates hu hm ?_ ?_
        · have := Nat.mul_le_mul_right h (Nat.le_of_lt_succ (mem_range.mp hL))
          omega
        · have := Nat.mul_le_mul_right c (Nat.le_of_lt_succ (mem_range.mp hL))
          omega
  rw [← mul_sum] at hb
  have hj : (0:ℚ) < j.choose m := by exact_mod_cast Nat.choose_pos hm
  have ht : (0:ℚ) < ((t+1:ℕ):ℚ) := by positivity
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ht]
  apply le_of_mul_le_mul_left _ hj
  unfold L at hb
  linarith only [hb]

#print axioms Windows.block_layer
end Windows
