module

public import Partition

@[expose] public section

/- Normalized tail estimates. Fractions are exact rationals. -/
open Finset Sunflower
noncomputable section
namespace Windows
variable {α : Type*} [DecidableEq α] [Fintype α]

def ratio (m r d : ℕ) : ℚ :=
  ((m+r).choose d : ℚ) / (m+r).choose m

omit [DecidableEq α] in
lemma pos_total {F : Finset (Finset α)} (hne : F.Nonempty) {j m r : ℕ}
    (hm : m ≤ j) (hr : r ≤ Fintype.card α - j) : 0 < total F j m r :=
  Nat.mul_pos (Nat.mul_pos (card_pos.mpr hne) (Nat.choose_pos hm)) (Nat.choose_pos hr)

theorem lower_tail {F : Finset (Finset α)} {j m r d : ℕ}
    (hu : ∀ A ∈ F, A.card = j) (hne : F.Nonempty)
    (hm : m ≤ j) (hr : r ≤ Fintype.card α - j) (hd : d ≤ m) :
    (low F j m r d : ℚ) / total F j m r ≤
      (Fintype.card α).choose j / (F.card : ℚ) * ratio m r d := by
  have ht : (0 : ℚ) < total F j m r := by exact_mod_cast pos_total hne hm hr
  have hc : (0 : ℚ) < F.card := by exact_mod_cast card_pos.mpr hne
  have hp : (0 : ℚ) < (m+r).choose m := by exact_mod_cast Nat.choose_pos (Nat.le_add_right m r)
  rw [ratio, div_mul_div_comm, div_le_div_iff₀ ht (mul_pos hc hp)]
  unfold total
  have h := Nat.mul_le_mul_right F.card (low_count r hu hm hd)
  push_cast
  calc
    _ = (low F j m r d : ℚ) * (m+r).choose m * F.card := by ring
    _ ≤ ((Fintype.card α).choose j : ℚ) * j.choose m * (Fintype.card α-j).choose r *
        (m+r).choose d * F.card := by exact_mod_cast h
    _ = _ := by ring

lemma pairs (n r s : ℕ) :
    n.choose r * (n-r).choose s = n.choose s * (n-s).choose r := by
  have h := Nat.choose_mul (n := n) (k := r+s) (s := r) (by omega)
  have h' := Nat.choose_mul (n := n) (k := r+s) (s := s) (by omega)
  rw [Nat.add_sub_cancel_left, Nat.choose_symm_add] at h
  rw [Nat.add_sub_cancel] at h'
  exact h.symm.trans h'

lemma scale {a b c : ℕ} (p : 0 < c) :
    (a : ℚ) / b = ((a*c : ℕ) : ℚ) / ((b*c : ℕ) : ℚ) := by
  push_cast
  exact (mul_div_mul_right _ _ (by exact_mod_cast p.ne' : (c : ℚ) ≠ 0)).symm

lemma high_fraction {F : Finset (Finset α)} {j m r s t k u v : ℕ}
    (hu : ∀ A ∈ F, A.card = j) (hf : SunflowerFree 3 F)
    (hp : r+s+t = Fintype.card α - j) (hcut : m < k+(u+1)+(v+1)) :
    (high F j m r k : ℚ) / total F j m r ≤
      (low F j m s u : ℚ) / total F j m s + (low F j m t v : ℚ) / total F j m t := by
  let N := Fintype.card α - j
  have hh : r+s+t = N := hp
  have hs : total F j m s * (N-s).choose r = total F j m r * (N-r).choose s := by
    unfold total
    rw [mul_assoc, mul_assoc _ ((Fintype.card α - j).choose r)]
    rw [pairs N s r]
  have ht : total F j m t * (N-t).choose r = total F j m r * (N-r).choose s := by
    unfold total
    rw [mul_assoc, mul_assoc _ ((Fintype.card α - j).choose r), pairs N t r]
    rw [Nat.choose_symm_of_eq_add (show N-r = t+s by omega)]
  rw [scale (a := high F j m r k) (Nat.choose_pos (show s ≤ N-r by omega)),
      scale (a := low F j m s u) (Nat.choose_pos (show r ≤ N-s by omega)),
      scale (a := low F j m t v) (Nat.choose_pos (show r ≤ N-t by omega)), hs, ht, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast high_count hu hf hp hcut

/-- For k + (u+1) + (v+1) > m a high first degree forces a low
    second or third degree. The three slot sizes need not be equal. -/
theorem upper_tail {F : Finset (Finset α)} {j m r s t k u v : ℕ}
    (hu : ∀ A ∈ F, A.card = j) (hf : SunflowerFree 3 F) (hne : F.Nonempty)
    (hm : m ≤ j) (hp : r+s+t = Fintype.card α - j) (hu' : u ≤ m) (hv : v ≤ m)
    (hcut : m < k+(u+1)+(v+1)) :
    (high F j m r k : ℚ) / total F j m r ≤
      (Fintype.card α).choose j / (F.card : ℚ) * (ratio m s u + ratio m t v) := by
  rw [mul_add]
  exact (high_fraction hu hf hp hcut).trans (add_le_add
    (lower_tail hu hne hm (by omega) hu') (lower_tail hu hne hm (by omega) hv))

lemma split_count {F : Finset (Finset α)} {j m : ℕ} (r d : ℕ)
    (hu : ∀ A ∈ F, A.card = j) (hm : m ≤ j) :
    low F j m r d + high F j m r (d+1) = total F j m r := by
  rw [← total_count r hu hm]
  unfold low high count
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun A _ => sum_congr rfl fun S _ => sum_congr rfl fun R _ => ?_
  split_ifs <;> omega

/-- Finite layer bound with unequal sizes and integer cutoffs.
    In particular take a=b=c=d, m=3d+2 and split the outsiders evenly. -/
theorem layer_bound {F : Finset (Finset α)} {j m r s t a b c : ℕ}
    (hu : ∀ A ∈ F, A.card = j) (hf : SunflowerFree 3 F)
    (hm : m ≤ j) (hp : r+s+t = Fintype.card α - j)
    (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hcut : m ≤ a+b+c+2) :
    (F.card : ℚ) ≤ (Fintype.card α).choose j *
      (ratio m r a + ratio m s b + ratio m t c) := by
  by_cases he : F.Nonempty
  · have ht : (0 : ℚ) < total F j m r := by exact_mod_cast pos_total he hm (by omega)
    have hn : (0 : ℚ) < F.card := by exact_mod_cast card_pos.mpr he
    have h := add_le_add (lower_tail hu he hm (show r ≤ Fintype.card α-j by omega) ha)
      (upper_tail (k := a+1) hu hf he hm hp hb hc (by omega))
    rw [← add_div, ← Nat.cast_add, split_count r a hu hm, div_self ht.ne',
        ← mul_add, ← add_assoc, div_mul_eq_mul_div] at h
    simpa using (le_div_iff₀ hn).mp h
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero]
    unfold ratio
    positivity

#print axioms Windows.lower_tail
#print axioms Windows.upper_tail
#print axioms Windows.layer_bound
end Windows
