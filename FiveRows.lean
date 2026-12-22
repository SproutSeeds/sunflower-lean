module

public import FiveCore
public import FiveDegrees

@[expose] public section

/- Classify a partition using its separator degrees and transversal costs.
   Only two profiles can fail the individual adjusted bound. -/
open Finset
noncomputable section
namespace Five

private def term (p : ℝ) (a : Entry) (e : ℕ) : ℝ := q^a.l * z^e / p

variable {m : ℕ} {r : Row} {p : ℝ}

private lemma term_pos (hp : 0 < p) (a : Entry) (e : ℕ) : 0 < term p a e := by
  have := qpos
  have := zpos
  unfold term
  positivity

/-- Cancel the common normalization once for any choice of three exponents. -/
private lemma term_product (he : p^3 = q^(∑ i, (r i).l) * z^m) (e : Fin 3 → ℕ) :
    (∏ i, term p (r i) (e i)) * z^m = z^(∑ i, e i) := by
  simp only [term, prod_div_distrib, prod_mul_distrib, prod_pow_eq_pow_sum, prod_const,
    card_univ, Fintype.card_fin, he]
  have := qpos
  have := zpos
  field_simp

private lemma scaled_bound (hp : 0 < p) (a : Entry) (e : ℕ) (x : ℝ)
    (h : z^e * x ≤ z^a.u + β*z^a.d) :
    term p a e * (x/(1+β)) ≤ value p a := by
  have := βpos
  have := qpos
  calc
    _ = q^a.l * (z^e * x) / ((1+β)*p) := by unfold term; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

private lemma equal_weight (hp : 0 < p) (a : Entry) (h : a.d ≤ a.u) :
    term p a a.u ≤ value p a := by
  have hh := scaled_bound hp a a.u (1+β) (by
    rw [mul_add, mul_one, mul_comm _ β]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one zpos.le zlt.le h) βpos.le) _)
  rwa [div_self (by linarith [βpos] : (1:ℝ)+β ≠ 0), mul_one] at hh

private lemma proxy_lower (hp : 0 < p) (k : Bool) (a : Entry)
    (h : a.d + a.c ≤ a.u + if k then 0 else 1) :
    proxy p k a ≤ value p a := by
  cases k <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · by_cases hc : a.c = 0
    · simp only [proxy, weight, Bool.false_eq_true, hc, ↓reduceIte, U]
      refine scaled_bound hp a a.u (1+β*z) ?_
      have hz := pow_le_pow_of_le_one zpos.le zlt.le (show a.d ≤ a.u+1 by omega)
      rw [pow_succ] at hz
      linarith [mul_le_mul_of_nonneg_left hz βpos.le]
    · simpa [proxy, weight, hc, term] using equal_weight hp a (by omega)
  · by_cases hc : a.c = 0
    · simpa [proxy, weight, hc, term] using equal_weight hp a (by omega)
    · have hx : T/z = (1+β/z)/(1+β) := by
        have := zpos
        have := βpos
        unfold T
        field_simp
      simp only [proxy, weight, hc, ↓reduceIte, hx]
      refine scaled_bound hp a a.u (1+β/z) ?_
      have hz := pow_le_pow_of_le_one zpos.le zlt.le (show a.d+1 ≤ a.u by omega)
      rw [pow_succ] at hz
      have := zpos
      field_simp
      linarith [mul_le_mul_of_nonneg_left hz βpos.le]

private lemma bonus_bound (hp : 0 < p) (a : Entry) (h : proxy p true a ≤ value p a) :
    proxy p false a ≤ U * value p a := by
  have hw : weight false a.c ≤ U * weight true a.c := by
    by_cases hc : a.c = 0
    · simp [weight, hc]
    simp only [weight, hc, Bool.false_eq_true, ↓reduceIte, U, T]
    have := zpos
    have := βpos
    field_simp
    linarith [mul_nonneg βpos.le (sq_nonneg (z-1))]
  apply le_trans _ (mul_le_mul_of_nonneg_left h Upos.le)
  unfold proxy
  rw [mul_left_comm U]
  exact mul_le_mul_of_nonneg_left hw (term_pos hp a a.u).le

private lemma charge_total (p : ℝ) (r : Row) :
    total p r = (∑ i, value p (r i)) + 0.159 * (3 * (∑ i, charge (r i).c) - 3) := by
  simp only [total, adjusted, Fin.sum_univ_three]
  ring

private lemma single_charge {j : Fin 3} (hc : ∀ i, i ≠ j → (r i).c = 0) :
    ∑ i, charge (r i).c = charge (r j).c := by
  exact sum_eq_single_of_mem j (mem_univ _) fun i _ hi => by simp [charge, hc i hi]

private lemma ordinary_row (hp : 0 < p) (he : p^3 = q^(∑ i, (r i).l) * z^m)
    {j : Fin 3} (hj : (r j).c = 1) (hc : ∀ i, i ≠ j → (r i).c = 0) (k : Bool)
    (hu : (∑ i, (r i).u) = m + if k then 1 else 0)
    (hd : ∀ i, (r i).d + (r i).c ≤ (r i).u + if k then 0 else 1) :
    Ordinary p k r := by
  have hlow := fun i => proxy_lower hp k (r i) (hd i)
  refine ⟨?_, hlow, ?_, ?_⟩
  · rw [charge_total, single_charge hc, hj]
    norm_num [charge]
  · have hw : (∏ i, weight k (r i).c) = if k then T/z else U^2 := by
      rw [← mul_prod_erase _ _ (mem_univ j)]
      have hh : ∏ i ∈ univ.erase j, weight k (r i).c =
          ∏ _i ∈ univ.erase j, weight k 0 :=
        prod_congr rfl fun i hi => by rw [hc i (mem_erase.1 hi).1]
      rw [hh, prod_const, card_erase_of_mem (mem_univ j), hj]
      cases k <;> simp [weight]
    change floorCube k ≤ ∏ i, term p (r i) (r i).u * weight k (r i).c
    rw [prod_mul_distrib, hw]
    apply le_of_mul_le_mul_right _ (pow_pos zpos m)
    rw [mul_right_comm _ _ (z^m), term_product he, hu]
    cases k <;> simp [floorCube, pow_succ]
    · exact le_of_eq (mul_comm _ _)
    · have := zpos
      apply le_of_eq
      field_simp
  · rintro rfl i
    exact bonus_bound hp (r i) (hlow i)

private lemma row_floor (hp : 0 < p) (he : p^3 = q^(∑ i, (r i).l) * z^m)
    (e : Fin 3 → ℕ) (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hl : ∀ i, term p (r i) (e i) * w i ≤ value p (r i))
    {b : ℝ} (hb : 0 ≤ b) (hc : b^3 * z^m ≤ z^(∑ i, e i) * ∏ i, w i) :
    3*b ≤ ∑ i, value p (r i) := by
  apply le_trans _ (sum_le_sum (s := univ) (fun i _ => hl i))
  apply triple (fun i => mul_nonneg (term_pos hp (r i) (e i)).le (hw i)) hb
  rw [prod_mul_distrib]
  apply le_of_mul_le_mul_right _ (pow_pos zpos m)
  rw [mul_right_comm _ _ (z^m), term_product he]
  exact hc

private lemma from_unit_floor (h : 3 * 1 ≤ ∑ i, value p (r i)) :
    3 * 0.841 ≤ total p r := by
  have hc : 0 ≤ ∑ i, charge (r i).c := by
    exact sum_nonneg fun i _ => by unfold charge; split_ifs <;> norm_num
  rw [charge_total]
  linarith

/-- Saving even one upward degree pays the entire normalization cost. -/
private lemma cheap_row (hp : 0 < p) (he : p^3 = q^(∑ i, (r i).l) * z^m)
    (hu : (∑ i, (r i).u) < m) : 3 * 0.841 ≤ total p r := by
  apply from_unit_floor
  refine row_floor hp he (fun i => (r i).u) (fun _ => 1/(1+β))
    (fun _ => by norm_num [β]) ?_ (by norm_num) ?_
  · intro i
    apply scaled_bound hp
    rw [mul_one]
    exact le_add_of_nonneg_right (mul_nonneg βpos.le (pow_nonneg zpos.le _))
  · rw [one_pow, one_mul, prod_const, card_univ, Fintype.card_fin]
    have h := pow_le_pow_of_le_one zpos.le zlt.le (Nat.succ_le_of_lt hu)
    rw [pow_succ] at h
    exact h.trans (mul_le_mul_of_nonneg_left (zhi.trans (by norm_num [β]))
      (pow_nonneg zpos.le _))

lemma empty_row (hp : 0 < p) (he : p^3 = q^(∑ i, (r i).l) * z^m)
    (h : Budget m (fun i => (r i).u) (fun i => (r i).d) (fun i => (r i).c))
    (hc : ∀ i, (r i).c = 0) : 3 * 0.841 ≤ total p r := by
  by_cases hu : (∑ i, (r i).u) < m
  · exact cheap_row hp he hu
  have hs : (∑ i, (r i).u) = m := by
    have ht := h.total
    simp only [hc, sum_const_zero, add_zero] at ht
    omega
  apply from_unit_floor
  refine row_floor hp he (fun i => (r i).u) (fun _ => 1)
    (fun _ => zero_le_one) ?_ (by norm_num) (by simp [hs])
  intro i
  rw [mul_one]
  apply equal_weight hp
  have hd := h.mixed i
  simp only [hc, sum_const_zero, add_zero, hs] at hd
  omega

/-- For two or more blockers keep only the descending term at the unique
    extending slot. Its positive charge covers the discarded terms. -/
private lemma many_row (hp : 0 < p) (he : p^3 = q^(∑ i, (r i).l) * z^m)
    {j : Fin 3} (hj : 2 ≤ (r j).c) (hc : ∀ i, i ≠ j → (r i).c = 0)
    (hd : (∑ i, (r i).u) + (r j).d ≤ m + (r j).u) :
    3 * 0.841 ≤ total p r := by
  let e := fun i => if i = j then (r i).d else (r i).u
  let w := fun i => (if i = j then β else 1)/(1+β)
  have hs : (∑ i, e i) ≤ m := by
    have : (∑ i, e i) + (r j).u = (∑ i, (r i).u) + (r j).d := by
      fin_cases j <;> simp [e, Fin.sum_univ_three] <;> omega
    omega
  have hb : 3 * 0.523 ≤ ∑ i, value p (r i) := by
    refine row_floor hp he e w (fun i => by unfold w; split <;> norm_num [β])
      ?_ (by norm_num) ?_
    · intro i
      apply scaled_bound hp
      by_cases hi : i = j
      · simp only [e, ite_eq_left hi, mul_comm _ β]
        exact le_add_of_nonneg_left (pow_nonneg zpos.le _)
      · simp only [e, ite_eq_right hi, mul_one]
        exact le_add_of_nonneg_right (mul_nonneg βpos.le (pow_nonneg zpos.le _))
    · have hw : (∏ i, w i) = β/(1+β)^3 := by simp [w, prod_div_distrib]
      rw [hw, mul_comm _ (z^m)]
      exact mul_le_mul (pow_le_pow_of_le_one zpos.le zlt.le hs)
        (by norm_num [β]) (by norm_num) (pow_nonneg zpos.le _)
  have hcharge : charge (r j).c = 3 := by unfold charge; split_ifs <;> first | rfl | omega
  rw [charge_total, single_charge hc, hcharge]
  linarith

lemma classify (hp : 0 < p) (he : p^3 = q^(∑ i, (r i).l) * z^m)
    (h : Budget m (fun i => (r i).u) (fun i => (r i).d) (fun i => (r i).c)) :
    Classified p r := by
  by_cases h0 : ∀ i, (r i).c = 0
  · exact Or.inl (empty_row hp he h h0)
  push Not at h0
  obtain ⟨j, hj⟩ := h0
  have hc : ∀ i, i ≠ j → (r i).c = 0 := fun i hi => h.unique j i hi.symm hj
  have hsum : ∑ i, (r i).c = (r j).c :=
    sum_eq_single_of_mem j (mem_univ _) fun i _ hi => hc i hi
  have ht := h.total
  have hd := h.mixed
  rw [hsum] at ht
  simp only [hsum] at hd
  by_cases hmany : 2 ≤ (r j).c
  · exact Or.inl (many_row hp he hmany hc (by have := hd j; omega))
  have hj1 : (r j).c = 1 := by omega
  by_cases hu : (∑ i, (r i).u) < m
  · exact Or.inl (cheap_row hp he hu)
  right
  by_cases hs : (∑ i, (r i).u) = m+1
  · left
    refine ordinary_row hp he hj1 hc true hs ?_
    intro i
    have := hd i
    simp
    omega
  · right
    refine ordinary_row hp he hj1 hc false (by simp; omega) ?_
    intro i
    have := hd i
    simp
    omega

end Five
