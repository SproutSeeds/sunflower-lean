module

public import Sunflower.LocalTest
public import Sunflower.Averaging
public import Sunflower.Constants

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Theorem 2: the local polynomial method

Theorem 2 of "Improved bounds for the Erdős–Szemerédi sunflower problem". For `k ≥ 3`, with
`c_k = 1 + ρ` as in (4):

* `antichain_bound`: every `k`-sunflower-free antichain `F ⊆ 2^[n]` has `|F| ≤ c_kⁿ`.
  This file runs the proof directly at the optimal parameter `t = √(1 - 2/k)`; the route of
  the paper with a free `t` is in `Sunflower/ParamT.lean` (`antichain_bound_t`,
  `antichain_bound_via_t`);
* `card_le_succ_mul` (**Theorem 2**, second part): `|F| ≤ (n+1) c_kⁿ` for every
  `k`-sunflower-free family (sum over the `n + 1` uniform layers); for `[n]` this is `sp_le`
  in `Corollaries.lean`.
-/

open Finset Real

namespace Sunflower

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Common bookkeeping -/

lemma interval_mem_bounds (F : Finset (Finset α)) (S H : Finset α) :
    ∀ X ∈ interval F S H, S ⊆ X ∧ X ⊆ H := fun _ hX => (mem_interval.1 hX).2

lemma sum_pow_powerset (z : ℝ) (T : Finset α) : ∑ J ∈ T.powerset, z ^ J.card = (1 + z) ^ T.card := by
  have := Finset.sum_pow_mul_eq_add_pow z 1 T
  simp only [one_pow, mul_one] at this
  rw [this, add_comm]

lemma pow_antitone {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : Antitone fun j : ℕ => z ^ j :=
  fun _ _ h => pow_le_pow_of_le_one hz0 hz1 h

/-- Upper bound `∑_{A ∈ F[S,H]} z^{e(A;S,H)} ≤ (1+z)^{|H|-|S|}` (inequality (6) of Lemma 4). -/
lemma sum_pow_sepDeg_le (F : Finset (Finset α)) {S H : Finset α} (hSH : S ⊆ H) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∑ A ∈ interval F S H, z ^ sepDeg (interval F S H) A ≤ (1 + z) ^ (H.card - S.card) := by
  have := sum_sepDeg_le_sum (interval_mem_bounds F S H) (fun j => z ^ j) (pow_antitone hz0 hz1)
    (fun j => pow_nonneg hz0 j)
  rwa [sum_pow_powerset, card_sdiff_of_subset hSH] at this

/-- Facts about the slots `H_i = A ∪ R_i` of a partition `σ`. -/
lemma slot_facts (A : Finset α) {k : ℕ} (σ : α → Fin k) :
    (∑ i, (Fintype.card α - (A ∪ part A σ i).card)) = (k - 1) * (Fintype.card α - A.card) := by
  have hr := sum_card_part A σ
  have hle : ∀ i, (part A σ i).card ≤ Fintype.card α - A.card := by
    intro i
    rw [← hr]
    exact Finset.single_le_sum (f := fun i => (part A σ i).card) (fun _ _ => Nat.zero_le _)
      (mem_univ i)
  have hA := card_le_univ A
  have heach : ∀ i, Fintype.card α - (A ∪ part A σ i).card =
      (Fintype.card α - A.card) - (part A σ i).card := by
    intro i
    rw [card_union_part]
    omega
  rw [Finset.sum_congr rfl fun i _ => heach i]
  have hsplit : ∑ i, ((Fintype.card α - A.card) - (part A σ i).card) + ∑ i, (part A σ i).card =
      k * (Fintype.card α - A.card) := by
    rw [← sum_add_distrib, Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hle i))]
    simp
  rw [hr] at hsplit
  rw [Nat.sub_one_mul]
  exact (Nat.sub_eq_of_eq_add hsplit.symm).symm

/-- The final arithmetic common to all three bounds. -/
lemma final_step {n k : ℕ} (hk : 0 < k) {Fc B κ0 K : ℝ} (hB : 0 < B) (hκ : 0 < κ0)
    (h : κ0 * (Fc * ((k : ℝ) * B ^ (((k : ℝ) - 1) / k)) ^ n) ≤
      K * ((k : ℝ) * B ^ (((k : ℝ) - 1) / k) + k * B) ^ n) :
    Fc ≤ K / κ0 * (1 + B ^ (1 / (k : ℝ))) ^ n := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsplit : B ^ (1 / (k : ℝ)) * B ^ (((k : ℝ) - 1) / k) = B := by
    rw [← rpow_add hB]
    have : 1 / (k : ℝ) + ((k : ℝ) - 1) / k = 1 := by field_simp; ring
    rw [this, rpow_one]
  have h1 : (k : ℝ) * B ^ (((k : ℝ) - 1) / k) + k * B =
      ((k : ℝ) * B ^ (((k : ℝ) - 1) / k)) * (1 + B ^ (1 / (k : ℝ))) := by
    linear_combination (-(k : ℝ)) * hsplit
  rw [h1] at h
  obtain ⟨M, hMdef⟩ : ∃ M, M = (k : ℝ) * B ^ (((k : ℝ) - 1) / k) := ⟨_, rfl⟩
  rw [← hMdef, mul_pow M] at h
  have hM : 0 < M := by rw [hMdef]; positivity
  have hMn : 0 < M ^ n := pow_pos hM n
  have h2 : (κ0 * Fc) * M ^ n ≤ (K * (1 + B ^ (1 / (k : ℝ))) ^ n) * M ^ n := by
    calc (κ0 * Fc) * M ^ n = κ0 * (Fc * M ^ n) := by ring
      _ ≤ K * (M ^ n * (1 + B ^ (1 / (k : ℝ))) ^ n) := h
      _ = (K * (1 + B ^ (1 / (k : ℝ))) ^ n) * M ^ n := by ring
  have h3 := le_of_mul_le_mul_right h2 hMn
  rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
  linarith

lemma sum_pow_eq_card (F : Finset (Finset α)) (M : ℝ) :
    ∑ A ∈ F, M ^ A.card * M ^ (Fintype.card α - A.card) = F.card * M ^ Fintype.card α := by
  rw [Finset.sum_congr rfl fun A _ => by
      rw [← pow_add, Nat.add_sub_cancel' (card_le_univ A)], sum_const, nsmul_eq_mul]

/-- The parameters `M = kρ^{k-1}`, `x = (k-1)ρ^k` and `λ = M - t^{k-2}` (with `ρ^k = bk k`,
`t^k = zk k`, `t^{k-2} = zk k ^ α`), `λ ≥ 0`, and `λ + x + 1 + t^k = M + kρ^k`. -/
lemma params {k : ℕ} (hk : 3 ≤ k) :
    0 ≤ (k : ℝ) * bk k ^ (((k : ℝ) - 1) / k) - zk k ^ alpha k ∧
    ((k : ℝ) * bk k ^ (((k : ℝ) - 1) / k) - zk k ^ alpha k) + ((k : ℝ) - 1) * bk k +
      (1 + zk k) = (k : ℝ) * bk k ^ (((k : ℝ) - 1) / k) + k * bk k := by
  have h3 := three_le_cast hk
  constructor
  · have h1 := bk_le_rpow hk
    have h2 := one_third_le_bk hk
    have h4 := zA_le_one hk
    have h5 : (3 : ℝ) * (1 / 3) ≤ k * bk k ^ (((k : ℝ) - 1) / k) :=
      mul_le_mul h3 (h2.trans h1) (by norm_num) (by linarith)
    linarith
  · unfold bk; ring

/-! ## Antichains -/

/-- The averaged lower estimate (9), with the parameters of the proof of Theorem 2 at the optimal
`t = √(1 - 2/k)` (real exponents). -/
lemma antichain_lower {k : ℕ} (hk : 3 ≤ k) {F : Finset (Finset α)} (hF : SunflowerFree k F)
    (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α))) {A S : Finset α} (hA : A ∈ F)
    (hSA : S ⊆ A) :
    1 * (((k : ℝ) * bk k ^ (((k : ℝ) - 1) / k)) ^ (Fintype.card α - A.card) *
        (zk k ^ alpha k) ^ (A.card - S.card)) ≤
      ∑ H ∈ univ.filter (A ⊆ ·), (((k : ℝ) - 1) * bk k) ^ (Fintype.card α - H.card) *
        zk k ^ sepDeg (interval F S H) A := by
  have hk0 : 0 < k := by omega
  have hB0 := bk_pos hk
  have hz0 := z_pos hk
  have hz1 := z_lt_one hk
  have hkR := cast_pos hk
  have e1 : (((k - 1 : ℕ) : ℝ) / k) = ((k : ℝ) - 1) / k := by
    rw [Nat.cast_sub (by omega)]; simp
  have e2 : (((k - 2 : ℕ) : ℝ) / k) = alpha k := by
    rw [Nat.cast_sub (by omega)]; unfold alpha; field_simp; push_cast; ring
  have hσ : ∀ σ : α → Fin k,
      (k : ℝ) * ((bk k ^ (((k : ℝ) - 1) / k)) ^ (Fintype.card α - A.card) *
        (zk k ^ alpha k) ^ (A.card - S.card)) ≤
      ∑ i, bk k ^ (Fintype.card α - (A ∪ part A σ i).card) *
        zk k ^ sepDeg (interval F S (A ∪ part A σ i)) A := by
    intro σ
    have hG0 : ∀ i : Fin k, 0 ≤ bk k ^ (Fintype.card α - (A ∪ part A σ i).card) *
        zk k ^ sepDeg (interval F S (A ∪ part A σ i)) A := fun i => by positivity
    have hamgm := amgm_fin hk0 _ hG0
    have hdeg := sum_sepDeg_interval_le hF hanti hA hSA (part_disjoint_left A σ)
      (part_disjoint A σ)
    rw [card_sdiff_of_subset hSA] at hdeg
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, slot_facts] at hamgm
    have hge : bk k ^ ((k - 1) * (Fintype.card α - A.card)) *
          zk k ^ ((k - 2) * (A.card - S.card)) ≤
        bk k ^ ((k - 1) * (Fintype.card α - A.card)) *
          zk k ^ (∑ i, sepDeg (interval F S (A ∪ part A σ i)) A) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz0.le hz1.le hdeg) (by positivity)
    have hroot : (bk k ^ (((k : ℝ) - 1) / k)) ^ (Fintype.card α - A.card) *
          (zk k ^ alpha k) ^ (A.card - S.card) =
        (bk k ^ ((k - 1) * (Fintype.card α - A.card)) *
          zk k ^ ((k - 2) * (A.card - S.card))) ^ (1 / (k : ℝ)) := by
      rw [mul_rpow (by positivity) (by positivity), rpow_pow_mul _ hB0.le,
        rpow_pow_mul _ hz0.le, e1, e2]
    rw [hroot]
    calc (k : ℝ) * (bk k ^ ((k - 1) * (Fintype.card α - A.card)) *
          zk k ^ ((k - 2) * (A.card - S.card))) ^ (1 / (k : ℝ))
        ≤ (k : ℝ) * (bk k ^ ((k - 1) * (Fintype.card α - A.card)) *
          zk k ^ (∑ i, sepDeg (interval F S (A ∪ part A σ i)) A)) ^ (1 / (k : ℝ)) := by
          gcongr
      _ ≤ _ := hamgm
  have havg := average (p := k) (by omega) A
    (fun H => bk k ^ (Fintype.card α - H.card) * zk k ^ sepDeg (interval F S H) A) _ hσ
  calc 1 * (((k : ℝ) * bk k ^ (((k : ℝ) - 1) / k)) ^ (Fintype.card α - A.card) *
        (zk k ^ alpha k) ^ (A.card - S.card))
      = (k : ℝ) ^ (Fintype.card α - A.card) *
        ((bk k ^ (((k : ℝ) - 1) / k)) ^ (Fintype.card α - A.card) *
          (zk k ^ alpha k) ^ (A.card - S.card)) := by rw [mul_pow]; ring
    _ ≤ _ := havg
    _ = _ := by
        refine Finset.sum_congr rfl fun H _ => ?_
        rw [mul_pow]; ring

/-- **Theorem 2.** Every `k`-sunflower-free antichain `F` of subsets of an `n`-element set
satisfies `|F| ≤ c_kⁿ`. -/
theorem antichain_bound {k : ℕ} (hk : 3 ≤ k) {F : Finset (Finset α)} (hF : SunflowerFree k F)
    (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α))) :
    (F.card : ℝ) ≤ ck k ^ Fintype.card α := by
  have hz0 := z_pos hk
  have hz1 := z_lt_one hk
  obtain ⟨ha, hsum⟩ := params hk
  have hx : 0 ≤ ((k : ℝ) - 1) * bk k :=
    mul_nonneg (by have := three_le_cast hk; linarith) (bk_pos hk).le
  have key := master F (fun A S H => zk k ^ sepDeg (interval F S H) A)
    ((k : ℝ) * bk k ^ (((k : ℝ) - 1) / k) - zk k ^ alpha k) (((k : ℝ) - 1) * bk k)
    (zk k ^ alpha k) ((k : ℝ) * bk k ^ (((k : ℝ) - 1) / k)) (1 + zk k) 1 1 ha hx
    (fun A hA S hSA => antichain_lower hk hF hanti hA hSA)
    (fun S H hSH => by rw [one_mul]; exact sum_pow_sepDeg_le F hSH hz0.le hz1.le)
  rw [sub_add_cancel, sum_pow_eq_card, hsum] at key
  have := final_step (n := Fintype.card α) (by omega : 0 < k) (bk_pos hk) one_pos key
  rw [div_one, one_mul] at this
  exact this

/-! ## Uniform layers -/

/-- The `j`-th uniform layer of a family. -/
def layer (F : Finset (Finset α)) (j : ℕ) : Finset (Finset α) := F.filter (·.card = j)

lemma layer_antichain (F : Finset (Finset α)) (j : ℕ) :
    IsAntichain (· ⊆ ·) (layer F j : Set (Finset α)) := by
  intro X hX Y hY hne hXY
  have h1 := (mem_filter.1 (mem_coe.1 hX)).2
  have h2 := (mem_filter.1 (mem_coe.1 hY)).2
  exact hne (eq_of_subset_of_card_le hXY (by omega))

lemma layer_sunflowerFree {k : ℕ} {F : Finset (Finset α)} (hF : SunflowerFree k F) (j : ℕ) :
    SunflowerFree k (layer F j) :=
  fun A hA => hF A fun i => (mem_filter.1 (hA i)).1

/-- Any family is the union of its `n + 1` uniform layers. -/
lemma card_le_succ_mul_of {F : Finset (Finset α)} {X : ℝ}
    (h : ∀ j, ((layer F j).card : ℝ) ≤ X) : (F.card : ℝ) ≤ (Fintype.card α + 1) * X := by
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (Fintype.card α + 1))
    (fun A _ => mem_range.2 (Nat.lt_succ_of_le (card_le_univ A)))]
  push_cast
  calc ∑ j ∈ range (Fintype.card α + 1), (({a ∈ F | a.card = j}).card : ℝ)
      ≤ ∑ _j ∈ range (Fintype.card α + 1), X := Finset.sum_le_sum fun j _ => h j
    _ = (Fintype.card α + 1) * X := by simp

/-- **Theorem 2, second part.** Every `k`-sunflower-free family satisfies `|F| ≤ (n+1) c_kⁿ`. -/
theorem card_le_succ_mul {k : ℕ} (hk : 3 ≤ k) {F : Finset (Finset α)} (hF : SunflowerFree k F) :
    (F.card : ℝ) ≤ (Fintype.card α + 1) * ck k ^ Fintype.card α :=
  card_le_succ_mul_of fun j => antichain_bound hk (layer_sunflowerFree hF j) (layer_antichain F j)

end Sunflower
