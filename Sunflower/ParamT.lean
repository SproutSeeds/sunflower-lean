module

public import Sunflower.Corollaries

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Proof of Theorem 2 with a free parameter `t` (§3.3)

The paper proves Theorem 2 as follows. Fix `0 < t < 1` and put
`ρ = (1 + t^k - t^{k-2})^{1/k}`. Then every `k`-sunflower-free antichain satisfies
`|F| ≤ (1 + ρ)ⁿ`; the function `1 + t^k - t^{k-2}` is minimal at `t = √(1 - 2/k)`,
where `1 + ρ = c_k`.

* `lower_rho_t`: the averaged lower estimate (9) with natural-number exponents,
  `∑_{H ⊇ A} ((k-1)ρ^k)^{n-|H|} t^{k e(A;S,H)} ≥ (kρ^{k-1})^{n-|A|} t^{(k-2)|A \ S|}`;
* `antichain_bound_of_rho`: `|F| ≤ (1 + ρ)ⁿ` whenever `ρ^k = 1 + t^k - t^{k-2}` and
  `λ = kρ^{k-1} - t^{k-2} ≥ 0`;
* `rhoT k t`, and `antichain_bound_t`: `|F| ≤ (1 + ρ(t))ⁿ` for every `0 < t < 1`;
* `rhoPow_min`, `rhoT_opt`: the minimum is attained at `t = √(1 - 2/k)` and gives `c_k`;
* `antichain_bound_via_t`: Theorem 2 (`|F| ≤ c_kⁿ`) obtained along this route.
-/

open Finset Real

namespace Sunflower

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## The averaged lower estimate with the parameters `ρ, t` -/

/-- The estimate (9) of the proof of Theorem 2: for `ρ > 0` and `0 < t ≤ 1`,
`∑_{H ⊇ A} ((k-1)ρ^k)^{n-|H|} (t^k)^{e(A;S,H)} ≥ (kρ^{k-1})^{n-|A|} (t^{k-2})^{|A \ S|}`. -/
lemma lower_rho_t {k : ℕ} (hk : 3 ≤ k) {F : Finset (Finset α)} (hF : SunflowerFree k F)
    (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α))) {A S : Finset α} (hA : A ∈ F)
    (hSA : S ⊆ A) {ρ t : ℝ} (hρ : 0 < ρ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    1 * (((k : ℝ) * ρ ^ (k - 1)) ^ (Fintype.card α - A.card) *
        (t ^ (k - 2)) ^ (A.card - S.card)) ≤
      ∑ H ∈ univ.filter (A ⊆ ·), (((k : ℝ) - 1) * ρ ^ k) ^ (Fintype.card α - H.card) *
        (t ^ k) ^ sepDeg (interval F S H) A := by
  have hk0 : 0 < k := by omega
  set N := Fintype.card α - A.card with hN
  set s := A.card - S.card with hs
  have hσ : ∀ σ : α → Fin k,
      (k : ℝ) * ((ρ ^ (k - 1)) ^ N * (t ^ (k - 2)) ^ s) ≤
      ∑ i, (ρ ^ k) ^ (Fintype.card α - (A ∪ part A σ i).card) *
        (t ^ k) ^ sepDeg (interval F S (A ∪ part A σ i)) A := by
    intro σ
    set E := ∑ i, sepDeg (interval F S (A ∪ part A σ i)) A with hE
    have hG0 : ∀ i : Fin k, 0 ≤ (ρ ^ k) ^ (Fintype.card α - (A ∪ part A σ i).card) *
        (t ^ k) ^ sepDeg (interval F S (A ∪ part A σ i)) A := fun i => by positivity
    have hamgm := amgm_fin hk0 _ hG0
    have hdeg := sum_sepDeg_interval_le hF hanti hA hSA (part_disjoint_left A σ)
      (part_disjoint A σ)
    rw [card_sdiff_of_subset hSA] at hdeg
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, slot_facts] at hamgm
    -- the product is a `k`-th power
    have hprod : (ρ ^ k) ^ ((k - 1) * N) * (t ^ k) ^ E = (ρ ^ ((k - 1) * N) * t ^ E) ^ k := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k ((k - 1) * N),
        mul_comm k E]
    have hroot : ((ρ ^ k) ^ ((k - 1) * N) * (t ^ k) ^ E) ^ (1 / (k : ℝ)) =
        ρ ^ ((k - 1) * N) * t ^ E := by
      rw [hprod, one_div, pow_rpow_inv_natCast (by positivity) (by omega)]
    rw [hroot] at hamgm
    have hge : t ^ ((k - 2) * s) ≤ t ^ E := pow_le_pow_of_le_one ht0.le ht1 hdeg
    calc (k : ℝ) * ((ρ ^ (k - 1)) ^ N * (t ^ (k - 2)) ^ s)
        = (k : ℝ) * (ρ ^ ((k - 1) * N) * t ^ ((k - 2) * s)) := by rw [← pow_mul, ← pow_mul]
      _ ≤ (k : ℝ) * (ρ ^ ((k - 1) * N) * t ^ E) := by gcongr
      _ ≤ _ := hamgm
  have havg := average (p := k) (by omega) A
    (fun H => (ρ ^ k) ^ (Fintype.card α - H.card) * (t ^ k) ^ sepDeg (interval F S H) A) _ hσ
  calc 1 * (((k : ℝ) * ρ ^ (k - 1)) ^ N * (t ^ (k - 2)) ^ s)
      = (k : ℝ) ^ N * ((ρ ^ (k - 1)) ^ N * (t ^ (k - 2)) ^ s) := by rw [mul_pow]; ring
    _ ≤ _ := havg
    _ = _ := by
        refine Finset.sum_congr rfl fun H _ => ?_
        rw [mul_pow]; ring

/-! ## The bound `|F| ≤ (1 + ρ)ⁿ` -/

/-- **Proof of Theorem 2, main step.** If `ρ > 0`, `0 < t ≤ 1`, `ρ^k = 1 + t^k - t^{k-2}` and
`λ = kρ^{k-1} - t^{k-2} ≥ 0`, then every `k`-sunflower-free antichain has `|F| ≤ (1 + ρ)ⁿ`. -/
theorem antichain_bound_of_rho {k : ℕ} (hk : 3 ≤ k) {F : Finset (Finset α)}
    (hF : SunflowerFree k F) (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α)))
    {ρ t : ℝ} (hρ : 0 < ρ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hρk : ρ ^ k = 1 + t ^ k - t ^ (k - 2)) (hlam : t ^ (k - 2) ≤ (k : ℝ) * ρ ^ (k - 1)) :
    (F.card : ℝ) ≤ (1 + ρ) ^ Fintype.card α := by
  have hk3 : (3 : ℝ) ≤ k := three_le_cast hk
  have ha : 0 ≤ (k : ℝ) * ρ ^ (k - 1) - t ^ (k - 2) := by linarith
  have hx : 0 ≤ ((k : ℝ) - 1) * ρ ^ k := mul_nonneg (by linarith) (by positivity)
  have key := master F (fun A S H => (t ^ k) ^ sepDeg (interval F S H) A)
    ((k : ℝ) * ρ ^ (k - 1) - t ^ (k - 2)) (((k : ℝ) - 1) * ρ ^ k) (t ^ (k - 2))
    ((k : ℝ) * ρ ^ (k - 1)) (1 + t ^ k) 1 1 ha hx
    (fun A hA S hSA => lower_rho_t hk hF hanti hA hSA hρ ht0 ht1)
    (fun S H hSH => by
      rw [one_mul]
      exact sum_pow_sepDeg_le F hSH (pow_nonneg ht0.le k) (pow_le_one₀ ht0.le ht1))
  rw [sub_add_cancel, sum_pow_eq_card, one_mul, one_mul] at key
  -- `λ + (k-1)ρ^k + 1 + t^k = kρ^{k-1}(1 + ρ)`
  have hsucc : ρ ^ k = ρ ^ (k - 1) * ρ := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hsum : (k : ℝ) * ρ ^ (k - 1) - t ^ (k - 2) + ((k : ℝ) - 1) * ρ ^ k + (1 + t ^ k) =
      (k : ℝ) * ρ ^ (k - 1) * (1 + ρ) := by
    have : (k : ℝ) * ρ ^ (k - 1) * (1 + ρ) = (k : ℝ) * ρ ^ (k - 1) + k * ρ ^ k := by
      rw [hsucc]; ring
    rw [this]; linear_combination (-1 : ℝ) * hρk
  rw [hsum, mul_pow ((k : ℝ) * ρ ^ (k - 1)) (1 + ρ)] at key
  have hM : 0 < ((k : ℝ) * ρ ^ (k - 1)) ^ Fintype.card α := by
    have : (0 : ℝ) < k := by linarith
    positivity
  have key' : (F.card : ℝ) * ((k : ℝ) * ρ ^ (k - 1)) ^ Fintype.card α ≤
      (1 + ρ) ^ Fintype.card α * ((k : ℝ) * ρ ^ (k - 1)) ^ Fintype.card α := by
    rw [mul_comm ((1 + ρ) ^ Fintype.card α)]; exact key
  exact le_of_mul_le_mul_right key' hM

/-! ## The parameter `ρ(t)` -/

/-- `t - t³ < 1/2` on `[0, ∞)` (its maximum on `[0,1]` is `2/(3√3)`). -/
lemma t_sub_cube_lt_half {t : ℝ} (ht : 0 ≤ t) : t * (1 - t ^ 2) < 1 / 2 := by
  nlinarith [mul_nonneg (sq_nonneg (t - 0.6)) (by linarith : (0 : ℝ) ≤ t + 1.2)]

/-- For `0 ≤ t ≤ 1` and `k ≥ 3`: `1/2 < 1 + t^k - t^{k-2} ≤ 1`. -/
lemma rhoPow_bounds {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / 2 < 1 + t ^ k - t ^ (k - 2) ∧ 1 + t ^ k - t ^ (k - 2) ≤ 1 := by
  have hsplit : t ^ k = t ^ (k - 2) * t ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h1 : t ^ (k - 2) ≤ t := by
    calc t ^ (k - 2) ≤ t ^ 1 := pow_le_pow_of_le_one ht0 ht1 (by omega)
      _ = t := pow_one t
  have h2 : 0 ≤ 1 - t ^ 2 := by nlinarith
  have h3 : t ^ (k - 2) * (1 - t ^ 2) ≤ t * (1 - t ^ 2) := mul_le_mul_of_nonneg_right h1 h2
  have h4 := t_sub_cube_lt_half ht0
  have h5 : 0 ≤ t ^ (k - 2) := pow_nonneg ht0 _
  constructor
  · rw [hsplit]; nlinarith
  · rw [hsplit]; nlinarith

lemma rhoT_pos {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < rhoT k t :=
  rpow_pos_of_pos (by linarith [(rhoPow_bounds hk ht0 ht1).1]) _

lemma rhoT_pow {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rhoT k t ^ k = 1 + t ^ k - t ^ (k - 2) := by
  unfold rhoT
  rw [one_div, rpow_inv_natCast_pow (by linarith [(rhoPow_bounds hk ht0 ht1).1]) (by omega)]

lemma rhoT_le_one {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : rhoT k t ≤ 1 :=
  rpow_le_one (by linarith [(rhoPow_bounds hk ht0 ht1).1]) (rhoPow_bounds hk ht0 ht1).2
    (by have := cast_pos hk; positivity)

/-- `λ = kρ^{k-1} - t^{k-2} > 0`: from `ρ^k > 1/2` we get `kρ^{k-1} > 1 > t^{k-2}`. -/
lemma lam_pos {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ (k - 2) < (k : ℝ) * rhoT k t ^ (k - 1) := by
  have hk3 : (3 : ℝ) ≤ k := three_le_cast hk
  have hρ0 := rhoT_pos hk ht0 ht1
  have hρ1 := rhoT_le_one hk ht0 ht1
  have hhalf : 1 / 2 < rhoT k t ^ k := by
    rw [rhoT_pow hk ht0 ht1]; exact (rhoPow_bounds hk ht0 ht1).1
  have hle : rhoT k t ^ k ≤ rhoT k t ^ (k - 1) := pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
  have htk : t ^ (k - 2) ≤ 1 := pow_le_one₀ ht0 ht1
  nlinarith

/-- **Theorem 2, for every parameter.** For `0 < t < 1`, every `k`-sunflower-free antichain
satisfies `|F| ≤ (1 + ρ(t))ⁿ` with `ρ(t) = (1 + t^k - t^{k-2})^{1/k}`. -/
theorem antichain_bound_t {k : ℕ} (hk : 3 ≤ k) {F : Finset (Finset α)}
    (hF : SunflowerFree k F) (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α)))
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (F.card : ℝ) ≤ (1 + rhoT k t) ^ Fintype.card α :=
  antichain_bound_of_rho hk hF hanti (rhoT_pos hk ht0.le ht1.le) ht0 ht1.le
    (rhoT_pow hk ht0.le ht1.le) (lam_pos hk ht0.le ht1.le).le

/-! ## The optimal parameter `t = √(1 - 2/k)` -/

/-- `(t^k)^α = t^{k-2}` for `t ≥ 0`, with `α = 1 - 2/k`. -/
lemma pow_rpow_alpha {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    (t ^ k) ^ alpha k = t ^ (k - 2) := by
  have hk0 := cast_pos hk
  rw [← rpow_natCast t k, ← rpow_mul ht, ← rpow_natCast t (k - 2)]
  congr 1
  rw [Nat.cast_sub (by omega)]
  unfold alpha
  field_simp
  push_cast
  ring

/-- At `t = √α`: `t^k = α^{k/2} = zk k` and `t^{k-2} = α^{(k-2)/2} = zk k ^ α`,
so `1 + t^k - t^{k-2} = b`. -/
lemma rhoPow_sqrt_alpha {k : ℕ} (hk : 3 ≤ k) :
    1 + Real.sqrt (alpha k) ^ k - Real.sqrt (alpha k) ^ (k - 2) = bk k := by
  have hα := (alpha_pos hk).le
  have h1 : Real.sqrt (alpha k) ^ k = zk k := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hα]
    unfold zk
    congr 1
    ring
  have h2 : Real.sqrt (alpha k) ^ (k - 2) = zk k ^ alpha k := by
    rw [zA_eq hk, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hα, Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring
  rw [h1, h2]
  rfl

lemma sqrt_alpha_pos {k : ℕ} (hk : 3 ≤ k) : 0 < Real.sqrt (alpha k) :=
  Real.sqrt_pos.2 (alpha_pos hk)

lemma sqrt_alpha_lt_one {k : ℕ} (hk : 3 ≤ k) : Real.sqrt (alpha k) < 1 := by
  rw [Real.sqrt_lt' one_pos, one_pow]
  exact alpha_lt_one hk

/-- **End of the proof of Theorem 2.** The function `t ↦ 1 + t^k - t^{k-2}` is minimal on
`(0, 1]` at `t = √(1 - 2/k)`. -/
theorem rhoPow_min {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    1 + Real.sqrt (alpha k) ^ k - Real.sqrt (alpha k) ^ (k - 2) ≤ 1 + t ^ k - t ^ (k - 2) := by
  rw [rhoPow_sqrt_alpha hk, ← pow_rpow_alpha hk ht0.le]
  exact bk_le hk (pow_pos ht0 k) (pow_le_one₀ ht0.le ht1)

/-- At the optimal parameter, `1 + ρ = c_k` as in (4). -/
theorem rhoT_opt {k : ℕ} (hk : 3 ≤ k) : 1 + rhoT k (Real.sqrt (alpha k)) = ck k := by
  unfold rhoT ck
  rw [rhoPow_sqrt_alpha hk]

/-- `ρ(t)` is minimal at `t = √(1 - 2/k)`, so `1 + ρ(t) ≥ c_k` for every `0 < t ≤ 1`. -/
theorem ck_le_one_add_rhoT {k : ℕ} (hk : 3 ≤ k) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ck k ≤ 1 + rhoT k t := by
  rw [← rhoT_opt hk]
  unfold rhoT
  have h0 := (rhoPow_bounds hk (sqrt_alpha_pos hk).le (sqrt_alpha_lt_one hk).le).1
  have h := rpow_le_rpow (by linarith) (rhoPow_min hk ht0 ht1)
    (by have := cast_pos hk; positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  linarith

/-- **Theorem 2** (`|F| ≤ c_kⁿ`), obtained along the proof in the paper:
`antichain_bound_t` at `t = √(1 - 2/k)`. -/
theorem antichain_bound_via_t {k : ℕ} (hk : 3 ≤ k) {F : Finset (Finset α)}
    (hF : SunflowerFree k F) (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α))) :
    (F.card : ℝ) ≤ ck k ^ Fintype.card α := by
  have h := antichain_bound_t hk hF hanti (sqrt_alpha_pos hk) (sqrt_alpha_lt_one hk)
  rwa [rhoT_opt hk] at h

end Sunflower
