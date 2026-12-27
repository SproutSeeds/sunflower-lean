module

public import Sunflower.SepDeg

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# Averaging over random partitions, and the weighted double count (§3.3)

* `average`: the averaging step from (8) to (9) in the proof of Theorem 2. Assigning each point outside `A`
  independently and uniformly to one of `p` parts, a fixed slot equals `H ⊇ A` with probability
  `(p-1)^{n-|H|}/p^{n-|A|}`. We avoid probability and sum over all maps `σ : α → Fin p`.
* `master`: the double counting that turns the local lower bounds into a global inequality
  (the end of the proof of Theorem 2).
-/

open Finset

namespace Sunflower

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The `i`-th part of the partition of the complement of `A` determined by `σ`. -/
def part (A : Finset α) {p : ℕ} (σ : α → Fin p) (i : Fin p) : Finset α :=
  (univ \ A).filter (σ · = i)

lemma part_disjoint_left (A : Finset α) {p : ℕ} (σ : α → Fin p) (i : Fin p) :
    Disjoint (part A σ i) A := by
  rw [disjoint_left]
  intro a ha
  exact (mem_sdiff.1 (mem_filter.1 ha).1).2

lemma part_disjoint (A : Finset α) {p : ℕ} (σ : α → Fin p) :
    ∀ i j, i ≠ j → Disjoint (part A σ i) (part A σ j) := by
  intro i j hij
  rw [disjoint_left]
  intro a hi hj
  exact hij ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2)

lemma sum_card_part (A : Finset α) {p : ℕ} (σ : α → Fin p) :
    ∑ i, (part A σ i).card = Fintype.card α - A.card := by
  rw [← card_univ_diff, card_eq_sum_card_fiberwise (f := σ) (t := univ) (fun _ _ => mem_univ _)]
  rfl

lemma card_union_part (A : Finset α) {p : ℕ} (σ : α → Fin p) (i : Fin p) :
    (A ∪ part A σ i).card = A.card + (part A σ i).card := by
  rw [card_union_of_disjoint (part_disjoint_left A σ i).symm]

/-- Number of maps `σ` for which the `i`-th slot `A ∪ part A σ i` equals a given `H ⊇ A`. -/
lemma card_fiber {p : ℕ} (A H : Finset α) (hAH : A ⊆ H) (i : Fin p) :
    (univ.filter fun σ : α → Fin p => A ∪ part A σ i = H).card =
      p ^ A.card * (p - 1) ^ (Fintype.card α - H.card) := by
  set t : α → Finset (Fin p) := fun a =>
    if a ∈ A then univ else if a ∈ H then {i} else univ.erase i with ht
  have hfil : (univ.filter fun σ : α → Fin p => A ∪ part A σ i = H) = Fintype.piFinset t := by
    ext σ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h a
      by_cases ha : a ∈ A
      · simp [ht, ha]
      · have hiff : a ∈ H ↔ σ a = i := by
          rw [← h]; simp [part, ha]
        by_cases haH : a ∈ H
        · simp [ht, ha, haH, hiff.1 haH]
        · simp only [ht, ha, haH, if_false, mem_erase, mem_univ, and_true]
          exact fun h' => haH (hiff.2 h')
    · intro h
      ext a
      simp only [part, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
      by_cases ha : a ∈ A
      · simp [ha, hAH ha]
      · have := h a
        by_cases haH : a ∈ H
        · simp only [ht, ha, haH, if_false, if_true, mem_singleton] at this
          simp [ha, haH, this]
        · simp only [ht, ha, haH, if_false, mem_erase, mem_univ, and_true] at this
          simp [ha, haH, this]
  rw [hfil, Fintype.card_piFinset]
  have hprod : ∀ a, (t a).card = (if a ∈ A then p else 1) * (if a ∈ univ \ H then p - 1 else 1) := by
    intro a
    by_cases ha : a ∈ A
    · simp [ht, ha, hAH ha]
    · by_cases haH : a ∈ H
      · simp [ht, ha, haH]
      · simp [ht, ha, haH, card_erase_of_mem]
  rw [Finset.prod_congr rfl fun a _ => hprod a, prod_mul_distrib, prod_ite_mem, prod_ite_mem,
    univ_inter, univ_inter, prod_const, prod_const, card_univ_diff]

/-- **Averaging step.** If for every partition `σ` of the complement of `A` into `p` parts the
slot weights `G (A ∪ R_i)` sum to at least `p Q`, then
`∑_{H ⊇ A} (p-1)^{n-|H|} G(H) ≥ p^{n-|A|} Q`. -/
theorem average {p : ℕ} (hp : 1 ≤ p) (A : Finset α) (G : Finset α → ℝ) (Q : ℝ)
    (h : ∀ σ : α → Fin p, p * Q ≤ ∑ i, G (A ∪ part A σ i)) :
    (p : ℝ) ^ (Fintype.card α - A.card) * Q ≤
      ∑ H ∈ univ.filter (A ⊆ ·), ((p : ℝ) - 1) ^ (Fintype.card α - H.card) * G H := by
  set Tot := ∑ H ∈ univ.filter (A ⊆ ·), ((p : ℝ) - 1) ^ (Fintype.card α - H.card) * G H
    with hTot
  have hsum : ∀ i : Fin p, ∑ σ : α → Fin p, G (A ∪ part A σ i) = (p : ℝ) ^ A.card * Tot := by
    intro i
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : α → Fin p => A ∪ part A σ i)
      (t := univ.filter (A ⊆ ·)) (fun σ _ => by simp [subset_union_left]), hTot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H hH => ?_
    have hAH : A ⊆ H := (mem_filter.1 hH).2
    have hc : ∑ σ ∈ univ.filter (fun σ : α → Fin p => A ∪ part A σ i = H), G (A ∪ part A σ i) =
        ∑ σ ∈ univ.filter (fun σ : α → Fin p => A ∪ part A σ i = H), G H :=
      Finset.sum_congr rfl fun σ hσ => by rw [(mem_filter.1 hσ).2]
    rw [hc, Finset.sum_const, nsmul_eq_mul, card_fiber A H hAH i]
    push_cast [Nat.cast_sub hp]
    ring
  have hlow : ∑ _σ : α → Fin p, ((p : ℝ) * Q) ≤ ∑ σ : α → Fin p, ∑ i, G (A ∪ part A σ i) :=
    Finset.sum_le_sum fun σ _ => h σ
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hsum i), Finset.sum_const,
    Finset.sum_const, card_univ, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul] at hlow
  push_cast at hlow
  have hpow : (p : ℝ) ^ Fintype.card α = (p : ℝ) ^ A.card * (p : ℝ) ^ (Fintype.card α - A.card) := by
    rw [← pow_add, Nat.add_sub_cancel' (card_le_univ A)]
  have hpos : (0 : ℝ) < p * p ^ A.card := by
    have : (0 : ℝ) < p := by exact_mod_cast hp
    positivity
  refine le_of_mul_le_mul_left ?_ hpos
  calc (p * p ^ A.card : ℝ) * (p ^ (Fintype.card α - A.card) * Q)
      = (p : ℝ) ^ Fintype.card α * (p * Q) := by rw [hpow]; ring
    _ ≤ (p : ℝ) * (p ^ A.card * Tot) := hlow
    _ = (p * p ^ A.card : ℝ) * Tot := by ring

/-- The exchange of summations `(A, S, H) ↦ (H, S, A)` over `S ⊆ A ⊆ H`, `A ∈ F`. -/
lemma triple_swap {β : Type*} [AddCommMonoid β] (F : Finset (Finset α))
    (f : Finset α → Finset α → Finset α → β) :
    ∑ A ∈ F, ∑ S ∈ A.powerset, ∑ H ∈ univ.filter (A ⊆ ·), f A S H =
      ∑ H : Finset α, ∑ S ∈ H.powerset, ∑ A ∈ interval F S H, f A S H := by
  rw [Finset.sum_comm' (t' := univ) (s' := fun S => F.filter (S ⊆ ·))
    (fun A S => by simp [and_comm])]
  rw [Finset.sum_congr rfl fun S _ =>
    Finset.sum_comm' (t' := univ) (s' := fun H => interval F S H)
      (fun A H => by simp [mem_interval]; tauto)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun H _ => ?_
  symm
  apply Finset.sum_subset (subset_univ _)
  intro S _ hS
  rw [mem_powerset] at hS
  apply Finset.sum_eq_zero
  intro A hA
  obtain ⟨-, hSA, hAH⟩ := mem_interval.1 hA
  exact absurd (hSA.trans hAH) hS

/-- **Weighted double count (end of the proof of Theorem 2).**
Local lower bounds for each `A ∈ F`, `S ⊆ A`, together with upper bounds on every interval,
give a global inequality. -/
theorem master (F : Finset (Finset α)) (w : Finset α → Finset α → Finset α → ℝ)
    (a x c M Z K κ0 : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x)
    (hlow : ∀ A ∈ F, ∀ S ⊆ A,
      κ0 * (M ^ (Fintype.card α - A.card) * c ^ (A.card - S.card)) ≤
        ∑ H ∈ univ.filter (A ⊆ ·), x ^ (Fintype.card α - H.card) * w A S H)
    (hup : ∀ S H, S ⊆ H → ∑ A ∈ interval F S H, w A S H ≤ K * Z ^ (H.card - S.card)) :
    κ0 * ∑ A ∈ F, (a + c) ^ A.card * M ^ (Fintype.card α - A.card) ≤
      K * (a + x + Z) ^ Fintype.card α := by
  calc κ0 * ∑ A ∈ F, (a + c) ^ A.card * M ^ (Fintype.card α - A.card)
      = ∑ A ∈ F, ∑ S ∈ A.powerset,
          a ^ S.card * (κ0 * (M ^ (Fintype.card α - A.card) * c ^ (A.card - S.card))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [← Finset.sum_pow_mul_eq_add_pow, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        ring
    _ ≤ ∑ A ∈ F, ∑ S ∈ A.powerset,
          a ^ S.card * ∑ H ∈ univ.filter (A ⊆ ·), x ^ (Fintype.card α - H.card) * w A S H := by
        refine Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun S hS => ?_
        exact mul_le_mul_of_nonneg_left (hlow A hA S (mem_powerset.1 hS)) (pow_nonneg ha _)
    _ = ∑ A ∈ F, ∑ S ∈ A.powerset, ∑ H ∈ univ.filter (A ⊆ ·),
          a ^ S.card * (x ^ (Fintype.card α - H.card) * w A S H) := by
        simp_rw [Finset.mul_sum]
    _ = ∑ H : Finset α, ∑ S ∈ H.powerset, ∑ A ∈ interval F S H,
          a ^ S.card * (x ^ (Fintype.card α - H.card) * w A S H) := triple_swap F _
    _ = ∑ H : Finset α, ∑ S ∈ H.powerset,
          a ^ S.card * x ^ (Fintype.card α - H.card) * ∑ A ∈ interval F S H, w A S H := by
        simp_rw [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ H : Finset α, ∑ S ∈ H.powerset,
          a ^ S.card * x ^ (Fintype.card α - H.card) * (K * Z ^ (H.card - S.card)) := by
        refine Finset.sum_le_sum fun H _ => Finset.sum_le_sum fun S hS => ?_
        exact mul_le_mul_of_nonneg_left (hup S H (mem_powerset.1 hS))
          (mul_nonneg (pow_nonneg ha _) (pow_nonneg hx _))
    _ = K * ∑ H ∈ (univ : Finset α).powerset, (a + Z) ^ H.card * x ^ (Fintype.card α - H.card) := by
        rw [powerset_univ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun H _ => ?_
        rw [← Finset.sum_pow_mul_eq_add_pow, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        ring
    _ = K * (a + x + Z) ^ Fintype.card α := by
        have h := Finset.sum_pow_mul_eq_add_pow (a + Z) x (univ : Finset α)
        rw [card_univ] at h
        rw [h]
        ring

end Sunflower
