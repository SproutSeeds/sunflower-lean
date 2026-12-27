module

public import Sunflower.SepDeg

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-!
# A local sunflower inequality (Lemma 5)

Given a member `A` of the family, `S ⊆ A`, and pairwise disjoint sets `R_1, …, R_p` disjoint
from `A` (possibly empty; they need not cover `[n] \ A`), put `H_i = A ∪ R_i`. The polynomial
`P(X_1, …, X_p) = ∏_{j ∈ A \ S} ∏_{ℓ = 2}^{p-1} (∑_i X_i(j) - ℓ)`
has degree `(p-2)|A \ S|` and isolates `(A, …, A)` on suitable products of intervals.
-/

open Finset

namespace Sunflower

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Number of slots of `X` containing the point `j`. -/
def cnt {p : ℕ} (X : Fin p → Finset α) (j : α) : ℕ := (univ.filter fun i => j ∈ X i).card

/-- The linear form `∑_i X_i(j) - ℓ`. -/
def linF (p : ℕ) (j : α) (l : ℕ) : (Fin p → Finset α) → ℚ := fun X => (∑ i, mono {j} (X i)) - l

/-- The test polynomial `∏_{j ∈ T} ∏_{ℓ = 2}^{p-1} (∑_i X_i(j) - ℓ)`. -/
def testPoly (p : ℕ) (T : Finset α) : (Fin p → Finset α) → ℚ := ∏ j ∈ T, ∏ l ∈ Ico 2 p, linF p j l

lemma sum_mono_singleton {p : ℕ} (X : Fin p → Finset α) (j : α) :
    ∑ i, mono {j} (X i) = cnt X j := by
  simp [mono, cnt, Finset.sum_boole]

lemma testPoly_apply (p : ℕ) (T : Finset α) (X : Fin p → Finset α) :
    testPoly p T X = ∏ j ∈ T, ∏ l ∈ Ico 2 p, ((cnt X j : ℚ) - l) := by
  simp [testPoly, Finset.prod_apply, linF, sum_mono_singleton]

lemma testPoly_ne_zero_iff {p : ℕ} {T : Finset α} {X : Fin p → Finset α} :
    testPoly p T X ≠ 0 ↔ ∀ j ∈ T, cnt X j < 2 ∨ p ≤ cnt X j := by
  rw [testPoly_apply, prod_ne_zero_iff]
  refine forall₂_congr fun j _ => ?_
  rw [prod_ne_zero_iff]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    exact h (cnt X j) (mem_Ico.2 hc) (by simp)
  · intro h l hl hzero
    rw [sub_eq_zero, Nat.cast_inj] at hzero
    rw [mem_Ico] at hl
    omega

lemma linF_mem (p : ℕ) (j : α) (l : ℕ) : linF p j l ∈ polyLE p 1 := by
  have : linF p j l = (∑ i, fun X : Fin p → Finset α => mono {j} (X i)) - fun _ => (l : ℚ) := by
    funext X; simp [linF, Finset.sum_apply]
  rw [this]
  exact Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => var_mem_polyLE p i j)
    (const_mem_polyLE p 1 _)

lemma testPoly_mem (p : ℕ) (T : Finset α) : testPoly p T ∈ polyLE p ((p - 2) * T.card) := by
  have h := prod_mem_polyLE T _ (fun _ => ∑ _l ∈ Ico 2 p, 1) fun j _ =>
    prod_mem_polyLE (Ico 2 p) (linF p j) (fun _ => 1) fun l _ => linF_mem p j l
  simp only [sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at h
  rwa [mul_comm] at h

/-- On products of intervals `[S, A ∪ R_i]`, a nonzero value of the test polynomial forces all
pairwise intersections to equal the common intersection. -/
lemma inter_eq_of_testPoly {p : ℕ} {A S : Finset α} {R : Fin p → Finset α}
    (hRA : ∀ i, Disjoint (R i) A) (hR : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    {X : Fin p → Finset α} (hXS : ∀ i, S ⊆ X i) (hXH : ∀ i, X i ⊆ A ∪ R i)
    (hP : testPoly p (A \ S) X ≠ 0) :
    ∀ i j, i ≠ j → X i ∩ X j = univ.filter fun a => ∀ k, a ∈ X k := by
  intro i j hij
  ext a
  simp only [mem_inter, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hi, hj⟩ k
    by_cases haA : a ∈ A
    · by_cases haS : a ∈ S
      · exact hXS k haS
      · have hc := testPoly_ne_zero_iff.1 hP a (mem_sdiff.2 ⟨haA, haS⟩)
        have h2 : 2 ≤ cnt X a := by
          have hsub : ({i, j} : Finset (Fin p)) ⊆ univ.filter fun k => a ∈ X k := by
            intro k hk
            simp only [mem_insert, mem_singleton] at hk
            rcases hk with rfl | rfl <;> simp [hi, hj]
          have := card_le_card hsub
          rwa [card_pair hij] at this
        have hle : cnt X a ≤ p := (card_filter_le _ _).trans (by simp)
        have hp' : cnt X a = Fintype.card (Fin p) := by simp; omega
        have huniv : (univ.filter fun k => a ∈ X k) = univ := eq_univ_of_card _ hp'
        have : k ∈ univ.filter fun k => a ∈ X k := by rw [huniv]; exact mem_univ k
        exact (mem_filter.1 this).2
    · exfalso
      have hai : a ∈ R i := by
        rcases mem_union.1 (hXH i hi) with h | h
        · exact absurd h haA
        · exact h
      have haj : a ∈ R j := by
        rcases mem_union.1 (hXH j hj) with h | h
        · exact absurd h haA
        · exact h
      exact disjoint_left.1 (hR i j hij) hai haj
  · intro h
    exact ⟨h i, h j⟩

/-- A common member of two different slots lies in `A`. -/
lemma subset_of_two_slots {p : ℕ} {A : Finset α} {R : Fin p → Finset α}
    (hR : ∀ i j, i ≠ j → Disjoint (R i) (R j)) {Y : Finset α} {i j : Fin p} (hij : i ≠ j)
    (hi : Y ⊆ A ∪ R i) (hj : Y ⊆ A ∪ R j) : Y ⊆ A := by
  intro a ha
  by_contra haA
  have h1 : a ∈ R i := (mem_union.1 (hi ha)).resolve_left haA
  have h2 : a ∈ R j := (mem_union.1 (hj ha)).resolve_left haA
  exact disjoint_left.1 (hR i j hij) h1 h2

lemma exists_ne_of_not_injective {p : ℕ} {X : Fin p → Finset α} (h : ¬ Function.Injective X) :
    ∃ i j, i ≠ j ∧ X i = X j := by
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨i, j, hX, hij⟩ := h
  exact ⟨i, j, hij, hX⟩

/-- The isolation property of the test polynomial for antichains (proof of Lemma 5). -/
lemma eq_const_of_testPoly {p : ℕ} {F : Finset (Finset α)} (hF : SunflowerFree p F)
    (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α))) {A S : Finset α} (hA : A ∈ F)
    {R : Fin p → Finset α} (hRA : ∀ i, Disjoint (R i) A)
    (hR : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    {X : Fin p → Finset α} (hX : ∀ i, X i ∈ interval F S (A ∪ R i))
    (hP : testPoly p (A \ S) X ≠ 0) : X = fun _ => A := by
  have hXF : ∀ i, X i ∈ F := fun i => (mem_interval.1 (hX i)).1
  have hint := inter_eq_of_testPoly hRA hR (fun i => (mem_interval.1 (hX i)).2.1)
    (fun i => (mem_interval.1 (hX i)).2.2) hP
  obtain ⟨i, j, hij, hXij⟩ := exists_ne_of_not_injective fun hinj => hF X hXF ⟨hinj, _, hint⟩
  have hsub : ∀ k, X i ⊆ X k := by
    intro k a ha
    have : a ∈ X i ∩ X j := mem_inter.2 ⟨ha, hXij ▸ ha⟩
    rw [hint i j hij] at this
    exact (mem_filter.1 this).2 k
  have hall : ∀ k, X k = X i := fun k => (hanti.eq (hXF i) (hXF k) (hsub k)).symm
  have hYA : X i ⊆ A := subset_of_two_slots hR hij (mem_interval.1 (hX i)).2.2
    (hXij ▸ (mem_interval.1 (hX j)).2.2)
  have hYeq : X i = A := hanti.eq (hXF i) hA hYA
  funext k
  rw [hall k, hYeq]

/-- **Lemma 5 (localizing the sunflower test).** For a `p`-sunflower-free antichain `F`, `A ∈ F`, `S ⊆ A` and a partition of the
complement of `A` into `R_1, …, R_p`, `∑_i e(A; S, A ∪ R_i) ≤ (p-2)|A \ S|`. -/
theorem sum_sepDeg_interval_le {p : ℕ} {F : Finset (Finset α)} (hF : SunflowerFree p F)
    (hanti : IsAntichain (· ⊆ ·) (F : Set (Finset α))) {A S : Finset α} (hA : A ∈ F)
    (hSA : S ⊆ A) {R : Fin p → Finset α} (hRA : ∀ i, Disjoint (R i) A)
    (hR : ∀ i j, i ≠ j → Disjoint (R i) (R j)) :
    ∑ i, sepDeg (interval F S (A ∪ R i)) A ≤ (p - 2) * (A \ S).card := by
  refine sum_sepDeg_le (fun i => interval F S (A ∪ R i)) (fun _ => A)
    (fun i => mem_interval.2 ⟨hA, hSA, subset_union_left⟩) (testPoly p (A \ S))
    (testPoly_mem p _) ?_ ?_
  · rw [testPoly_ne_zero_iff]
    intro j hj
    right
    simp [cnt, (mem_sdiff.1 hj).1]
  · intro X hX hne
    by_contra h
    exact hne (eq_const_of_testPoly hF hanti hA hRA hR hX h)

end Sunflower
