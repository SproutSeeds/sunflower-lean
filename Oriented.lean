module

public import Sunflower

@[expose] public section

/- A three-petal refinement of Della Fiore's local separator method.
   Imports his proof at d7abd36b21b9ba027e3d421a125535dccd6275b7 (Apache 2.0).
   We keep the original SunflowerFree, testPoly, sepDeg and ck definitions.
   The two orientations depend on both the distinguished point and the interval. -/
open Finset Sunflower
noncomputable section
namespace Oriented
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] in
/-- A coordinate restriction of a low degree polynomial can be lifted
    to a polynomial of the same degree on a larger family. -/
lemma extendLow {U V : Finset (Finset α)} {d : ℕ} {f : V → ℚ} (hf : f ∈ lowDeg V d) :
    ∃ g ∈ lowDeg U d, ∀ X (hX : X ∈ V) (hU : X ∈ U), g ⟨X,hU⟩ = f ⟨X,hX⟩ := by
  unfold lowDeg at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨J, hJ, rfl⟩ := hx
    exact ⟨res U (mono J), Submodule.subset_span ⟨J,hJ,rfl⟩, fun _ _ _ => rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun _ _ _ => rfl⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨g,hg,eg⟩ := ihx
    obtain ⟨h,hh,eh⟩ := ihy
    exact ⟨g+h, Submodule.add_mem _ hg hh, fun X hX hU => by
      simp only [Pi.add_apply, eg X hX hU, eh X hX hU]⟩
  | smul a x _ ih =>
    obtain ⟨g,hg,eg⟩ := ih
    exact ⟨a • g, Submodule.smul_mem _ a hg, fun X hX hU => by
      simp only [Pi.smul_apply, eg X hX hU]⟩

def tailOf {β : Type*} [LinearOrder β] (κ : Finset α → β)
    (U : Finset (Finset α)) (A : Finset α) := U.filter (κ A ≤ κ ·)

/-- The ordered count holds separately for each of the two orders, without
    requiring distinct sizes. A separator must still vanish on all ties. -/
lemma directional {β : Type*} [LinearOrder β] (κ : Finset α → β)
    {U : Finset (Finset α)} {S H : Finset α} (hU : ∀ X ∈ U, S ⊆ X ∧ X ⊆ H)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ∑ A ∈ U, z ^ sepDeg (tailOf κ U A) A ≤ (1+z) ^ (H \ S).card := by
  rw [← sum_pow_powerset]
  apply sum_le_of_card_filter_le U _ (fun A => sepDeg (tailOf κ U A) A) card
    (fun m => z ^ m) (pow_antitone hz hz') (fun m => pow_nonneg hz m)
  intro d
  apply card_le_of_triangular κ hU d (filter_subset _ _)
  intro A hA
  obtain ⟨g,hg,eg⟩ := extendLow (U := U)
    ((sepDeg_le_iff (tailOf κ U A) A d).1 (mem_filter.1 hA).2)
  refine ⟨g, hg, fun X hX => ⟨?_,?_⟩⟩
  · rintro rfl
    rw [eg _ (mem_filter.2 ⟨hX, le_rfl⟩) hX]
    simp [pt]
  · intro hne hle
    rw [eg _ (mem_filter.2 ⟨hX, hle⟩) hX]
    simp [pt, hne]

def HasLarger (U : Finset (Finset α)) (A : Finset α) : Prop := ∃ B ∈ U, A ⊂ B

open Classical in
def cut (U : Finset (Finset α)) (A : Finset α) :=
  if HasLarger U A then tailOf (fun X => OrderDual.toDual X.card) U A
  else tailOf card U A

open Classical in
def mult (U : Finset (Finset α)) (A : Finset α) : ℝ :=
  if HasLarger U A then 1 else 2

def score (z : ℝ) (U : Finset (Finset α)) (A : Finset α) : ℝ :=
  mult U A * z ^ sepDeg (cut U A) A

omit [Fintype α] [DecidableEq α] in
lemma mem_cut {U : Finset (Finset α)} {A X : Finset α} :
    X ∈ cut U A ↔ X ∈ U ∧ (HasLarger U A → X.card ≤ A.card) ∧
      (¬HasLarger U A → A.card ≤ X.card) := by
  classical
  by_cases h : HasLarger U A <;> simp [cut, h, tailOf]

lemma upper (F : Finset (Finset α)) {S H : Finset α} (hSH : S ⊆ H)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ∑ A ∈ interval F S H, score z (interval F S H) A ≤ 3 * (1+z) ^ (H.card-S.card) := by
  classical
  let U := interval F S H
  let up := fun A => z ^ sepDeg (tailOf card U A) A
  let dn := fun A => z ^ sepDeg (tailOf (fun X => OrderDual.toDual X.card) U A) A
  have h1 : ∑ A ∈ U, up A ≤ (1+z) ^ (H \ S).card :=
    directional card (interval_mem_bounds F S H) hz hz'
  have h2 : ∑ A ∈ U, dn A ≤ (1+z) ^ (H \ S).card :=
    directional (fun X => OrderDual.toDual X.card) (interval_mem_bounds F S H) hz hz'
  rw [← card_sdiff_of_subset hSH]
  calc
    _ ≤ ∑ A ∈ U, (2 * up A + dn A) := by
      apply sum_le_sum
      intro A _
      by_cases h : HasLarger U A
      · change score z U A ≤ _
        simp only [score, mult, cut, ite_eq_left h, one_mul, up, dn]
        exact le_add_of_nonneg_left (by positivity)
      · change score z U A ≤ _
        simp only [score, mult, cut, ite_eq_right h, up, dn]
        exact le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by rw [sum_add_distrib, ← Finset.mul_sum]; linarith

/-- A and two strict supersets in disjoint extension slots would form a sunflower. -/
lemma unique_direction {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    {A S : Finset α} (hA : A ∈ F) {R : Fin 3 → Finset α}
    (hR : ∀ i j, i ≠ j → Disjoint (R i) (R j)) {i j : Fin 3} (hij : i ≠ j)
    (hi : HasLarger (interval F S (A ∪ R i)) A)
    (hj : HasLarger (interval F S (A ∪ R j)) A) : False := by
  obtain ⟨B,hB,hAB⟩ := hi
  obtain ⟨C,hC,hAC⟩ := hj
  obtain ⟨hBF,_,hBi⟩ := mem_interval.1 hB
  obtain ⟨hCF,_,hCj⟩ := mem_interval.1 hC
  have hBC : B ∩ C = A := Subset.antisymm
    (subset_of_two_slots hR hij (inter_subset_left.trans hBi) (inter_subset_right.trans hCj))
    (subset_inter hAB.subset hAC.subset)
  have hne : B ≠ C := by
    intro h
    exact hAB.not_ge (subset_of_two_slots hR hij hBi (h.symm ▸ hCj))
  have hab := hAB.ne
  have hac := hAC.ne
  refine hF ![A,B,C] (by intro i; fin_cases i <;> simp [hA,hBF,hCF]) ⟨?_,A,?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> simp [hab,hac,hne,hab.symm,hac.symm,hne.symm]
  · intro x y
    fin_cases x <;> fin_cases y <;>
      simp [inter_eq_left.mpr hAB.subset, inter_eq_left.mpr hAC.subset,
        inter_eq_right.mpr hAB.subset, inter_eq_right.mpr hAC.subset, hBC,
        show C ∩ B = A by rw [inter_comm,hBC]]

/-- The polynomial isolates the diagonal even though the family need not
    be an antichain. A repeated pair meets at least one ascending cutoff. -/
lemma isolate {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    {A S : Finset α} (hA : A ∈ F) {R : Fin 3 → Finset α}
    (hRA : ∀ i, Disjoint (R i) A) (hR : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    {X : Fin 3 → Finset α}
    (hX : ∀ i, X i ∈ cut (interval F S (A ∪ R i)) A)
    (hP : testPoly 3 (A \ S) X ≠ 0) : X = fun _ => A := by
  have hm := fun i => mem_cut.1 (hX i)
  have hI := fun i => mem_interval.1 (hm i).1
  have hints := inter_eq_of_testPoly hRA hR (fun i => (hI i).2.1)
    (fun i => (hI i).2.2) hP
  obtain ⟨i,j,hij,hij'⟩ := exists_ne_of_not_injective fun hinj =>
    hF X (fun i => (hI i).1) ⟨hinj,_,hints⟩
  have hi : X i ⊆ A := subset_of_two_slots hR hij (hI i).2.2 (hij'.symm ▸ (hI j).2.2)
  have hei : X i = A := by
    apply eq_of_subset_of_card_le hi
    by_cases h : HasLarger (interval F S (A ∪ R i)) A
    · rw [hij']
      exact (hm j).2.2 (fun hj => unique_direction hF hA hR hij h hj)
    · exact (hm i).2.2 h
  have sub : ∀ k, A ⊆ X k := by
    intro k a ha
    have hm' : a ∈ X i ∩ X j := mem_inter.2 ⟨hei.symm ▸ ha, (hij'.symm.trans hei).symm ▸ ha⟩
    rw [hints i j hij] at hm'
    exact (mem_filter.1 hm').2 k
  funext k
  by_contra hne
  have hlarge : HasLarger (interval F S (A ∪ R k)) A :=
    ⟨X k, (hm k).1, ssubset_of_subset_of_ne (sub k) (Ne.symm hne)⟩
  exact hne (eq_of_subset_of_card_le (sub k) ((hm k).2.1 hlarge)).symm

lemma degree_budget {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    {A S : Finset α} (hA : A ∈ F) (hSA : S ⊆ A) (σ : α → Fin 3) :
    ∑ i, sepDeg (cut (interval F S (A ∪ part A σ i)) A) A ≤ A.card - S.card := by
  rw [← card_sdiff_of_subset hSA]
  refine sum_sepDeg_le (fun i => cut (interval F S (A ∪ part A σ i)) A) (fun _ => A)
    (fun i => mem_cut.2 ⟨mem_interval.2 ⟨hA,hSA,subset_union_left⟩, fun _ => le_rfl,
      fun _ => le_rfl⟩) (testPoly 3 (A \ S)) ?_ ?_ ?_
  · simpa using testPoly_mem 3 (A \ S)
  · rw [testPoly_ne_zero_iff]
    intro j hj
    right
    simp [cnt, (mem_sdiff.1 hj).1]
  · intro X hX hne
    by_contra h
    exact hne (isolate hF hA (part_disjoint_left A σ) (part_disjoint A σ) hX h)

omit [Fintype α] [DecidableEq α] in
lemma mult_positive (U : Finset (Finset α)) (A : Finset α) : 0 < mult U A := by
  unfold mult
  split <;> norm_num

lemma weight_budget {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    {A S : Finset α} (hA : A ∈ F) (σ : α → Fin 3) :
    4 ≤ ∏ i, mult (interval F S (A ∪ part A σ i)) A := by
  classical
  let U := fun i => interval F S (A ∪ part A σ i)
  have h : ∀ i j, i ≠ j → HasLarger (U i) A → ¬ HasLarger (U j) A :=
    fun _ _ hij => unique_direction hF hA (part_disjoint A σ) hij
  change 4 ≤ ∏ i, mult (U i) A
  rw [Fin.prod_univ_three]
  by_cases h0 : HasLarger (U 0) A
  · norm_num [mult, h0, h 0 1 (by decide) h0, h 0 2 (by decide) h0]
  by_cases h1 : HasLarger (U 1) A
  · norm_num [mult, h0, h1, h 1 2 (by decide) h1]
  by_cases h2 : HasLarger (U 2) A <;> norm_num [mult, h0, h1, h2]

def gain : ℝ := 4 ^ (1 / (3:ℝ))

lemma gain_pos : 0 < gain := by unfold gain; positivity
lemma gain_cube : gain ^ 3 = 4 := by
  unfold gain
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

/-- Weighted version of (8). The two upward intervals contribute 2 each. -/
lemma local_amgm {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    {A S : Finset α} (hA : A ∈ F) (hSA : S ⊆ A) (σ : α → Fin 3)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (ht' : t ≤ 1) :
    3 * (gain * ((ρ ^ 2) ^ (Fintype.card α - A.card) * t ^ (A.card - S.card))) ≤
      ∑ i, (ρ ^ 3) ^ (Fintype.card α - (A ∪ part A σ i).card) *
        score (t ^ 3) (interval F S (A ∪ part A σ i)) A := by
  let U := fun i => interval F S (A ∪ part A σ i)
  let L := fun i => Fintype.card α - (A ∪ part A σ i).card
  let d := fun i => sepDeg (cut (U i) A) A
  let G := fun i => (ρ ^ 3) ^ L i * (mult (U i) A * (t ^ 3) ^ d i)
  let N := Fintype.card α - A.card
  let m := A.card - S.card
  have hd : ∑ i, d i ≤ m := degree_budget hF hA hSA σ
  have hw : 4 ≤ ∏ i, mult (U i) A := weight_budget (S := S) hF hA σ
  have hL : ∑ i, L i = 2 * N := slot_facts A σ
  have hG : ∀ i, 0 ≤ G i := by
    intro i
    have := mult_positive (U i) A
    unfold G
    positivity
  have bound : (gain * ((ρ ^ 2) ^ N * t ^ m)) ^ 3 ≤ ∏ i, G i := by
    simp only [G, prod_mul_distrib, prod_pow_eq_pow_sum, hL]
    calc
      _ = (ρ ^ 3) ^ (2 * N) * (4 * (t ^ 3) ^ m) := by
        rw [mul_pow, gain_cube, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          ← pow_mul, ← pow_mul]
        ring
      _ ≤ _ := by
        have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht.le ht'
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hw (pow_le_pow_of_le_one (by positivity) ht3 hd)
            (by positivity) (by linarith)) (by positivity)
  have ham := amgm_fin (k := 3) (by decide) G hG
  have hg := gain_pos
  apply le_trans _ ham
  have root := Real.rpow_le_rpow (by positivity) bound (by positivity : (0:ℝ) ≤ 1 / (↑(3:ℕ) : ℝ))
  rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by decide : (3:ℕ) ≠ 0)] at root
  norm_num at root ⊢
  exact root

lemma lower {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    {A S : Finset α} (hA : A ∈ F) (hSA : S ⊆ A)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (ht' : t ≤ 1) :
    gain * ((3 * ρ ^ 2) ^ (Fintype.card α - A.card) * t ^ (A.card - S.card)) ≤
      ∑ H ∈ univ.filter (A ⊆ ·), (2 * ρ ^ 3) ^ (Fintype.card α - H.card) *
        score (t ^ 3) (interval F S H) A := by
  have hav := Sunflower.average (p := 3) (by decide) A
    (fun H => (ρ ^ 3) ^ (Fintype.card α - H.card) * score (t ^ 3) (interval F S H) A)
    (gain * ((ρ ^ 2) ^ (Fintype.card α - A.card) * t ^ (A.card - S.card)))
    (fun σ => by push_cast; exact local_amgm hF hA hSA σ hρ ht ht')
  push_cast at hav
  rw [show (3:ℝ) - 1 = 2 by norm_num] at hav
  refine le_trans (le_of_eq ?_) (le_trans hav (le_of_eq ?_))
  · rw [mul_pow]; ring
  · refine sum_congr rfl fun H _ => ?_
    rw [mul_pow, mul_assoc]

/-- A generating function for mixed sizes. The independent parameter a
    retains the size information that ordinary layer summation would lose. -/
theorem mixed {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    {ρ t a : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 ≤ a) :
    gain * ∑ A ∈ F, (a+t) ^ A.card * (3 * ρ ^ 2) ^ (Fintype.card α - A.card) ≤
    3 * (a + 2 * ρ ^ 3 + (1 + t ^ 3)) ^ Fintype.card α := by
  exact master F (fun A S H => score (t ^ 3) (interval F S H) A)
    a (2 * ρ ^ 3) t (3 * ρ ^ 2) (1 + t ^ 3) 3 gain ha (by positivity)
    (fun _ hA _ hSA => lower hF hA hSA hρ ht ht')
    (fun _ _ hSH => upper F hSH (by positivity) (pow_le_one₀ ht.le ht'))

/-- Constant multiplier, before optimization. -/
theorem bound_t {F : Finset (Finset α)} (hF : SunflowerFree 3 F)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (F.card : ℝ) ≤ (3 / gain) * (1 + rhoT 3 t) ^ Fintype.card α := by
  let r := rhoT 3 t
  have hr : 0 < r := rhoT_pos (by decide) ht.le ht'
  have hc : r ^ 3 = 1 + t ^ 3 - t := by
    simpa [r] using rhoT_pow (k := 3) (by decide) ht.le ht'
  have ha : 0 ≤ 3 * r ^ 2 - t := by
    have h := lam_pos (k := 3) (by decide) ht.le ht'
    norm_num at h
    exact sub_nonneg.mpr h.le
  have key := mixed hF hr ht ht' ha
  have heq : 3 * r ^ 2 - t + 2 * r ^ 3 + (1 + t ^ 3) = (1+r) * (3*r^2) := by
    linarith
  rw [sub_add_cancel, sum_pow_eq_card, heq, mul_pow (1+r) (3*r^2)] at key
  have hm : 0 < (3 * r ^ 2) ^ Fintype.card α := by positivity
  have hp := gain_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ hm
  change _ ≤ 3 * (1+r) ^ Fintype.card α * _
  linear_combination key

/-- No antichain, uniformity, rank, or intersection assumptions. -/
theorem family_bound {F : Finset (Finset α)} (hF : SunflowerFree 3 F) :
    (F.card : ℝ) ≤ (3 / (4:ℝ) ^ (1 / (3:ℝ))) * ck 3 ^ Fintype.card α := by
  have h := bound_t hF (sqrt_alpha_pos (k := 3) (by decide))
    (sqrt_alpha_lt_one (by decide)).le
  rw [rhoT_opt (by decide)] at h
  exact h

theorem sp_bound (n : ℕ) :
    (sp 3 n : ℝ) ≤ (3 / (4:ℝ) ^ (1 / (3:ℝ))) * ck 3 ^ n := by
  obtain ⟨F,hF,hcard⟩ := exists_card_eq_sp (n := n) (by decide : 1 ≤ 3)
  rw [← hcard]
  simpa using family_bound hF

theorem strict_improvement {n : ℕ} (hn : 1 ≤ n) :
    3 / (4:ℝ) ^ (1 / (3:ℝ)) * ck 3 ^ n < ((n:ℝ)+1) * ck 3 ^ n := by
  have hpos : 0 < ck 3 := by unfold ck; have := bk_pos (k := 3) (by decide); positivity
  apply mul_lt_mul_of_pos_right _ (pow_pos hpos _)
  change 3 / gain < _
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hg : (3:ℝ)/2 < gain := by
    by_contra! h
    have := pow_le_pow_left₀ gain_pos.le h 3
    rw [gain_cube] at this
    norm_num at this
  rw [div_lt_iff₀ gain_pos]
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') gain_pos.le]

end Oriented
