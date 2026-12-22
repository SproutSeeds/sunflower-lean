module

public import Bias

@[expose] public section
open Finset Sunflower
noncomputable section
namespace Transfer
variable {α : Type*} [DecidableEq α]

/-- Block every proper extension contained in H, using points outside A. -/
def Blocks (F : Finset (Finset α)) (A H T : Finset α) : Prop :=
  Disjoint T A ∧ ∀ B ∈ F, A ⊂ B → B ⊆ H → ∃ x ∈ T, x ∈ B

omit [DecidableEq α] in
lemma exists_blocks (F : Finset (Finset α)) (A H : Finset α) :
    ∃ m : ℕ, ∃ T, Blocks F A H T ∧ T.card = m := by
  classical
  refine ⟨_, H \ A, ⟨sdiff_disjoint, ?_⟩, rfl⟩
  intro B _ hAB hBH
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hAB.not_ge
  exact ⟨x,mem_sdiff.2 ⟨hBH hx,hx'⟩,hx⟩

open Classical in
def tau (F : Finset (Finset α)) (A H : Finset α) : ℕ := Nat.find (exists_blocks F A H)

omit [DecidableEq α] in
lemma optimal (F : Finset (Finset α)) (A H : Finset α) :
    ∃ T, Blocks F A H T ∧ T.card = tau F A H := by
  classical
  exact Nat.find_spec (exists_blocks F A H)

omit [DecidableEq α] in
lemma cover_bound {F : Finset (Finset α)} {A H T : Finset α} (h : Blocks F A H T) :
    tau F A H ≤ T.card := by
  classical
  exact Nat.find_min' (exists_blocks F A H) ⟨T,h,rfl⟩

lemma regular (F : Finset (Finset α)) (A : Finset α) :
    smooth (fun R => (tau F A (A ∪ R) : ℝ)) := by
  intro R i
  dsimp only
  constructor
  · obtain ⟨T,hT,he⟩ := optimal F A (A ∪ insert i R)
    have h : Blocks F A (A ∪ R) T := ⟨hT.1, fun B hB hAB hBR =>
      hT.2 B hB hAB (hBR.trans (union_subset_union Subset.rfl (subset_insert _ _)))⟩
    exact_mod_cast (cover_bound h).trans_eq he
  · by_cases hi : i ∈ A
    · rw [union_insert, insert_eq_of_mem (mem_union_left _ hi)]
      linarith
    obtain ⟨T,hT,he⟩ := optimal F A (A ∪ R)
    have h : Blocks F A (A ∪ insert i R) (insert i T) := by
      refine ⟨disjoint_insert_left.mpr ⟨hi,hT.1⟩, ?_⟩
      intro B hB hAB hBR
      by_cases hib : i ∈ B
      · exact ⟨i,mem_insert_self _ _,hib⟩
      have sub : B ⊆ A ∪ R := by
        intro x hx
        rcases mem_union.1 (hBR hx) with h | h
        · exact mem_union_left _ h
        rcases mem_insert.1 h with e | hr
        · exact (hib (e ▸ hx)).elim
        exact mem_union_right _ hr
      obtain ⟨x,hx,hxb⟩ := hT.2 B hB hAB sub
      exact ⟨x,mem_insert_of_mem hx,hxb⟩
    have cmp := (cover_bound h).trans (card_insert_le i T)
    rw [he] at cmp
    exact_mod_cast cmp

variable [Fintype α]

/-- With d disjoint slots there is an empty one among the strict extensions,
    or the extensions together with A give d+1 distinct petals. -/
lemma uncovered {d : ℕ} {F : Finset (Finset α)} (hF : SunflowerFree (d+1) F)
    {A : Finset α} (hA : A ∈ F) (σ : α → Fin d) :
    ∃ i, tau F A (A ∪ part A σ i) = 0 := by
  by_contra! hn
  have h : ∀ i, ∃ B ∈ F, A ⊂ B ∧ B ⊆ A ∪ part A σ i := by
    intro i
    by_contra! hn'
    have hem : Blocks F A (A ∪ part A σ i) ∅ :=
      ⟨by simp, fun B hB hAB hBR => (hn' B hB hAB hBR).elim⟩
    exact hn i (Nat.eq_zero_of_le_zero (cover_bound hem))
  choose B hB hAB hlim using h
  let X : Fin (d+1) → Finset α := Fin.cons A B
  have x0 : X 0 = A := Fin.cons_zero _ _
  have xs : ∀ i, X i.succ = B i := fun i => Fin.cons_succ _ _ _
  apply hF X
  · intro i
    cases i using Fin.cases with
    | zero => rwa [x0]
    | succ i => rw [xs]; exact hB _
  refine ⟨?_, A, ?_⟩
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · rename_i j
      rw [x0, xs]
      exact fun e => ((hAB j).ne e).elim
    · rename_i i
      rw [x0, xs]
      exact fun e => ((hAB i).ne e.symm).elim
    · rename_i i j
      rw [xs, xs]
      intro e
      by_contra hnij
      have ne : i ≠ j := fun hij => hnij (congrArg Fin.succ hij)
      exact (hAB i).not_ge (subset_of_two_slots (part_disjoint A σ) ne (hlim i)
        (e.symm ▸ hlim j))
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun h => (h rfl).elim
    · rename_i j
      rw [x0,xs]
      exact fun _ => inter_eq_left.mpr (hAB j).subset
    · rename_i i
      rw [x0,xs]
      exact fun _ => inter_eq_right.mpr (hAB i).subset
    · rename_i i j
      rw [xs,xs]
      intro h
      have ne : i ≠ j := fun hij => h (congrArg Fin.succ hij)
      exact Subset.antisymm (subset_of_two_slots (part_disjoint A σ) ne
        (inter_subset_left.trans (hlim i)) (inter_subset_right.trans (hlim j)))
        (subset_inter (hAB i).subset (hAB j).subset)

/-- Reindex the inclusion measure by upper endpoints H. -/
lemma to_slots (A : Finset α) {r : ℝ} (hr : 0 < r) (g : Finset α → ℝ) :
    r ^ (Fintype.card α - A.card) * av (univ \ A) r (fun R => g (A ∪ R)) =
    ∑ H ∈ univ.filter (A ⊆ ·), (r - 1) ^ (Fintype.card α - H.card) * g H := by
  unfold av
  rw [card_univ_sdiff, mul_div_cancel₀ _ (by positivity)]
  refine sum_bij (fun R _ => A ∪ R) (fun R _ => mem_filter.2 ⟨mem_univ _,subset_union_left⟩)
    ?_ ?_ ?_
  · intro R hR T hT e
    have hx : ∀ (X : Finset α), X ∈ (univ \ A).powerset → (A ∪ X) \ A = X := by
      intro X hX
      ext x
      have : x ∈ X → x ∉ A := fun h => (mem_sdiff.1 (mem_powerset.1 hX h)).2
      simp only [mem_sdiff,mem_union]
      tauto
    exact (hx R hR).symm.trans ((congrArg (· \ A) e).trans (hx T hT))
  · intro H hH
    exact ⟨H \ A,mem_powerset.2 (sdiff_subset_sdiff (subset_univ _) Subset.rfl),
      union_sdiff_of_subset (mem_filter.1 hH).2⟩
  · intro R hR
    have hd : Disjoint A R := disjoint_left.2 fun _ hA h =>
      (mem_sdiff.1 (mem_powerset.1 hR h)).2 hA
    rw [card_union_of_disjoint hd, Nat.sub_sub]

lemma expected {k : ℕ} (hk : 3 ≤ k) {F : Finset (Finset α)}
    (hF : SunflowerFree k F) {A : Finset α} (hA : A ∈ F) :
    av (univ \ A) k (fun R => (tau F A (A ∪ R) : ℝ)) ≤ (↑(k-2 : ℕ) : ℝ) ^ 2 := by
  cases k with
  | zero => omega
  | succ d =>
    let C : ℝ := (d:ℝ) - 1
    let g := fun H => if (tau F A H : ℝ) = 0 then (1:ℝ) else 0
    have hd : 1 ≤ d := by omega
    have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
    have hdpos : 0 < (d:ℝ) := by linarith
    have hC : 0 < C := by unfold C; linarith
    have zero : 1 / (d:ℝ) ≤ av (univ \ A) d (fun R => g (A ∪ R)) := by
      apply le_of_mul_le_mul_left _ (pow_pos hdpos (Fintype.card α - A.card))
      rw [to_slots A hdpos g]
      apply Sunflower.average hd
      intro σ
      obtain ⟨i,hi⟩ := uncovered hF hA σ
      have h1 : g (A ∪ part A σ i) = 1 := by simp [g,hi]
      rw [mul_one_div_cancel hdpos.ne', ← h1]
      apply single_le_sum (f := fun j => g (A ∪ part A σ j)) _ (mem_univ i)
      intro j _
      unfold g
      split <;> norm_num
    let f := fun R => (tau F A (A ∪ R) : ℝ)
    have hb := two_bias (univ \ A) hC (f := f) (fun _ => by unfold f; positivity) (regular F A)
    rw [show C+1=(d:ℝ) by unfold C; ring, show C+2=(↑(d+1 : ℕ):ℝ) by unfold C; push_cast; ring] at hb
    have hn : 0 ≤ av (univ \ A) (↑(d+1 : ℕ):ℝ) f := by
      have hr : 1 ≤ (↑(d+1 : ℕ):ℝ) := by push_cast; linarith
      exact (av_const _ hr 0).symm.le.trans (av_mono _ hr (fun _ => by unfold f; positivity))
    have hprod := (mul_le_mul_of_nonneg_left zero (add_nonneg hC.le hn)).trans hb
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hdpos] at hprod
    have he : (↑(d+1-2 : ℕ) : ℝ) = C := by
      rw [show d+1-2=d-1 by omega, Nat.cast_sub hd, Nat.cast_one]
    rw [he]
    change av _ _ f ≤ C^2
    have hc : (d:ℝ) = C + 1 := by unfold C; ring
    rw [hc] at hprod
    nlinarith

end Transfer
