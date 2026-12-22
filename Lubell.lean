module

public import Sunflower

@[expose] public section

/- The covering inequality for ordered partitions. Multiplying the Lubell
   sum by |V|! keeps the proof, including the empty ground set, integral. -/
open Finset
namespace Windows
variable {α β : Type*} [DecidableEq α]

def mass (V : Finset α) (f : Finset α → ℕ) :=
  ∑ T ∈ V.powerset, f T * T.card.factorial * (V.card - T.card).factorial

private lemma isolate (V : Finset α) (f : Finset α → ℕ) (U : Finset α) (h : U ⊆ V) :
    (∑ T ∈ V.powerset with T ≠ U, f T) + f U = ∑ T ∈ V.powerset, f T := by
  rw [show (V.powerset.filter (· ≠ U)) = V.powerset.erase U by
        ext T; simp only [mem_filter, mem_erase, and_comm]]
  exact sum_erase_add _ _ (mem_powerset.mpr h)

lemma mass_miss (V : Finset α) (f : Finset α → ℕ) :
    (∑ x ∈ V, mass (V.erase x) f) + f V * V.card.factorial = mass V f := by
  let g := fun T : Finset α => f T * T.card.factorial * (V.card - 1 - T.card).factorial
  have he (x : α) (hx : x ∈ V) :
      mass (V.erase x) f = ∑ T ∈ V.powerset with x ∉ T, g T := by
    have h : (V.erase x).powerset = V.powerset.filter (x ∉ ·) := by
      ext T
      simp only [mem_powerset, mem_filter, subset_erase]
    unfold mass
    rw [card_erase_of_mem hx, h]
  rw [sum_congr rfl he]
  simp_rw [sum_filter]
  rw [sum_comm]
  have hsum : (∑ T ∈ V.powerset, ∑ x ∈ V, if x ∉ T then g T else 0) =
      ∑ T ∈ V.powerset with T ≠ V, f T * T.card.factorial * (V.card-T.card).factorial := by
    rw [sum_filter]
    refine sum_congr rfl fun T hT => ?_
    have hs := mem_powerset.mp hT
    rw [← sum_filter, show V.filter (· ∉ T) = V \ T by ext; simp, sum_const,
        smul_eq_mul, card_sdiff_of_subset hs]
    by_cases h : T = V
    · simp [h]
    rw [ite_eq_left h]
    have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs, h⟩)
    have fac : (V.card-T.card).factorial =
        (V.card-T.card) * (V.card-1-T.card).factorial := by
      have heq : V.card-T.card = V.card-1-T.card+1 := by omega
      rw [heq, Nat.factorial_succ]
    rw [fac]
    unfold g
    ac_rfl
  rw [hsum]
  simpa [mass] using isolate V
    (fun T => f T * T.card.factorial * (V.card-T.card).factorial) V Subset.rfl

lemma mass_hit (V : Finset α) (f : Finset α → ℕ) :
    (∑ x ∈ V, mass (V.erase x) (fun T => f (insert x T))) +
      f ∅ * V.card.factorial = mass V f := by
  let g := fun T : Finset α => f T * (T.card-1).factorial * (V.card-T.card).factorial
  have he (x : α) (hx : x ∈ V) :
      mass (V.erase x) (fun T => f (insert x T)) =
        ∑ T ∈ V.powerset with x ∈ T, g T := by
    unfold mass
    refine sum_nbij' (insert x) (fun T => T.erase x) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      have hs := (mem_powerset.mp hT).trans (erase_subset x V)
      exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hs), mem_insert_self _ _⟩
    · intro T hT
      exact mem_powerset.mpr (erase_subset_erase _ (mem_powerset.mp (mem_filter.mp hT).1))
    · intro T hT
      exact erase_insert (notMem_mono (mem_powerset.mp hT) (notMem_erase x V))
    · intro T hT
      exact insert_erase (mem_filter.mp hT).2
    · intro T hT
      have hn : x ∉ T := notMem_mono (mem_powerset.mp hT) (notMem_erase x V)
      unfold g
      rw [card_insert_of_notMem hn, card_erase_of_mem hx, Nat.add_sub_cancel,
        show V.card-1-T.card = V.card-(T.card+1) by omega]
  rw [sum_congr rfl he]
  simp_rw [sum_filter]
  rw [sum_comm]
  have hsum : (∑ T ∈ V.powerset, ∑ x ∈ V, if x ∈ T then g T else 0) =
      ∑ T ∈ V.powerset with T ≠ ∅, f T * T.card.factorial * (V.card-T.card).factorial := by
    rw [sum_filter]
    refine sum_congr rfl fun T hT => ?_
    have hs := mem_powerset.mp hT
    rw [← sum_filter, show V.filter (· ∈ T) = T by
      ext x; exact mem_filter.trans (and_iff_right_of_imp fun h => hs h), sum_const, smul_eq_mul]
    by_cases h : T = ∅
    · simp [h]
    rw [ite_eq_left h]
    have hl := card_pos.mpr (ne_empty_iff_nonempty.mp h)
    have fac : T.card.factorial = T.card * (T.card-1).factorial := by
      simpa [Nat.sub_add_cancel hl] using Nat.factorial_succ (T.card-1)
    rw [fac]
    unfold g
    ac_rfl
  rw [hsum]
  simpa [mass] using isolate V
    (fun T => f T * T.card.factorial * (V.card-T.card).factorial) ∅ (empty_subset V)
variable [Fintype β] [DecidableEq β] [Nontrivial β]

/-- Every coloring of V must give a positive value to some color class.
    Empty classes count. -/
def Hits (V : Finset α) (f : β → Finset α → ℕ) : Prop :=
  ∀ c : α → β, ∃ i, 1 ≤ f i (V.filter fun x => c x = i)

omit [DecidableEq α] in
private lemma chooseSlot {V : Finset α} {f : β → Finset α → ℕ} (h : Hits V f) :
    ∃ i, 1 ≤ ∑ j, if j = i then f j ∅ else f j V := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne β
  obtain ⟨j, hj⟩ := h (fun _ => a)
  by_cases he : a = j
  · subst j
    refine ⟨b, le_trans ?_ (single_le_sum
      (f := fun i => if i = b then f i ∅ else f i V) (fun _ _ => Nat.zero_le _) (mem_univ a))⟩
    simpa [hab] using hj
  · refine ⟨j, le_trans ?_ (single_le_sum
      (f := fun i => if i = j then f i ∅ else f i V) (fun _ _ => Nat.zero_le _) (mem_univ j))⟩
    simpa [he] using hj

private def after (f : β → Finset α → ℕ) (i : β) (x : α) (j : β) (T : Finset α) :=
  f j (if j = i then insert x T else T)

omit [Fintype β] [Nontrivial β] in
private lemma hits_after {V : Finset α} {f : β → Finset α → ℕ} (h : Hits V f)
    (i : β) {x : α} (hx : x ∈ V) : Hits (V.erase x) (after f i x) := by
  intro c
  obtain ⟨j,hj⟩ := h (fun y => if y = x then i else c y)
  refine ⟨j, ?_⟩
  unfold after
  have eq : (if j = i then insert x ((V.erase x).filter fun y => c y = j)
      else (V.erase x).filter fun y => c y = j) =
      V.filter fun y => (if y = x then i else c y) = j := by
    ext y
    by_cases hy : y = x
    · subst y
      by_cases he : j = i <;> simp [he, hx, Ne.symm]
    · by_cases he : j = i <;> simp [hy, he]
  rw [eq]
  exact hj

/-- Lubell inequality for families meeting every ordered partition.
    The constant is (|V|+1) times |V|!, with no divisibility assumptions. -/
theorem partition_cover (V : Finset α) (f : β → Finset α → ℕ)
    (h : Hits V f) : (V.card+1).factorial ≤ ∑ i, mass V (f i) := by
  induction V using Finset.strongInductionOn generalizing f with
  | _ V ih =>
    obtain ⟨i,hi⟩ := chooseSlot h
    have hs : V.card * V.card.factorial ≤
        ∑ x ∈ V, ∑ j, mass (V.erase x) (after f i x j) := by
      calc
        _ = ∑ _x ∈ V, V.card.factorial := by simp
        _ ≤ _ := by
          refine sum_le_sum fun x hx => ?_
          have hh := ih _ (erase_ssubset hx) _ (hits_after h i hx)
          rw [card_erase_add_one hx] at hh
          exact hh
    have hq := Nat.mul_le_mul_right V.card.factorial hi
    rw [one_mul, sum_mul] at hq
    rw [sum_comm] at hs
    rw [Nat.factorial_succ, add_mul, one_mul]
    refine (add_le_add hs hq).trans (le_of_eq ?_)
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst j
      have hh (x : α) : after f i x i = fun T => f i (insert x T) := by funext T; simp [after]
      simpa only [hh, ite_true] using mass_hit V (f i)
    · have hh (x : α) : after f i x j = f j := by funext T; simp [after, hj]
      simpa only [hh, ite_eq_right hj] using mass_miss V (f j)

#print axioms Windows.partition_cover
end Windows
