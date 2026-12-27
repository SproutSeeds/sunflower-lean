module

public import Branch

@[expose] public section

namespace Growth.Erase
open Finset
noncomputable section
variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def pay (w : V n) (H : Space n) (i : I) (S : Finset I) (f : I → V n) :=
  flag (w ∉ H ⊔ rows f S ∧ w + f i ∈ H ⊔ rows f S)

omit [Fintype I] in
private lemma replace {i j : I} (S : Finset I) (v w : V n) (H : Space n)
    (hj : j ∉ S) (hi : i ≠ j) (f : I → V n) :
    pay w H i (insert j S) (Function.update f j v) = pay w (extend H v) i S f := by
  have eq : rows (Function.update f j v) S = rows f S := by
    unfold rows
    rw [Set.image_congr (f := Function.update f j v) (g := f) (s := (S : Set I))
      (fun a ha => Function.update_of_ne (by exact ne_of_mem_of_not_mem ha hj) _ _)]
  have h : H ⊔ extend (rows f S) v = extend H v ⊔ rows f S := by
    rw [extend,extend,sup_comm (rows f S),sup_assoc]
  rw [pay,pay,rows_insert,Function.update_self,eq,h,Function.update_of_ne hi]

lemma expectation (w : V n) (H : Space n) {S : Finset I} {i : I} (hi : i ∉ S) :
    avg (pay w H i S) = reward w S.card H := by
  induction S using Finset.induction_on generalizing H with
  | empty =>
    rw [resample i]
    have h (v : V n) (f : I → V n) :
        pay w H i ∅ (Function.update f i v) = flag (w ∉ H) * flag (w + v ∈ H) := by
      by_cases hw : w ∈ H <;> simp [pay,rows,hw]
    simp only [h,avg_const,card_empty,reward,chance_zero]
    rw [avg_mul,coset]
  | @insert j S hj ih =>
    simp only [mem_insert,not_or] at hi
    rw [resample j,card_insert_of_notMem hj,←branch]
    apply avg_congr
    intro v
    exact (avg_congr (replace S v w H hj hi.1)).trans (ih _ hi.2)

lemma project (w : V n) (hw : w ≠ 0) {i : I} {S : Finset I} (hi : i ∉ S) :
    avg (fun f => flag (select w f i S)) = chance S.card n := by
  have g : gap (⊥ : Space n) = n := by simp [gap]
  refine Eq.trans ?_ ((expectation w ⊥ hi).trans ?_)
  · apply avg_congr
    intro f
    simp [select,pay]
  simp [reward,g,hw]

end
end Growth.Erase
#print axioms Growth.Erase.project
