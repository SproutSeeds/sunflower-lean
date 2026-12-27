module

public import Probability
public import Windows
public import EraseUnique

@[expose] public section

namespace Growth.Erase
open Finset
noncomputable section
open Classical

variable {I : Type} [DecidableEq I]

def gets (T : Rule I) (d : ℕ) (x : Word I) : Prop :=
  near d x.2.card ∧ T.yes x.1 x.2

private lemma months (G : ℕ → Rule I) {x : Word I} {N : ℕ}
    (hx : x.1 ∉ x.2) (hn : x.2.card < N) :
    ∑ d ∈ range (N+1), flag (gets (G d) d x) =
    ∑ s ∈ range 4, flag (accept G s x) := by
  simp only [flag,sum_boole]
  congr 1
  apply card_bij (fun d _ => d % 4)
  · intro d hd
    obtain ⟨_,hd₁,hd₂⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hx,d,rfl,hd₁,hd₂⟩
  · intro d hd e he heq
    exact same rfl heq.symm (mem_filter.mp hd).2.1 (mem_filter.mp he).2.1
      (Nat.le_succ _) (Nat.le_succ _)
  intro s hs
  obtain ⟨_,_,d,ed,hd,hy⟩ := mem_filter.mp hs
  exact ⟨d,mem_filter.mpr ⟨mem_range.mpr (by unfold near at hd; omega),hd,hy⟩,ed⟩

variable [Fintype I]

lemma take (A : Finset (Word I)) (h : ∀ x ∈ A, x.1 ∉ x.2) (a : Word I → ℝ) (d : ℕ) :
    ∃ T : Rule I, ∑ x ∈ A, a x * rate x.2.card d ≤
      ∑ x ∈ A, a x * flag (gets T d x) := by
  let w : V (d+1) := fun _ => 1
  have hw : w ≠ 0 := fun e => one_ne_zero (congrFun e (0 : Fin (d+1)))
  let score (f : I → V (d+1)) (x : Word I) := a x * flag (gets (test w f) d x)
  obtain ⟨f,hf⟩ := up (fun g => ∑ x ∈ A, score g x)
  rw [avg_sum A score] at hf
  refine ⟨test w f,le_trans (le_of_eq ?_) hf⟩
  apply sum_congr rfl
  intro x hx
  simp only [score,avg_mul,rate,gets,test]
  split
  · rename_i hc
    simp only [hc,true_and, project w hw (h x hx)]
  rename_i hc
  simp [hc,avg_const]

theorem weighted (N : ℕ) (A : Finset (Word I)) (h : ∀ x ∈ A, x.1 ∉ x.2)
    (hn : ∀ x ∈ A, x.2.card < N) (a : Word I → ℝ) (ha : ∀ x ∈ A, 0 ≤ a x) :
    ∃ B : Finset (Word I), B ⊆ A ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, contact x y z → x = y ∧ y = z) ∧
      (55871388:ℝ)/400000000 * ∑ x ∈ A, a x ≤ ∑ x ∈ B, a x := by
  choose G hG using take A h a
  have hall : (55871388:ℝ)/100000000 * ∑ x ∈ A, a x ≤
      ∑ s ∈ range 4, ∑ x ∈ A, a x * flag (accept G s x) := by
    have hg := sum_le_sum (s := range (N+1)) (fun d _ => hG d)
    rw [sum_comm,sum_comm (s := range (N+1))] at hg
    rw [mul_sum,sum_comm (s := range 4)]
    refine le_trans ?_ (le_trans hg (le_of_eq ?_))
    · refine sum_le_sum fun x hx => ?_
      rw [←mul_sum,mul_comm]
      exact mul_le_mul_of_nonneg_left (total_rate N _ (hn x hx)) (ha x hx)
    refine sum_congr rfl fun x hx => ?_
    rw [←mul_sum,←mul_sum,months G (h x hx) (hn x hx)]
  let p := (55871388:ℝ)/400000000 * ∑ x ∈ A, a x
  have hp : ∑ _s ∈ range 4, p = (55871388:ℝ)/100000000 * ∑ x ∈ A, a x := by
    simp [p]
    ring
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le (show (range 4).Nonempty from ⟨0,by decide⟩) (hp.le.trans hall)
  refine ⟨A.filter (accept G s), filter_subset _ _,?_,?_⟩
  · intro x hx y hy z hz
    exact unique (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
  simpa [flag,mul_ite,sum_filter] using hs

end
end Growth.Erase
#print axioms Growth.Erase.weighted
