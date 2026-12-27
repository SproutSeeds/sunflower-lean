module

public import RailGate

@[expose] public section

/- We transfer a terminal weight backwards toward the entrance. -/
open Finset
namespace Growth.Rail
noncomputable section
namespace Block
variable {I J : Type} [Fintype I] [Fintype J]

def wt (P : Block I) (x : P.A) := ∏ i, ∏ j, cost ((P.emit x i).ports j)

def pay (P : Block I) (v : Bool → ℝ) (a : Bool) :=
  ∑ x, if P.src x = a then P.wt x * v (!P.dst x) else 0

lemma wt_pos (P : Block I) (x : P.A) : 0 < P.wt x :=
  prod_pos fun _ _ => prod_pos fun _ _ => cost_pos _

lemma mono (P : Block I) {u v : Bool → ℝ} (h : ∀ b, u b ≤ v b) (a : Bool) :
    P.pay u a ≤ P.pay v a := by
  apply sum_le_sum
  intro x _
  split
  · exact mul_le_mul_of_nonneg_left (h _) (P.wt_pos _).le
  exact le_rfl

lemma pay_mul (P : Block I) (c : ℝ) (v : Bool → ℝ) :
    P.pay (fun b => c * v b) = fun a => c * P.pay v a := by
  funext a
  simp only [pay,mul_sum]
  apply sum_congr rfl
  intro x _
  split <;> ring

theorem pay_join (P : Block I) (Q : Block J) (v : Bool → ℝ) :
    (join P Q).pay v = P.pay (Q.pay v) := by
  classical
  funext a
  let L : Finset (P.A × Q.A) := univ.filter fun x => Q.src x.2 = !P.dst x.1
  let f := fun x : P.A × Q.A =>
    if P.src x.1 = a then P.wt x.1 * (Q.wt x.2 * v (!Q.dst x.2)) else 0
  trans ∑ x ∈ L, f x
  · rw [sum_subtype L (p := fun x => Q.src x.2 = !P.dst x.1) (by simp [L]) f]
    apply sum_congr rfl
    intro x _
    have e : (join P Q).wt x = P.wt x.val.1 * Q.wt x.val.2 := by
      rw [wt,Fintype.prod_sum_type]
      rfl
    simp only [e,mul_assoc]
    rfl
  rw [show L = univ.filter (fun x : P.A × Q.A => Q.src x.2 = !P.dst x.1)
    from rfl,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  by_cases h : P.src x = a
  · simp [f,h,pay,mul_sum]
  simp [f,h]

theorem pay_alt (P Q : Block I) (v : Bool → ℝ) (a : Bool) :
    (alt P Q).pay v a = P.pay v a + Q.pay v a := by
  exact Fintype.sum_sum_type (fun x : P.A ⊕ Q.A =>
    if (alt P Q).src x = a then (alt P Q).wt x * v (!(alt P Q).dst x) else 0)

theorem pay_pin (P : Block I) (v : Bool → ℝ) (a : Bool) :
    P.pin.pay v a = if a then P.pay (fun b => if b then 0 else v false) true else 0 := by
  classical
  let h := fun x : P.A => P.src x = true ∧ P.dst x = true
  let f := fun x : P.A => if P.src x = a then P.wt x * v (!P.dst x) else 0
  have e : P.pin.pay v a = ∑ x ∈ univ.filter h, f x := by
    rw [sum_subtype _ (p := h) (by simp) f]
    rfl
  rw [e,sum_filter]
  cases a
  · apply sum_eq_zero
    intro x _
    cases hs : P.src x <;> simp [f,hs]
  apply sum_congr rfl
  intro x _
  cases hs : P.src x <;> cases hd : P.dst x <;> simp [f,hs,hd]

end Block
end
end Growth.Rail

#print axioms Growth.Rail.Block.pay_join
