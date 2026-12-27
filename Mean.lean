module

public import Sunflower

@[expose] public section

/- Finite uniform means and a resampling identity. -/
open Finset
namespace Growth.Erase

noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]
def avg (f : X → ℝ) := (∑ x, f x) / (Fintype.card X : ℝ)

lemma avg_const [Nonempty X] (a : ℝ) : avg (fun _ : X => a) = a := by
  have h : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, mul_comm, h]

lemma avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : avg f = avg g :=
  congrArg avg (funext h)

lemma avg_mul (a : ℝ) (f : X → ℝ) : avg (fun x => a * f x) = a * avg f := by
  rw [avg,avg,←mul_sum,mul_div_assoc]

lemma avg_add (f g : X → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg,avg,avg,sum_add_distrib,add_div]

omit [Fintype Y] in
lemma avg_sum (A : Finset Y) (f : X → Y → ℝ) :
    avg (fun x => ∑ y ∈ A, f x y) = ∑ y ∈ A, avg (fun x => f x y) := by
  simp only [avg]
  rw [sum_comm,sum_div]

lemma up [Nonempty X] (f : X → ℝ) : ∃ x, avg f ≤ f x := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ f univ_nonempty
  use x
  have hv : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  refine (div_le_iff₀ hv).mpr ((sum_le_sum hx).trans ?_)
  simp [mul_comm]

lemma resample [Nonempty Y] [DecidableEq X] (i : X) (g : (X → Y) → ℝ) :
    avg g = avg (fun v => avg (fun f : X → Y => g (Function.update f i v))) := by
  let e := fun p : Y × (X → Y) => (p.2 i, Function.update p.2 i p.1)
  have he : Function.Involutive e := by
    intro p
    simp [e]
  have h := Fintype.sum_equiv he.toPerm (fun p => g p.2)
    (fun p => g (Function.update p.2 i p.1)) (by intro p; simp [Function.Involutive.toPerm,e])
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  conv => lhs; rw [←avg_const (X := Y) (avg g)]
  simp only [avg,←sum_div,h]

end
end Growth.Erase
#print axioms Growth.Erase.resample
