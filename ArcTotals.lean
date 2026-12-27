module

public import ArcLists
public import ArcPack

@[expose] public section

open Finset
namespace Growth.Arc
open Cap Walk

def cell (j : Fin 6) : Pair := if j = 0 then one else many

def value (j : Fin 6) (b : Bool) : ℕ :=
  if j = 0 then (if b then 6454325126597 else 12000000000000)
  else if b then
    55268761268613006504795174833906915287463286809625080258787111004244505073066610437642357613
  else
    65907767597316346398484546576305237565580235696853309636549310578324339329815148000000000000

set_option maxRecDepth 4000
set_option maxHeartbeats 8000000

theorem values : ∀ j b, total (cell j) b = value j b := by
  have sumseven : ∀ b, ((many.labels b).map (mass many)).sum = value 1 b := by
    intro b
    cases b <;> decide +kernel
  intro j b
  by_cases hj : j = 0
  · subst j
    revert b
    decide +kernel
  rw [cell,ite_eq_right hj,total,List.sum_toFinset _ (nodup b)]
  rw [sumseven]
  unfold value
  rw [ite_eq_right hj,ite_eq_right (show (1:Fin 6) ≠ 0 by decide)]

def weight (h : ℕ) : ℕ := ∏ j : Fin 6, value j (inside 6 h j)
def vec (b : Bool) : ℕ := if b then 156300676716272114 else 100000000000000000

theorem passed : ∀ b, pass book 6 weight vec (scale^36) 137635336104073 10000000000000 36 b :=
  by decide +kernel

lemma factor (h : ℕ) :
    ∏ j, worth (cell j) (inside 6 h j) = (weight h:ℝ)/((scale^36:ℕ):ℝ) := by
  have hdim : (∑ j, (cell j).dim) = 36 := by decide +kernel
  simp only [worth,values,prod_div_distrib,weight,Nat.cast_prod,Nat.cast_pow,Finset.prod_pow_eq_pow_sum,hdim]

end Growth.Arc
#print axioms Growth.Arc.values
#print axioms Growth.Arc.passed
