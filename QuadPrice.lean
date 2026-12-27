module

public import Quads

@[expose] public section

open Finset
namespace Growth.Four
open Parity Tag

def scale : ℕ := 10000000000000

def token : Tag → ℕ
  | even => 719824846922310
  | odd => 4*scale
  | mark => 129086502531940

def cost (x : Quad) : ℕ :=
  token x.1 * token x.2.1 * token x.2.2.1 * token x.2.2.2

def bill : Tag → ℕ
  | even => 273453932241846814090097784106922855159863824426976843210000
  | odd => 59860382071848976819912757921287314201982560000000000000000
  | mark => 194602172240541835760000000000000000000000000000000000000000

def unit (a : Tag) : ℕ :=
  if a = mark then 16217807816043743195341199452997327182648160000000000000000
  else 96886934973667187412502797895682039699480300650096537080000

noncomputable def price (a : Tag) := (token a : ℝ)/scale
noncomputable def value (x : Quad) := (cost x : ℝ)/scale^4
noncomputable def row (a : Tag) := (bill a : ℝ)/scale^4
noncomputable def pay (a : Tag) := (unit a : ℝ)/scale^4

theorem quad_expand (x : Quad) : value x = ∏ j, price (cells x j) := by
  rw [Fin.prod_univ_four]
  simp [cells,price,value,cost]
  ring

lemma row_pos (a : Tag) : 0 < row a := by cases a <;> norm_num [row,bill,scale]
lemma value_pos (x : Quad) : 0 < value x := by
  have ht (a) : 0 < (token a : ℝ) := by cases a <;> norm_num [token,scale]
  rw [quad_expand]
  exact prod_pos fun _ _ => div_pos (ht _) (by norm_num [scale])

theorem normal (a : Tag) (ha : a ≠ mark) :
    ∑ x ∈ (slab a).toFinset, value x = row a := by
  have hn : ∀ t, t ≠ mark → ∑ x ∈ (slab t).toFinset, cost x = bill t := by
    decide +kernel
  simp only [value,row,←sum_div,←Nat.cast_sum,hn a ha]

theorem subrow (a : Tag) :
    ∑ x ∈ (tile a).toFinset, value x = pay a := by
  have hn : ∀ t, ∑ x ∈ (tile t).toFinset, cost x = unit t := by
    decide +kernel
  simp only [value,pay,←sum_div,←Nat.cast_sum,hn]

end Growth.Four
#print axioms Growth.Four.normal
#print axioms Growth.Four.subrow
