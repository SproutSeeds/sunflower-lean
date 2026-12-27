module

public import Columns
public import Mean

@[expose] public section

open Finset
namespace Growth.Erase
noncomputable section
open Classical

def flag (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma on_flag {P : Prop} (h : P) : flag P = 1 := ite_eq_left h
@[simp] lemma off_flag {P : Prop} (h : ¬ P) : flag P = 0 := ite_eq_right h

variable {n : ℕ}
def gap (H : Space n) := n - Module.finrank (ZMod 2) H

lemma gap_pos {H : Space n} {w : V n} (hw : w ∉ H) : 0 < gap H := by
  have ht : H ≠ ⊤ := fun he => hw (he ▸ Submodule.mem_top)
  have hf := Submodule.finrank_lt ht
  rw [Module.finrank_fin_fun] at hf
  exact Nat.sub_pos_of_lt hf

lemma gap_extend {H : Space n} {v : V n} (hv : v ∉ H) :
    gap (extend H v) = gap H - 1 := by
  rw [gap,extend,Submodule.finrank_sup_span_singleton hv,gap,Nat.sub_sub]

lemma coset (H : Space n) (w : V n) :
    avg (fun v => flag (w + v ∈ H)) = 1/2^gap H := by
  have hf := H.finrank_le
  rw [Module.finrank_fin_fun] at hf
  have hm : avg (fun v => flag (w + v ∈ H)) = avg (fun v => flag (v ∈ H)) := by
    unfold avg
    exact congrArg (· / (Fintype.card (V n) : ℝ)) (Equiv.sum_comp (Equiv.addLeft w)
      (fun v => flag (v ∈ H)))
  rw [hm,avg]
  simp only [flag]
  rw [sum_boole,← Fintype.card_subtype (fun v => v ∈ H)]
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := H),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := V n),ZMod.card,
      Module.finrank_fin_fun]
  push_cast
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [←pow_add,one_mul,gap,Nat.add_sub_of_le hf]

lemma no_overlap {w v : V n} {H : Space n} (hw : w ∉ H) (hv : v ∈ H) :
    w+v ∉ H := fun h => hw (by simpa using H.sub_mem h hv)

end
end Growth.Erase
#print axioms Growth.Erase.coset
