module

public import QuadPrice
public import Erasure
public import Compose

@[expose] public section

open Finset
namespace Growth.Four
open Parity Tag
noncomputable section

def meal := pay mark * pay even ^ 233

private lemma meal_pos : 0 < meal := by norm_num [meal,pay,unit,scale]

private lemma charge (x : Erase.Word (Fin 234)) :
    (∏ i, pay (Erase.symbol x i)) = meal := by
  have h (i) (hi : i ≠ x.1) : pay (Erase.symbol x i) = pay even := by
    rw [Erase.symbol,ite_eq_right hi]
    split
    · rfl
    rfl
  rw [←mul_prod_erase _ _ (mem_univ x.1)]
  rw [prod_congr rfl (fun i hi => h i (mem_erase.mp hi).1)]
  rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  simp [meal,Erase.symbol]

private lemma certificate :
    row mark ^ 234 ≤ 55871388/400000000 * (234*2^233) * meal := by
  have h : bill mark ^ 234 * 400000000 ≤
      55871388 * (234 * 2^233) * (unit mark * unit even^233) := by decide +kernel
  have h' : (bill mark : ℝ)^234 * 400000000 ≤
      55871388 * (234*2^233) * ((unit mark:ℝ) * unit even^233) := by exact_mod_cast h
  have hs : (0:ℝ) < scale := by norm_num [scale]
  unfold row meal pay
  rw [div_pow,div_pow,←mul_div_mul_comm,←pow_succ']
  rw [show 233+1 = 234 by decide]
  field_simp
  linarith only [h']

def marked (_ : Fin 234) (x : Quad) := x ∈ slab mark

theorem coupon : scored fits value marked (row mark ^ 234) := by
  obtain ⟨B,_,strong,hB⟩ := Erase.density (Fin 234)
  rw [Fintype.card_fin] at hB
  let D (x : Erase.Word (Fin 234)) (i : Fin 234) (p : Quad) :=
    p ∈ tile (Erase.symbol x i)
  have available (x) (_ : x ∈ B) : scored fits value (D x) meal := by
    rw [←charge x]
    have hs := scored.direct (L := D x) (R := fits) (w := value)
      (fun i => (tile (Erase.symbol x i)).toFinset)
      (fun _ _ h => List.mem_toFinset.mp h)
      (fun _ a ha b hb c hc hf =>
        (secondary _ _ _ a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)
          c (List.mem_toFinset.mp hc) hf).2 rfl rfl)
    simpa only [subrow] using hs
  have decode (x) (hx : x ∈ B) (y) (hy : y ∈ B) (z) (hz : z ∈ B)
      (h : ∀ i, ∃ a b c, D x i a ∧ D y i b ∧ D z i c ∧ fits a b c) :
      x = y ∧ y = z := by
    refine strong x hx y hy z hz fun i => ?_
    obtain ⟨a,b,c,ha,hb,hc,hf⟩ := h i
    exact (secondary _ _ _ a ha b hb c hc hf).1
  refine scored.lower (scored.outer B D (fun _ => meal)
    (fun _ _ _ p hp => inside _ p hp) decode available) ?_
  rw [sum_const,nsmul_eq_mul]
  exact certificate.trans (mul_le_mul_of_nonneg_right (by push_cast at hB; exact hB) meal_pos.le)

end
end Growth.Four
#print axioms Growth.Four.coupon
