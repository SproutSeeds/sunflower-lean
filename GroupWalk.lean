module

public import Marked
public import Slots
public import Tiles

@[expose] public section

open Finset
namespace Growth.Four
open Parity Walk

set_option maxRecDepth 3000

def weight (x : ℕ) : ℕ := ∏ j, bill (symbol x j)
def witness (a : Bool) : ℕ := if a then 139358091381806234 else 100000000000000000

theorem rows : ∀ a, pass bookA 20 weight witness (scale^40)
    786578913489132 scale 40 a := by
  decide +kernel

lemma covers {k : ℕ} (x : Fin k → ℕ) :
    val (fun j => (weight j:ℝ)/((scale^40 : ℕ):ℝ)) x ≤ ∏ i, row (showTags x i) := by
  have hc : 1 ≤ row (color (terminal k false x)) := by
    cases terminal k false x <;> norm_num [color,row,bill,scale]
  have h (n : ℕ) : (weight n:ℝ) / ((scale^40:ℕ):ℝ) = ∏ j, row (symbol n j) := by
    simp only [weight,row,Nat.cast_prod,Nat.cast_pow,prod_div_distrib,prod_const,
      card_univ,Fintype.card_fin,←pow_mul]
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [showTags,Fintype.prod_unique,Walk.val,h]
  exact le_mul_of_one_le_right (prod_nonneg fun _ _ => prod_nonneg fun _ _ =>
    (row_pos _).le) hc

theorem scores (k : ℕ) :
    scored fits value (fun _ : slots k => fun _ => True)
      (loss * ∑ x ∈ paths bookA 20 k false, ∏ i, row (showTags x i)) := by
  rw [mul_sum]
  refine scored.outer _ (fun x => allowed (showTags x)) _ (by intros; trivial)
    ?_ (fun x _ => groups (showTags x))
  intro x hx y hy z hz h
  refine recover Marker.validA hx hy hz fun i => ?_
  obtain ⟨a,b,c,ha,hb,hc,hf⟩ := h i
  exact (primary _ _ _ a ha b hb c hc hf).1

theorem ordinary : Price pool (786578913489132 / 10000000000000) := by
  obtain ⟨c,hc,h⟩ := fees
  have hw : 0 < witness true := by decide
  have hv : ∀ a, witness a ≤ witness true := by decide +kernel
  obtain ⟨r,hr,hs⟩ := cert (by decide) (by decide) hw hv Marker.validA.nodup rows
  have hl := loss_pos
  refine price_block (m := 40) (e := 4) (z := 291) (by decide +kernel)
    (by decide) (by norm_num) (show 0 < c * (loss * ((witness false:ℝ)/witness true)) from
      mul_pos hc (mul_pos hl (by norm_num [witness]))) ?_
  intro k
  refine ⟨slots k × Fin 4,inferInstance,?_,Pack.lower (realize hc h (scores k)) ?_⟩
  · simp only [slots,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
    omega
  simp only [scale,Nat.cast_ofNat] at hr
  rw [pow_mul,mul_assoc c,mul_assoc loss]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hl.le) hc.le
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr.le k)
    (by positivity)).trans ((hs k false).trans (sum_le_sum fun x _ => covers x))

end Growth.Four
#print axioms Growth.Four.rows
#print axioms Growth.Four.ordinary
