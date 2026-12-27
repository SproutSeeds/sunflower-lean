module

public import ArcTotals

@[expose] public section

open Finset
namespace Growth.Arc
open Walk Cap

def plate {k} : slots k → Pair
  | .inl (_,j) => cell j
  | .inr _ => one

private lemma width (k : ℕ) : Fintype.card (domains (plate (k := k))) = 36*k+1 := by
  have hs : (∑ j, (cell j).dim) = 36 := by decide +kernel
  unfold domains
  rw [Fintype.card_sigma]
  have hc : ∀ i : slots k, Fintype.card (Fin (plate i).dim) = (plate i).dim := fun _ => Fintype.card_fin _
  rw [sum_congr rfl (fun i _ => hc i)]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [plate,hs,Fintype.card_fin,
    sum_const,card_univ,smul_eq_mul,Fintype.card_unit,Nat.one_mul]
  rw [Nat.mul_comm]
  rfl

private lemma bill {k : ℕ} (u : Fin k → ℕ) :
    val (fun h => (weight h:ℝ)/((scale^36:ℕ):ℝ)) u ≤
      ∏ j, worth (plate j) (bits u j) := by
  have hend : (1:ℝ) ≤ worth one (terminal k true u) := by
    have ht : ∀ b, scale^one.dim ≤ total one b := by decide +kernel
    unfold worth
    refine (one_le_div (by unfold scale; positivity)).mpr ?_
    exact_mod_cast ht _
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [plate,bits,factor,Fintype.prod_unique,Walk.val]
  exact le_mul_of_one_le_right (prod_nonneg fun _ _ => by positivity) hend

theorem number : Price all (137635336104073/10000000000000) := by
  obtain ⟨c,hc,H⟩ := available
  have hp : 0 < vec true := by decide
  have hv : ∀ a, vec a ≤ vec true := by decide
  have hl : book.Nodup := by decide +kernel
  obtain ⟨r,hr,h⟩ := cert (by decide) (by decide) hp hv hl passed
  refine price_block (m := 36) (e := 1) (z := 35) (by decide +kernel) (by decide)
    (by norm_num) hc (fun k => ⟨domains (plate (k := k)),inferInstance,width k,?_⟩)
  have hb : ∀ h ∈ book, h < 2^(6+2) := by decide +kernel
  have hh := pack H (paths book 6 k true) bits plate (fun x hx y hy z hz g =>
    (sync hb hx hy hz (hit_diag _) (fun i j => g (.inl (i,j))) (g (.inr ()))
       (fun i => alone _ (letters hx i) _ (letters hy i) _ (letters hz i))).2.2)
  refine Pack.lower hh (mul_le_mul_of_nonneg_left ?_ hc.le)
  have hy := h k true
  rw [div_self (by positivity),one_mul] at hy
  push_cast at hr
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by positivity) hr.le _).trans
    (hy.trans (sum_le_sum fun u _ => bill u))

end Growth.Arc
#print axioms Growth.Arc.number
