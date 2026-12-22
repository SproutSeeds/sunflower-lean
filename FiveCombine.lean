module

public import FiveCore

@[expose] public section
/- Combining profiles. If two rows differ, information in the column
   where nothing changed is still available in both rows. -/
open Finset
noncomputable section
namespace Five

private lemma umin : (0.6867 : ℝ) ≤ U := by
  unfold U β
  rw [le_div_iff₀ (by norm_num)]
  linarith only [zlo]

private lemma tmin : (0.5057 : ℝ) ≤ T := by
  unfold T β
  rw [le_div_iff₀ (by norm_num)]
  linarith only [zlo]

variable {p : ℝ} {r s : Row}

lemma Ordinary.sum {k : Bool} (h : Ordinary p k r) :
    ∑ i, proxy p k (r i) ≤ total p r := by
  rw [h.exact_sum]
  exact Finset.sum_le_sum fun i _ => h.lower i

lemma ordinary_floor {k : Bool} (hp : 0 < p) (h : Ordinary p k r) :
    3 * (if k then (0.796:ℝ) else 0.778) ≤ total p r := by
  have hf : (if k then (0.796:ℝ) else 0.778)^3 ≤ floorCube k := by
    cases k
    · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) umin 2)
    · exact le_trans (by norm_num) tmin
  exact le_trans (triple (fun i => (proxy_pos hp k (r i)).le) (by split <;> norm_num)
    (hf.trans h.product)) h.sum

private lemma focus (x y : Fin 3 → ℝ) (c : ℝ) (i : Fin 3)
    (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, x j ≤ y j) (hi : x i ≤ c * y i) :
    ∏ j, x j ≤ c * ∏ j, y j := by
  rw [← mul_prod_erase _ x (mem_univ i), ← mul_prod_erase _ y (mem_univ i), ← mul_assoc]
  exact mul_le_mul hi (prod_le_prod₀ (fun j _ => hx j) (fun j _ => hy j))
    (prod_nonneg (fun j _ => hx j)) ((hx i).trans hi)

/-- The downward degree of an unchanged slot in the first profile makes
    the second profile strictly better than its stand-alone product. -/
lemma mixed_floor (hp : 0 < p) (hr : Ordinary p true r) (hs : Ordinary p false s)
    (i : Fin 3) (hi : r i = s i) : 3 * 0.88 ≤ total p s := by
  have hi' := hr.bonus rfl i
  rw [hi] at hi'
  have h : U^2 ≤ U * ∏ j, value p (s j) :=
    hs.product.trans (focus _ _ U i (fun j => (proxy_pos hp false (s j)).le) hs.lower hi')
  have hp' : U ≤ ∏ j, value p (s j) := by
    rw [sq] at h
    exact le_of_mul_le_mul_left h Upos
  rw [hs.exact_sum]
  apply triple (fun i => (proxy_pos hp false (s i)).le.trans (hs.lower i)) (by norm_num)
  exact le_trans (by norm_num) (umin.trans hp')

private lemma pair_product {x y : Fin 3 → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (px : U^2 ≤ ∏ i, x i) (py : U^2 ≤ ∏ i, y i)
    (i : Fin 3) (hi : (2*(1.027:ℝ))^2 * (x i*y i) ≤ (x i+y i)^2) :
    (1.57:ℝ)^3 ≤ ∏ j, (x j + y j) := by
  let a j := 4*(x j*y j)
  let b j := (x j+y j)^2
  let c : ℝ := 1.027^2
  have hab (j) : a j ≤ b j := by unfold a b; nlinarith [sq_nonneg (x j-y j)]
  have hi' : c*a i ≤ b i := by unfold a b c; linarith only [hi]
  have hm : c*(∏ j, a j) ≤ ∏ j, b j := by
    rw [← mul_prod_erase _ a (mem_univ i), ← mul_prod_erase _ b (mem_univ i), ← mul_assoc]
    have ha (j) : 0 ≤ a j := by
      exact mul_nonneg (by norm_num) (mul_nonneg (hx j).le (hy j).le)
    exact mul_le_mul hi' (prod_le_prod₀ (fun j _ => ha j) (fun j _ => hab j))
      (prod_nonneg (fun j _ => ha j)) (sq_nonneg _)
  have pu := pow_le_pow_left₀ (by norm_num) umin 2
  have hprod : (0.6867:ℝ)^2 * 0.6867^2 ≤ (∏ j, x j) * ∏ j, y j :=
    mul_le_mul (pu.trans px) (pu.trans py) (by norm_num) ((sq_nonneg U).trans px)
  simp only [a, b, c, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Finset.prod_pow] at hm
  have hpos : 0 ≤ ∏ j, (x j + y j) := prod_nonneg (fun j _ => add_nonneg (hx j).le (hy j).le)
  have hs : ((1.57:ℝ)^3)^2 ≤ (∏ j, (x j + y j))^2 := by linarith only [hm, hprod]
  nlinarith only [hpos, hs]

lemma pair_floor (hp : 0 < p) (hr : Ordinary p false r) (hs : Ordinary p false s)
    (i : Fin 3) (hi : (2*(1.027:ℝ))^2 * (proxy p false (r i) * proxy p false (s i)) ≤
      (proxy p false (r i)+proxy p false (s i))^2) :
    3 * 1.57 ≤ total p r + total p s := by
  have hx j := proxy_pos hp false (r j)
  have hy j := proxy_pos hp false (s j)
  have ha := triple (fun j => add_nonneg (hx j).le (hy j).le) (by norm_num : (0:ℝ) ≤ 1.57)
    (pair_product hx hy hr.product hs.product i hi)
  rw [sum_add_distrib] at ha
  exact ha.trans (add_le_add hr.sum hs.sum)

end Five
