module

public import Expand
public import Symbols
public import Certificate

@[expose] public section

open Finset
namespace Growth.Parity
open Walk

def w (cost : Fin 10 → Tag → ℕ) (h : ℕ) : ℕ := ∏ j : Fin 10, cost j (symbol h j)
def vec (u : ℕ) (b : Bool) : ℕ := if b then u else 100000000000000

variable {L book : List ℕ} {width : Fin 10 → ℕ} {cost : Fin 10 → Tag → ℕ}

lemma weight {k : ℕ} (hp : ∀ b, 1 ≤ cost 0 (color b)) (x : Fin k → ℕ) :
    val (fun j => (w cost j:ℝ)) x ≤ ∏ i, (cost (index i) (showTags x i) : ℝ) := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  have hc : (1:ℝ) ≤ (cost 0 (color (terminal k false x)) : ℝ) := by
    exact_mod_cast hp (terminal k false x)
  simp only [showTags,index,Fintype.prod_unique]
  simp only [Walk.val,w,Nat.cast_prod]
  exact le_mul_of_one_le_right (prod_nonneg fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _) hc

variable (tile : ∀ j, Layout L (width j) (cost j))

def fill (k : ℕ) (i : slots k) := tile (index i)

lemma width_sum (k : ℕ) :
    Fintype.card (domain (fill tile k)) = k * (∑ j, width j) + width 0 := by
  rw [domain_size,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [index]

set_option maxRecDepth 2500 in
theorem full {u x y m : ℕ}
    (hg : Good book) (hp : ∀ b, 1 ≤ cost 0 (color b))
    (hu : 100000000000000 ≤ u) (hu' : u ≤ 200000000000000)
    (hy : 0 < y) (hr : ∀ a, pass book 20 (w cost) (vec u) 1 x y m a) (k : ℕ) :
    UnitPack (domain (fill tile k)) L ((1/2:ℝ) * ((x:ℝ)/y)^(m*k)) := by
  have hv : ∀ a, vec u a ≤ u := by intro a; cases a; exact hu; exact le_rfl
  have hu₀ : 0 < u := by omega
  obtain ⟨r,hr',h⟩ := cert (by decide) hy hu₀ hv hg.nodup hr
  have hh := h k false
  simp only [Nat.cast_one,div_one] at hh
  refine Pack.lower (expand (fill tile k) (paths book 20 k false) showTags
    (fun _ hx _ hy _ hz h => recover hg hx hy hz h)) ?_
  refine le_trans ?_ (le_trans hh (sum_le_sum fun j _ => weight hp j))
  rw [pow_mul]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hr'.le _) (by positivity) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have huℝ : (u : ℝ) ≤ 200000000000000 := by exact_mod_cast hu'
  norm_num [vec]
  linarith only [huℝ]

end Growth.Parity
#print axioms Growth.Parity.full
