module

public import CapLift
public import CapLists
public import Certificate

@[expose] public section

open Finset Sunflower
namespace Growth.Cap
open Walk

abbrev slots (k : ℕ) := (Fin k × Fin 6) ⊕ Unit

def rule (j : Fin 6) : Pair := if j = 0 then one else seven

def place {k} : slots k → Pair
  | .inl (_,j) => rule j
  | .inr _ => one

def bits {k} (x : Fin k → ℕ) : slots k → Bool
  | .inl (i,j) => inside 6 (x i) j
  | .inr _ => terminal k true x

def cost (h : ℕ) : ℕ := ∏ j, count (rule j) (inside 6 h j)

theorem bound (k : ℕ) :
    (∑ u ∈ paths book 6 k true, val (fun h => (cost h:ℝ)) u) ≤ (capNum (36*k+1) : ℝ) := by
  have hs : (∑ j, (rule j).dim) = 36 := by decide +kernel
  have hd : (∑ i : slots k, (place i).dim) = 36*k+1 := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [place,hs,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      Fintype.card_unit,Nat.one_mul]
    rw [Nat.mul_comm]
    rfl
  have hb : ∀ h ∈ book, h < 2^(6+2) := by decide +kernel
  have h := lift (paths book 6 k true) bits place hd (fun x hx y hy z hz H =>
    (sync hb hx hy hz (hit_diag _) (fun i j => H (.inl (i,j))) (H (.inr ()))
       (fun i => alone _ (letters hx i) _ (letters hy i) _ (letters hz i))).2.2)
  refine le_trans ?_ (Nat.cast_le.mpr h)
  rw [Nat.cast_sum]
  refine sum_le_sum fun u _ => ?_
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type,Nat.cast_mul]
  have h₁ : ∀ b, 1 ≤ count one b := by decide +kernel
  have hm : (1:ℝ) ≤ count one (terminal k true u) := by exact_mod_cast h₁ _
  simp only [place,bits,Walk.val,cost,Nat.cast_prod,Fintype.prod_unique]
  exact le_mul_of_one_le_right (prod_nonneg fun _ _ => prod_nonneg fun _ _ =>
    Nat.cast_nonneg _) hm

def vec (b : Bool) : ℕ := if b then 158947650746192 else 100000000000000

set_option maxRecDepth 2500 in
set_option maxHeartbeats 4000000 in
theorem passed :
    ∀ b, pass book 6 cost vec 1 4454325126597 2000000000000 36 b := by
  decide +kernel

theorem powers (k : ℕ) :
    (4454325126597/2000000000000:ℝ)^(36*k) ≤ (capNum (36*k+1):ℝ) := by
  have hh : ∀ a, vec a ≤ vec true := by decide +kernel
  have hp : 0 < vec true := by decide +kernel
  have hl : book.Nodup := by decide +kernel
  obtain ⟨r,hr,h⟩ := cert (by decide) (by decide) hp hh hl passed
  have hy := h k true
  rw [div_self (by positivity),one_mul] at hy
  simp only [Nat.cast_one,div_one] at hy
  rw [pow_mul]
  push_cast at hr
  exact (pow_le_pow_left₀ (by positivity) hr.le _).trans (hy.trans (bound k))

end Growth.Cap
#print axioms Growth.Cap.powers
